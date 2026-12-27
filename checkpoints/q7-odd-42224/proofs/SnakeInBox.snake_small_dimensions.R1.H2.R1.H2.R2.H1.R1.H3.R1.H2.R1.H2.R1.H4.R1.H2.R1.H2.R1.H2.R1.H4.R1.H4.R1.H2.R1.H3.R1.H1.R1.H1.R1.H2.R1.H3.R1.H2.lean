import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2251438 : Store4 := (node (node (node (node (node (lf 548869) (lf 1053944579064430763) (lf 51682885550102) (lf 3227941)) (node (lf 1302663) (lf 34638307581975) (lf 53332555735073) (lf 14362402902)) (node (lf 252215324504653832) (lf 140200551866551) (lf 7449976939) (lf 105564659515436)) (node (lf 123705863938201) (lf 876623) (lf 1007723) (lf 1597560))) (node (node (lf 4630585349) (lf 3154468903) (lf 6376104027) (lf 3293509)) (node (lf 11879456905) (lf 66524279136297) (lf 7181492323) (lf 105563317338136)) (node (lf 981871590655615122) (lf 17248559295) (lf 892973) (lf 109963377180726)) (node (lf 11476983971) (lf 14027432133) (lf 69827176415294) (lf 15033172047))) (node (node (lf 1368199) (lf 35737416622121) (lf 6510321749) (lf 3318163)) (node (lf 46731190542357) (lf 12550774941) (lf 131407143297191) (lf 102265050841116)) (node (lf 6375596055) (lf 97926090784102505085681668) (lf 140203907735783) (lf 12482936890)) (node (lf 56628540137507) (lf 1958095) (lf 3187075) (lf 123159664394326))) (node (node (lf 110512261243017) (lf 97318390276241) (lf 69825498701855) (lf 11543830572)) (node (lf 84023517546408279781031942) (lf 34638576148527) (lf 8121098345) (lf 102265856147496)) (node (lf 35736342732825) (lf 44535120437257) (lf 132507057660081) (lf 131954281152576)) (node (lf 3837174995301750308872) (lf 6107603027) (lf 3260687) (lf 3837174995301750308872)))) (node (node (node (lf 1204357) (lf 59926403964965) (lf 122060287959190) (lf 3326247)) (node (lf 927837191354318982) (lf 279253966913847318) (lf 53332488618016) (lf 15436144742)) (node (lf 119307817394327) (lf 140200551833759) (lf 4501501009324950700074) (lf 11543371820)) (node (lf 123705863905425) (lf 1794255) (lf 8255266875) (lf 13893173320))) (node (node (lf 4630814725) (lf 7449600047) (lf 6376087635) (lf 3162443)) (node (lf 14027202705) (lf 66524816023577) (lf 7315431461) (lf 10201194520)) (node (lf 51129237069845) (lf 565315) (lf 130307833036972) (lf 117659958689846)) (node (lf 3020202019) (lf 13758931085) (lf 140754603065566) (lf 16107044943))) (node (node (lf 22541666230281) (lf 35737416605713) (lf 6241820749) (lf 3309935)) (node (lf 10182981046450943836164) (lf 1417373) (lf 127558852591782) (lf 109961632350236)) (node (lf 10671579287) (lf 1630279) (lf 8855513644349823500462) (lf 131953878499386)) (node (lf 100616656707747) (lf 62128917192777) (lf 3285391) (lf 139652339056726))) (node (node (lf 95117487743109) (lf 106114751733905) (lf 105785658228184424664121374) (lf 12483354682)) (node (lf 118209782161559) (lf 69823216705567) (lf 8121032745) (lf 109962437656616)) (node (lf 35736342700049) (lf 128107668906183) (lf 8892402629997261095088) (lf 13423370312)) (node (lf 127555161366694) (lf 51132995624981) (lf 3227925) (lf 127555161366694)))) (node (node (node (lf 1335431) (lf 486415151055273996) (lf 123709622509721) (lf 3326251)) (node (lf 3288473609) (lf 12752183446) (lf 9445746397716005191888) (lf 1106040)) (node (lf 118757994471574) (lf 35738356162593) (lf 7584194667) (lf 123156845821996)) (node (lf 2617548835) (lf 1053962173398220994) (lf 999532) (lf 126457259802696))) (node (node (lf 107761535877253) (lf 12819226795) (lf 122060556427418) (lf 3293515)) (node (lf 1812127763) (lf 549473243359494170) (lf 59380607778852) (lf 123155503644696)) (node (lf 2214846491) (lf 1614019) (lf 62129856897071) (lf 12214796342)) (node (lf 3020201989) (lf 1695823) (lf 140203706269886) (lf 17046683727))) (node (node (lf 84122371432581) (lf 62126769446929) (lf 123709890977949) (lf 3219847)) (node (lf 30238650343447) (lf 35738356244527) (lf 7584161895) (lf 117658213859356)) (node (lf 14966579351) (lf 98531217821735768159698950) (lf 62129722695729) (lf 13087801408)) (node (lf 127005875298467) (lf 101553901283135817486237712) (lf 3178761) (lf 139653010145376))) (node (node (lf 647185) (lf 7084346957107568115856) (lf 123710025162911) (lf 1105987)) (node (lf 6715326495144419672198) (lf 140200686117051) (lf 132506789404873) (lf 117659019165736)) (node (lf 87046200935750735069642768) (lf 8560262142083443769540) (lf 1007715) (lf 14362001475)) (node (lf 32438747504683) (lf 50583239802900) (lf 3326231) (lf 32438747504683)))) (node (node (node (lf 873787397950718084) (lf 3288719403) (lf 123159866687640) (lf 3277119)) (node (lf 5436219409) (lf 35737953558569) (lf 9445746396616225063072) (lf 92369177608216)) (node (lf 1269787) (lf 35738289045536) (lf 7584194605) (lf 139649520484396)) (node (lf 3422871587) (lf 6241755205) (lf 2089087) (lf 688207))) (node (node (lf 319495) (lf 16040583343) (lf 53332555816989) (lf 3244369)) (node (lf 15944596496403) (lf 104466155389082) (lf 495453140528414758) (lf 139648178307096)) (node (lf 2080595991) (lf 5704851525) (lf 110620845065368920025317422) (lf 13087752250)) (node (lf 56627600613411) (lf 909391) (lf 141303419248833) (lf 15435874388))) (node (node (lf 110512261111941) (lf 106114751783081) (lf 53332690034775) (lf 10470088732)) (node (lf 47832446984211) (lf 35738356211743) (lf 66528037642343) (lf 10469965852)) (node (lf 35736342749209) (lf 8486466157489704943750) (lf 508967238280806448) (lf 12885590080)) (node (lf 1384489) (lf 123709085524113) (lf 3326221) (lf 16107110512))) (node (node (lf 1187975) (lf 3691405331) (lf 9371954918371161129118) (lf 1105999)) (node (lf 18143619768329) (lf 140200686117039) (lf 131957033582792) (lf 11275272232)) (node (lf 106113677910169) (lf 8560262142083443769480) (lf 811059) (lf 15435874371)) (node (lf 10994736881380318609451) (lf 1761367) (lf 3178785) (lf 10994736881380318609451))))) (node (node (node (node (lf 548883) (lf 1053944579064422562) (lf 122610110881991) (lf 3309861)) (node (lf 1433735) (lf 279253966913945638) (lf 53332622934096) (lf 15033171975)) (node (lf 252219172996694024) (lf 140200551866543) (lf 7315742819) (lf 11543273516)) (node (lf 123705863938193) (lf 12175328519692063703106) (lf 1007707) (lf 17046683715))) (node (node (lf 2483134469) (lf 4228243499) (lf 6241869907) (lf 3211591)) (node (lf 14026940553) (lf 66524279136281) (lf 7315677253) (lf 10201096216)) (node (lf 981886983952629915) (lf 141300197744817) (lf 7315497005) (lf 12214460470)) (node (lf 11409866915) (lf 14832771277) (lf 69826371108926) (lf 15034081376))) (node (node (lf 1630343) (lf 62126769446959) (lf 53332555767837) (lf 3342687)) (node (lf 46730922074117) (lf 1581229) (lf 130857454854342) (lf 105563585773596)) (node (lf 6375858207) (lf 112163609419970) (lf 132507192058031) (lf 117660227125306)) (node (lf 56628540203047) (lf 1712209) (lf 3195139) (lf 126458199326806))) (node (node (lf 7379454313395251101828) (lf 132503030833321) (lf 69825364451415) (lf 12214255623)) (node (lf 100615582834835) (lf 34638576148511) (lf 7584161865) (lf 105564391079976)) (node (lf 53328528777241) (lf 468418346611163204) (lf 141303419314385) (lf 12885884992)) (node (lf 128104984289447) (lf 5704933395) (lf 3293455) (lf 128104984289447)))) (node (node (node (lf 1335429) (lf 216197523944275980) (lf 118761685827734) (lf 3195179)) (node (lf 1187857) (lf 105015642742935) (lf 123710025212121) (lf 16107044871)) (node (lf 119307280507017) (lf 7084410014100092207262) (lf 16040960235) (lf 13892943916)) (node (lf 123708011454617) (lf 1925327) (lf 8255135803) (lf 13422461000))) (node (node (lf 9463472261) (lf 11879702699) (lf 8255168603) (lf 3195211)) (node (lf 7674638256168252833928) (lf 66524279021593) (lf 59380608024644) (lf 13892780056)) (node (lf 51129237069837) (lf 581699) (lf 1957999) (lf 123157516910646)) (node (lf 24741763391493) (lf 15906611405) (lf 140754603065534) (lf 16107823216))) (node (node (lf 40134926082057) (lf 62126769446957) (lf 6241820701) (lf 3342703)) (node (lf 1237015) (lf 105565599924380) (lf 1071984270166769830) (lf 10469629980)) (node (lf 12819095707) (lf 56630687899719) (lf 1974385) (lf 12483231802)) (node (lf 100617059377319) (lf 53331750363153) (lf 3293443) (lf 126458870415456))) (node (node (lf 112710479126669) (lf 132504104607913) (lf 105785658223678075989245982) (lf 12885426183)) (node (lf 100615985488019) (lf 69823216672815) (lf 7047028777) (lf 11274936360)) (node (lf 53328528744465) (lf 128106595147913) (lf 9445818464107209818288) (lf 1695811)) (node (lf 127554691580040) (lf 46734814781461) (lf 3211543) (lf 127554691580040)))) (node (node (node (lf 1335443) (lf 11879686315) (lf 119311441666201) (lf 3178801)) (node (lf 5435957257) (lf 12282282134) (lf 9445746397716005191840) (lf 17046683655)) (node (lf 118757524684936) (lf 292768064398032928) (lf 893035) (lf 126455380754476)) (node (lf 2885984291) (lf 5436448837) (lf 999516) (lf 131954818023496))) (node (node (lf 1105927) (lf 16040452267) (lf 1810525) (lf 3342667)) (node (lf 5570224147) (lf 549473243359428634) (lf 1892455) (lf 126454038577176)) (node (lf 2214846487) (lf 1630403) (lf 69826572574767) (lf 139650191573046)) (node (lf 10773096719422698307588) (lf 663631) (lf 141304358904033) (lf 17047347326))) (node (node (lf 92918464454789) (lf 91882494582086001678942224) (lf 123709890863261) (lf 10200743943)) (node (lf 47830836387863) (lf 35738356244511) (lf 8121032807) (lf 123155772080156)) (node (lf 14966841503) (lf 127008023060679) (lf 62129722499121) (lf 109964048269376)) (node (lf 127005875364007) (lf 101553901350691461298487312) (lf 3227913) (lf 131956831289446))) (node (node (lf 647199) (lf 8855301943827497320592) (lf 140202833862815) (lf 13422362631)) (node (lf 7895918115861830975622) (lf 106115691372719) (lf 132506789404841) (lf 123156577386536)) (node (lf 87046201075363972919820304) (lf 7969930299079227113608) (lf 1007699) (lf 14362894422)) (node (lf 32438613270563) (lf 46734747664404) (lf 3195163) (lf 32438613270563)))) (node (node (node (lf 1089541) (lf 3288719399) (lf 119311374549144) (lf 3350935)) (node (lf 10805715085) (lf 35737953558553) (lf 843875) (lf 94568200896536)) (node (lf 32437539397651) (lf 292768064398032928) (lf 7584194637) (lf 102266795671606)) (node (lf 3422904355) (lf 7315497029) (lf 69826438225983) (lf 1695828))) (node (node (lf 581639) (lf 1450033) (lf 6241869909) (lf 3277149)) (node (lf 46730922074131) (lf 1581243) (lf 468430992672604198) (lf 92369446043676)) (node (lf 4228112411) (lf 4899512325) (lf 110621361578709332567638062) (lf 109963645616186)) (node (lf 30239724216359) (lf 1712335) (lf 141304291786944) (lf 16107044948))) (node (node (lf 92919001391241) (lf 132503030849705) (lf 53332690034719) (lf 11274616839)) (node (lf 47832447049751) (lf 69823350956087) (lf 62129454243913) (lf 139648446742556)) (node (lf 53328528793625) (lf 1646665) (lf 508966138500743216) (lf 117660629778496)) (node (lf 3837174995301750325284) (lf 132505178546321) (lf 3162383) (lf 139654083887216))) (node (node (lf 1302673) (lf 3959840803) (lf 9371950412022486253726) (lf 688135)) (node (lf 18143619751945) (lf 140200686117023) (lf 131957033582760) (lf 139649252048936)) (node (lf 123705863954585) (lf 8560262142083443753096) (lf 679987) (lf 15436636262)) (node (lf 10994736881380318601250) (lf 51682885648454) (lf 3277089) (lf 10994736881380318601250))))) (node (node (node (node (lf 9518817198302440767492) (lf 1417261) (lf 122060287959238) (lf 3211559)) (node (lf 1433759) (lf 279253966913945622) (lf 53332622934048) (lf 15033491552)) (node (lf 252219172996677640) (lf 140200551866527) (lf 7315742763) (lf 13087637548)) (node (lf 123708011454621) (lf 1695949) (lf 1007675) (lf 17047249022))) (node (node (lf 2483200005) (lf 4228243495) (lf 8255152219) (lf 3227975)) (node (lf 11879587985) (lf 35737953443865) (lf 7315677221) (lf 13087473688)) (node (lf 1286173) (lf 17248559281) (lf 132507057873069) (lf 13893025846)) (node (lf 24741763391523) (lf 14832738501) (lf 141304358756543) (lf 15435874383))) (node (node (lf 1122313) (lf 35737416605737) (lf 6510321741) (lf 3211631)) (node (lf 46731190509573) (lf 1581213) (lf 130857454854310) (lf 10469531676)) (node (lf 10805829783) (lf 109964384813188) (lf 140203907735727) (lf 123157785346106)) (node (lf 88858040197222780681601030) (lf 53331750395977) (lf 3227907) (lf 131955757547606))) (node (node (lf 9887797112474236461060) (lf 132504104607917) (lf 69825364418591) (lf 12214919222)) (node (lf 100615985504407) (lf 69823216705591) (lf 7584161833) (lf 11274838056)) (node (lf 35736342732817) (lf 468414498119122952) (lf 9445818464107210014928) (lf 139650862661696)) (node (lf 128104447402121) (lf 6107619411) (lf 3326223) (lf 128104447402121)))) (node (node (node (lf 1597573) (lf 486415151055323172) (lf 122060220711062) (lf 3260715)) (node (lf 2214731789) (lf 104465886920854) (lf 123710025212113) (lf 16107233392)) (node (lf 87971199107208) (lf 9371810785588751483038) (lf 16040943787) (lf 11543412780)) (node (lf 123708011454609) (lf 1794243) (lf 8255283293) (lf 117661166649416))) (node (node (lf 13221568645) (lf 12819243183) (lf 14967087323) (lf 3244363)) (node (lf 1204243) (lf 1531963) (lf 59380608024612) (lf 10201235480)) (node (lf 990879889489084556) (lf 680003) (lf 62129856929895) (lf 126456051843126)) (node (lf 3020234789) (lf 14832738445) (lf 140754602934462) (lf 983119))) (node (node (lf 79791760533807327459983364) (lf 35737416572945) (lf 6241755165) (lf 3252619)) (node (lf 30238247673875) (lf 1564735) (lf 130857387475110) (lf 13892812828)) (node (lf 14966579355) (lf 98530627489893313900199942) (lf 62129856946257) (lf 139650460008506)) (node (lf 127005875314855) (lf 62128917192721) (lf 3326211) (lf 131956428636256))) (node (node (lf 112711552868493) (lf 132503030800529) (lf 140202833862875) (lf 12886007872)) (node (lf 118209782145171) (lf 69823216672799) (lf 66528037642281) (lf 13892911144)) (node (lf 53330676293657) (lf 128107132035269) (lf 9445818464106941382832) (lf 688195)) (node (lf 1044931881915957384) (lf 51132995510293) (lf 3227927) (lf 1044931881915957384)))) (node (node (node (lf 1597587) (lf 1062946280693907596) (lf 123709622395033) (lf 3326257)) (node (lf 3288604689) (lf 104465886920854) (lf 9445746397716005126304) (lf 17046757502)) (node (lf 972865490711134344) (lf 35738289111088) (lf 7315742765) (lf 131952938975276)) (node (lf 3422855203) (lf 6241787981) (lf 8188166236) (lf 13422755912))) (node (node (lf 73735) (lf 12819226791) (lf 53332555817045) (lf 3178833)) (node (lf 10403111059) (lf 549471593488007194) (lf 61029808365639) (lf 131951596797976)) (node (lf 4228128799) (lf 1613893) (lf 69826438324327) (lf 105565599039546)) (node (lf 1368103) (lf 647239) (lf 141304358904001) (lf 14362001492))) (node (node (lf 92919001325701) (lf 97318524526761) (lf 121510666272924) (lf 10201653272)) (node (lf 47832447000599) (lf 69823350956091) (lf 7047274569) (lf 126454307012636)) (node (lf 1318945) (lf 7896134315035445444742) (lf 508967238281003088) (lf 12885549120)) (node (lf 8486285992611741450374) (lf 132506252353741) (lf 3178765) (lf 15436021862))) (node (node (lf 647215) (lf 3959873587) (lf 140202699612375) (lf 13422878792)) (node (lf 1253401) (lf 106115691372703) (lf 128108608430249) (lf 126455112319016)) (node (lf 88521357631641) (lf 8560226109437932765320) (lf 1007667) (lf 15033172035)) (node (lf 58827831877675) (lf 414377900465750036) (lf 3277083) (lf 58827831877675)))) (node (node (node (lf 1409359877) (lf 4228259887) (lf 123159866572952) (lf 3195205)) (node (lf 11879456909) (lf 66524816023607) (lf 876643) (lf 100065759117336)) (node (lf 10404368998033204142098) (lf 35737886392352) (lf 7584194605) (lf 105565330604086)) (node (lf 6644129827) (lf 7315628109) (lf 69827176546398) (lf 14362001487))) (node (node (lf 1122439) (lf 26941189365801) (lf 51133398294557) (lf 3211615)) (node (lf 46731190509587) (lf 1532077) (lf 495453140528185382) (lf 94568469331996)) (node (lf 6375596059) (lf 5704884293) (lf 110621361574202983892762670) (lf 12482895930)) (node (lf 56628003282983) (lf 1695943) (lf 141304291655872) (lf 983124))) (node (node (lf 110511187435657) (lf 132504104607919) (lf 69825498701911) (lf 11275395112)) (node (lf 84022336846697872777953286) (lf 69823350956079) (lf 66527500755017) (lf 94569274638376)) (node (lf 53330676293663) (lf 44535120453701) (lf 141303419363505) (lf 123158187999296)) (node (lf 3837174991453258285064) (lf 132506252353681) (lf 3211535) (lf 17046683768))) (node (node (lf 1433745) (lf 3959840787) (lf 1843297) (lf 1106004)) (node (lf 144128933447761928) (lf 105015911309487) (lf 128108541313192) (lf 100067101294636)) (node (lf 123708011454623) (lf 647245) (lf 67076786634802) (lf 16107044931)) (node (lf 102815948431523) (lf 51682885648406) (lf 3326241) (lf 102815948431523))))) (node (node (node (node (lf 1106053) (lf 59926672416811) (lf 999917878962077846) (lf 3227943)) (node (lf 1695919) (lf 252231819058266134) (lf 53332622835744) (lf 15435874311)) (node (lf 88520954929289) (lf 140200551833775) (lf 7449960547) (lf 109962706092076)) (node (lf 106113677861009) (lf 1925325) (lf 8523833403) (lf 13422420040))) (node (node (lf 4630683653) (lf 7449468967) (lf 6241869851) (lf 3342663)) (node (lf 14027071633) (lf 66524816023593) (lf 7315726405) (lf 109961363914776)) (node (lf 51129505521691) (lf 1153027620231053472) (lf 132507057627309) (lf 12214501430)) (node (lf 2751766563) (lf 15906480325) (lf 140203773386943) (lf 15436734566))) (node (node (lf 22541666164741) (lf 62125695672361) (lf 6510321693) (lf 3285391)) (node (lf 10182728842672787832836) (lf 12953428125) (lf 1071984270166769830) (lf 13087506460)) (node (lf 12819112095) (lf 112163408068740) (lf 140203773485287) (lf 126456320278586)) (node (lf 88859811120685952352403462) (lf 62128917192781) (lf 3252619) (lf 14362280022))) (node (node (lf 86321394720901) (lf 132503030833297) (lf 105784551419033653416149022) (lf 12482723847)) (node (lf 118208171548823) (lf 69823216705583) (lf 8121032777) (lf 13087604776)) (node (lf 53330676293661) (lf 468418346611146760) (lf 9445818464107210014896) (lf 13422362691)) (node (lf 96768366002312) (lf 51132995625029) (lf 3195157) (lf 96768366002312)))) (node (node (node (lf 1204359) (lf 486415151055323148) (lf 123709622509769) (lf 3309867)) (node (lf 2214731785) (lf 12752183462) (lf 123710025212065) (lf 983047)) (node (lf 972865490711134344) (lf 1581121) (lf 1941613) (lf 117659287601196)) (node (lf 8265006124671624773776) (lf 1925339) (lf 8188166236) (lf 123158724870216))) (node (node (lf 13221601413) (lf 11745452199) (lf 14967070875) (lf 3260747)) (node (lf 1543675923) (lf 549473243359494186) (lf 57181181870116) (lf 117657945423896)) (node (lf 1302559) (lf 811075) (lf 69826572574823) (lf 131953610063926)) (node (lf 2751766533) (lf 15906480269) (lf 1153061708313116862) (lf 1695864))) (node (node (lf 79791760605864921497911300) (lf 62126769446953) (lf 105180088500219139439820828) (lf 3187075)) (node (lf 47830433718291) (lf 35738356244535) (lf 1908841) (lf 10469670940)) (node (lf 12819095703) (lf 98531217785703672605851654) (lf 62129856946225) (lf 12885450816)) (node (lf 100617059360931) (lf 101553310987325458780586000) (lf 3350935) (lf 15033368672))) (node (node (lf 385041) (lf 132504104607889) (lf 140202833862871) (lf 548871)) (node (lf 118209782210711) (lf 96114251522628260181950494) (lf 66527500509225) (lf 11274977320)) (node (lf 53330676293649) (lf 128107668906181) (lf 9445818463007429755056) (lf 1597524)) (node (lf 127555161366664) (lf 50583239802948) (lf 3277079) (lf 127555161366664)))) (node (node (node (lf 1597603) (lf 1433647) (lf 123159866687688) (lf 3211583)) (node (lf 5436088337) (lf 104465886920854) (lf 9445746397715736690848) (lf 85772107743256)) (node (lf 118757994471560) (lf 35738289111072) (lf 925805) (lf 11543707692)) (node (lf 2886000675) (lf 7315529805) (lf 884828) (lf 139651399532616))) (node (node (lf 188423) (lf 16040452263) (lf 6510321755) (lf 3211601)) (node (lf 10335994003) (lf 12819325099) (lf 495453140528414790) (lf 10201530392)) (node (lf 6375612447) (lf 5167980613) (lf 69826438291503) (lf 12482797626)) (node (lf 30239321546787) (lf 778319) (lf 141304358772929) (lf 15033172052))) (node (node (lf 110511187370117) (lf 132503030849709) (lf 1826911) (lf 10469212167)) (node (lf 30238650327059) (lf 35738356211759) (lf 7047274537) (lf 131951865233436)) (node (lf 35736342749213) (lf 8486430125394151096454) (lf 508967238281003056) (lf 13893107776)) (node (lf 8486322024707295297670) (lf 132506252353737) (lf 3195149) (lf 139653412798566))) (node (node (lf 9961593105864873607174) (lf 3691405347) (lf 8265145767599913156766) (lf 1695751)) (node (lf 18143619768341) (lf 140200686117047) (lf 132506789159081) (lf 131952670539816)) (node (lf 123705863954589) (lf 8560262138234951729288) (lf 811091) (lf 15033983072)) (node (lf 10994736874783114616866) (lf 50583239688212) (lf 3326235) (lf 10994736874783114616866)))) (node (node (node (lf 2483101701) (lf 7449485359) (lf 1794139) (lf 3227973)) (node (lf 10805715081) (lf 31339772715033) (lf 811043) (lf 102264782405656)) (node (lf 87421711769747) (lf 12953575601) (lf 893005) (lf 12214362166)) (node (lf 3615787041520735256611) (lf 6241755149) (lf 69827176546366) (lf 14362992726))) (node (node (lf 1237127) (lf 35737416622125) (lf 6241869853) (lf 3277151)) (node (lf 15944596496389) (lf 1532061) (lf 495452590436827174) (lf 100066027552796)) (node (lf 4228112407) (lf 5704818693) (lf 140203907735787) (lf 13893058618)) (node (lf 56628540153895) (lf 1827023) (lf 141303352131776) (lf 17046683732))) (node (node (lf 110512261177481) (lf 106114751766697) (lf 53332690001951) (lf 11543085063)) (node (lf 84023517438318590189256710) (lf 69823350956063) (lf 66527500754985) (lf 100066832859176)) (node (lf 18143888220177) (lf 40136939708425) (lf 132507191877809) (lf 126456722931776)) (node (lf 3837174995301750325256) (lf 5839167571) (lf 3244303) (lf 3837174995301750325256))) (node (node (lf 1695889) (lf 1499191) (lf 53332690051105) (lf 14362001415)) (node (lf 252219172996694036) (lf 105015911309471) (lf 131957033337000) (lf 102266124582956)) (node (lf 88521223381137) (lf 745551) (lf 1040507) (lf 983107)) (node (lf 1053937981860438178) (lf 47834259308566) (lf 3178789) (lf 1053937981860438178))))))
set_option maxRecDepth 524288 in
private def p2251438 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17b22f4c64d0bd1187632686248bcf194442945c38ca2170a2f1c6510c39177e32885e68baf19442eb45db8c9e176a1c1c631070501de2f180768bb7176c03b45cb8bbe01da002c5cb000917362e68004916f00dc45b4539877214e23fac4d70fe9200601a880091af13dc46b47398e7e1ce2432c4d310c92186199886090af09d442b41c78072071a0e2c0390389037601b80dc8a770ee429d43d187660f4229ec3b90a7911ae1db846a88cf0edc2334469876e11a21a0c3290681013e01a804e809b00d4026435180760d421a7c03b069d0d3601d834c879f0ecc1e743d387660f4a070c03701c1037e01b80de921f0c042d84063807a018a079c03f01e503c601f80f083ab01040ea4549878215220ebc04103ad11e61df847886870cc41a1434586620d1223dc3bf08f511de1df847686b30ccc1ac435586660d521abc33306ad236611988d8901f00fc407490d85ee16d4193490b8a5e21623cfc40d0f3d242645c8592920f0f7c06a83fc917f0d4c45f45e18bc201da431c0df000a218c2f5481788ce0e0c40b863c8b87170c002490580a6079a481c33906c9240622b85b091ff11042c7482d814a20b2133c0ed0521095e1338257011118ae08e82b48a730e0c29c862b0ca2191247ec0ef052123ee23785b091f303a420348f7811223d601f8041051919a639f866891e7018408b43ab8a7e16aa1d1c3a3075615aa478c46508c62062477c3eb07dd23b62da85410acd17e603b85db0c9e17e2475c5470b55191e06581108bc3191c2f048098e8a1d3422e8742868f0cc41a347398e72202436048e989e215042b64455824a1152473c35308090fae2bb83eb095d210e148828f01ca210a1d2c52b0b3d0bd61d283a306e10bce17a82f30111209e134882691cb0c1c184808891c703a408a48e180b602aa46fc5930ae60fba46ec3df07fd236e2bf85928cd319a404448d98a1a07fa46bc26d00be07b246ac54109e213121f2c3e508b20fea469c57f0b41187e326861e91a301840f648a781960ffa2e9c64d0ba521463b085170eba1d64402c4410b2d17962a084c2878b1f742f28797028e051409781550d261e0c3d888050fa223443b2885102ea1b6c4538447063a0c5c2c98489043a160c2c083c507962062453c29d114d23460bc8850919f1614466c4470b2520160bd88508bcb04bc04281550d261e0c3d886950f662334467806102ea20140bc86fb0db61f443b28447063a093412080770bca165c2c984890c36160c2c083970c6718cc1c148cf90a21f72466c7dd028e051445382a305421ae403086fa90570a4c1488235105521460aa80450d721a543d987bf118a1b6c060810501fa0a8c15580cb0e66214437d48cb858a1b6a428c09f10a202240a38290919306b40f048c7848a0c72462c2bf05921d3438c88c38b0a20da460c33907e522fe0308376917b11041f848bb808a22c245cc57307e122de06880cd0b8d22d60da829291330ce444c48b388ae1032458c1b503bd20560e48814915f035414247e98fd201da456c24b11570aa418e45dd8bba01da454c49b096d229e1488732845708ac10048a5839a0a3a451c167063922861ef83f0911b0304446489f81da0a4a316c62d070522760b0831691370f7c1f74899893612aa44bc0e90815225623f80fe912712bc2bb83f291230ce4412488f86720fda446c16300960412445c0e90521041e08381e6911313dc2b7488783920a3a31dc1ab03c118be31d85c9870617243174203845e068410148858b2a220e2b884ac900b05ec402488181d20a4a43fc1bf050521f628e87ec90f700dc01c828690f312b42b8859090ef135c0df81da90eb01dc17785e10c8e1862439c5170b2121c6072808890df055418b486d85b60c52435c25b011121a62a081cd09890976137825d0111219e1ed80888c5303a420445c18b8218a41c14865893612b2431c6510b8521861ac84f506a9217e2bf85908a0f140428384aa90bb0f7c1fe485b86ca024c1b14859893612e242bc2e50509043e20a810e90ab15d42c948538c560e0a428c1cb0525213e14e831c909b0c0c1828088909711bc2d6484985ca1d92087c181021d211e22e85a0908b0c0414842fb85f20bec044484383960222420c26303dd20fe1848290907b07340f5483b8a8a022241cc57f106f14842c848358b0a164a419c5730b2520c60e48292905f126c26984ae9053072c414482d845a20ae0a3808890530bcc146482784b20222412c3df07e517ce32885f284bf209412f82630ec12096380826b0e29182e328860a8edf1dbc00c482387ae0de2410c67d0f36022240fc7390cd20062306c5f50c8e183240ec14d0241206e17285a0903301dc1c185dd102f19443154815851e0a4c0a780f29027110c408c1670909203e0a480b501e120360b0831c90170734264480988a611441c848078896164a402c1890111200e22583f0900301dc02785db0c9e17422e7c0770b9e17923ffc44709091ff6136805b03d91fee0b683168ff30f7424a47f782ce0c5a3fac49b0fe706b425645c7800a01dc2e186510bb9171600285c70b891fc603d807d06151fbe00283830b8a193431647ed8b0a16423f5c3dd04da15b23f4c5db0c9e184a3f3c18302ee02223f2c4f3039a07b23f1c33907dd1f861fe857b050910e621c845909091f7e27084d30fa5) (ReplayFast.packedGroup 6 0x17842fa815b07e615f413d827d0b8a0474023894d056607ce188810482b715ec1f1862a827704ec3a0815b03e61d242dc85b50e8a1d3431bc44111b507ce28b885f0b2e1d3422085b70e89056e09d869f0e821cd40f982ab13361cf439b85170a26147c3a4889311b6164c46f874d0b0616cc2f387450c6e05b44ab815a9127266c39e87370cce110421d87450b661d3440b881902b20b7c18b481784820b7418a41f382761d040f9874910be165c3a684410b661d123aac1d1098907ce39a869f05561cf439b8667049e155c4cd85910b2e0c7418a85810b0611240ac8229103104ee09d86ad03e616142c8859308821ac42dc85170d6917f619f81af112507ce35082a70d52194c3518585128a16442c98441073a10ec358897d0d6a16cc35c82d5131e0c5c18a85011282093440c413b8b0a25f409d87bb03e616e43db84678b26111c1e8c2c50d9d0ba613a887e83e70aac3cc876d0cf616143ac8945128e266c2c885930b9e0e740f98633086e10843db85b30f7e0b5446941f38b0a05ce28985908277161409d87ed0b26112c220839d0876144c0b9419d84f607cc15a417382e602ec06182e90b721a0c3d0877503390ba6345877d0f52067631989390b9905ce18782ab125e25240ce85b90b6e1ea43ed85e702e618b20cec2ab129224bc18787a10f9a179c31685b502e61f4209dc585102e1d843aa874f0cd616442c9844b08820e7421d875d0b661d9428986330bee0ba405d80c307d2173413d857d033a0ad4157813b02390ba631685e7055605ce174817285cf0f841f7415b855624d4450816b111e179c31b863d07a21224241815b08d505ce0b9806f0092041404a897303be162c2e2827d07c615f424d894282e7179c31e86330bfa0aac174897b02e60b9c07f81050b42011c23383df019e254a40bc2ab0b0a25142c8859308820e7421d8513128e265c4cd897b07d226744cf85b313420b5418b85a101ee268c01d866f07fe205a4d1c8190eee0cac1ff49a18d261e0c40c499f8d161df440c499d8d061dd440c499b849a26660b4831c932f0ee43d087a9131e16cc3d849958e320b2436d49938dae0b2438a49918da60b24388498f85aa167a317c2ab02be0ba42e7444f8c5e113a4c6c2c505861af209cc139056103ee07d8972931711044c4c5170b1d261e224851b0b1d261604b855a93070ecc1db848290f70cb419483ee8cc721ec331498185ca0a0a4bfc3b3077215524b0c49f12c125f62c2887292f724bc4a4881892f31c2432f8703103125b613d896c8c77011c31d4911850624441424977869a12ea4bac46f0ff223942d7458b808e06bc0f045898ae616242c5894b0c6525ce0f0819103bd255e19e833907da255a0d5c1f5041a083c0d5806492e30b8c142496f85ee0a424b6c27d0b891b9e3cd86e692d70f5424a415f8092057c0824969836a12e24b3c3d709292596065829092c705b418e42ed85da0bac2ee4961834e12b24afc13f01fd25760ed801f03bd256e16a891a927724ec13a871e92b300dc01a810288b7116c242495787a212224aac24f0635254e31985cd0e0b09ec382495187660edc243494f87360fda4a6c047005207824a5c3f107320fca4a1c6050c7a071c2c382e5115e16844a1846692930cb419483f2928f05641698316928b0904168831485d3161c4a082e901fd250e1f0842107e10ba62c3814105d1250609a81370b4124fe2fc8172927b0ee41db859c92770cb4197857c927309ec0d3849f07d615f249bc3350061249e16a8926926b0f8421a83f085d30ba42d046e7801a1b9a499c2d511390ff622b83fc9263032c14b465d8eae197248ac00d122924be01b80350201130e1a4852b098524b61e885c10c69211e2c382d5108d24ae11a81d49253161c42349278b0e2496297859e924718741a74921837e135c48fc49b0975245e006891692270034489416b809205ac082491d87c60fc232ec017002a003432e460d823a18340fb491b848a0c5248cc2e504ea0a7c42b89110505245e00b8015103d245600b80150c991b9e00b86e6922306ec488485388ae1212170c2e110a5244e00b80150cc124460db88b690c3092c2ad485384ea06ec141478587ba16cc24c47818486144440c477b87ba16cc2b747778afe234c18b83150b2604dc2108467012a1dce2e786428edf0c0415c476980ba0f6c05541e583ca0a3a3a8c05301551c1624f857c8def145c37b46e7802a1962363c45d11a51a962e2851f0c59006634280188d13195435246618d221b9a32ec66d0d8d196633e876e8ca31a04328464f8d12193a326c6590c99190634a86408c63197431846258cc2189230dc6750c350e461de88608667010c1994359877a0d621aac3bd06a90d5e1de835686a30ed41a8434f876a0d3a1a6c3b506990d461958350869f0cac1a7434d86560d3200bc017072100360068390802b00541c840198eee0062352c6a500311b9e3c080188d8f1d4400c46518ee60062327c77b0031193636380188c831e1400c46318dce0062312c7050031186e3b48018871b0e3400c433386660062198c3310031173630d85cc8c2b186c30a46118c361842304c61b0c1117f630d85fc8bef186c2fb45f18c3617c22ecc61b0bb10e0e320838280ef190403b40058c820012310c6410c41181e32686068c03193430045ed8c9a)) (q (ReplayFast.packedGroup 6 0x28ee131856885d30b3c1744a39893613542564a1f812e02542ac498b93160ffa1aac04306a90bf60e582fd051d27e61348a1e89b7136c29789f8902b004c40a455d839a131c2ae81e8946f03b420643cb879605bc2444a35866e0cec3f74a338696247e26a891e94630a4c0a7828e945f054c2064a2d8afe1672515c3010b5528a62258594944f1b44163870e92db111c4b64041807e01041494a2582c6111c2444a2383960c1c1474a2184c2287e02981ee943b073414945098a3a217a079c0b501e512fe24d857f1032172c28985350a12181c25f8a1b832e071250cc2dd0a6e167a50bc57f124918be220845d0afe163c241854d0c5d200e0608802942b23643b74a1386ea0e9c1a349978eb6092c387490b88ba242c29781b5132d28463ac824b0e19185630a8632941b145c5064a0f85da177423085a0941b126c26884ac941703ac3444a0987820efc2d44a078936134425c4a0580c207ba501c05f03dd03ce0a480f286d313141b484cc940311b42d649ff83a20a4a016c02d068d27f62bf88cc922b1b3448a49fb8afe21ca4fcc34b08ba12dc2b8859c899713d41a984ca81e3005400b83330ca211bc2068405082203c24fbc8b90b1d05ce2c0817293eb0fcc2bb84aa8a07127428149f384d209641798089052b039414a49f1867227be22588de937b10fc4de49ed81ca04524f5c117028a044a4f4c1cd03da045c089814510d5279e10f821b0971279613581e891d313843a5486791d2278443340938122024c2ad47058e0a16424f1c46f0b6616a24e0c9d913c6164c2cb85810a4627024f1c437088a26e24f0c5410b52054c2d549df90fe06fc2bc84b893bb039441f49db8a8a16aa3c0c2630acd184e16b82d90b9e176c3098781086e11144d8863304a627662c085150b211e062ed86130b26165c2c085830f02206429182529067110441988bc8f03146c3c049d78c7a11a24eac437088a179a4e9c441090927462e185dc939f15ec1ff49cd8a26069c3f749cb869623724e4c5170aad271e28b84aa938b10ec40c49c3872620624e0c9bd137126fe21b89bd8b06164a4ddc5930b220e7421b862c93730c5418e895305ae26de0b78818936b09340b7831c88b3117c22c88189367111c2cb49af828a0a42288c511135d26c61218781103226be2c08590935b0f7c45e49ab82c61ffa06ec0af01b9242e268890a9353117422f8874934f0dcc4d2c3350955268e2a084cc933b24942b884b6932f0a3c16685a2931f0f7c1fd498b8aee12da4bac5190aad0e5e1cb881892db059c244495385b224fe0ae83169273092c18c4919845e06840ff486b84da21aa438c33506e5171e2ba859e81a70bcc147829103a621c2067c0d3019e171a43bc1ad048e21da2e1c27704f2170a1d5c5b306020eaa484c2c50d8120ee28b898b06721c162b884aa8cfb15fc31dc2db0b4118be22e859c89870fec261859c8c2314843f945f7895615dc1f745e9856202c4282c2af0562141408e85f70c65162e21d8592856b0b9449440b989d202e211ec44b11b5082e16685ae83e71e844ce41a58f1e0d4c3e0419d8b0a03ee2208592817302e434f874101f60b14360815b818204c6225890881f702e434f82ab0e821cf439b86670e6a04c42b985810b06056c2c688df07e20e6c01380c1017618cc36085cd059203ea0adc2ab13361cf439b86670b2e112c22486c10b820b242ea815a81f71bfc12280fb0639056e37f8245063a0c5431d815900ca206409dc223041d04c605c87410b26164422586c1059204ae29086fe8193145424e87f2817304ec05c80c90d5a250c162869682530ce442d411b8a3e2062064c6ad0d4216142c98449087611042c8897d0d6a144c15389450d521a8c319861101920b4c05f891b062e09ec0fb81310565032635486a30bce18f435882a7128a194c40c808b049a0c7418a808f059a0b540ef86b908d206d406482cf0d3903263558655052e032c42e86af12ea03bc41d40bf85a624e418b40b98276056c064897d0f321db433d85850fda046c16282c30b261b3c386839d017e02e421f81290a2a18cc0ce85cc82371fb415587bb061e1e643b6867b0b0a119c16282c30b261b3c386839d02be10fc28a81f30c6618b4393812b047a046c31d896c82570aac0af87990cfa1e6c33d862f0b9e1efc097825d1219046e0f8823d056a18ec08d812b0b8a069410541f385c21c243db87990eda19ec0f98819087e24fa233c58508cd09f622386ce83e709d43cc876d020a03fc02380d5123224443da87bf059a212a064c15b05561d644a3899b128a16142c885930cf61e6403b860f0b9617a41ce876d055616142898521103210fc21184270e0a07dc0f982b50af209f40648027004a12ba0f9c1f705660ad413e85c5008e07cc2c5415b92a6056a4b8c27d12af0f8c2be495392861fb4290898c929b089c10f81da92871614403493982620ac249ac21f0a7124be24e84aa8e1309d4068897082b716140ad85928c5714fc2d4415b8fda14840ad45f5836a0a3a0adc44b0fda056c36182c90e01140e316849f0b89056e224843b08960aac2c2899b128a251c28182c90d96195c362815b1125140e224843b08961614384865f0e0625e40adc5cb0bc2140c28285f502b602ec06185c5023a18aa449c6570d8a2062315c27b0569056e155892f0b96) (ReplayFast.packedGroup 6 0x73427984c88a7317bc29c859c94a304242f4c17f077d04e609c85e8948b07344f4476b839a1daa0bcc18702f202223c0c4f30f01290e23a85a893e70b5c121831481e305fc044400d801a03c24e0c7250fc926be13081e6931315940548566930b022436688fc926b0104366860291ef0104366828f0522074c072808891cb017447248e780ba0222472c17f022d21ae280893490cf13341ac84c4909b13cc2a084c68a8f151c26648438602212a416c4e109ce1e4a00bc40f092d00560068015002e1942415c54113c5209e20788e68fcf150427885648f67093c18e47af89e21792205c03f0086102a3d5c54501111e8e065879f836a0b3414642fd8a82131203fc07f05f91e6e03f88268ed701fc4f940f180fe03c23abc07f10cd1cfe03f89ae81a701fc069472580fe21aa006c07f0019005603f8014802f01fc00b42f380fe0bca385c07f10591b3603f88e48d5701fc42642fb80fe0bea301c07f108512b603f88f684af01fc12b43bf80fe20aa12ec07f04b9022603f8088877701fc3f341ed886e179a051c0a3015207b21d8c4e509590e1614e82cf062901fe3cd86030f660ec43ab83850b0a01fc4a186cd1312180c3d983b10eae0eec1df843308821e8c2db8a508cef0f7c3f1460387621aac3ab43b187621eba002c0050c0606ca1d8ca450e4a01fc28b876b0cee0ec4270829d0b2215d42b885810b0612ac385859707320b5c16c89111032261418e470b80fe145c52287250ed619dc1d8829d09c20a1418a83170e0a165c099825104860e6440c46ed86960fea28dc51b0b2d0f0612783148717146c1c4c44d0b2d0e161c58389070a244c1df83c105e216c2294c51d0b210f2e060844b13ed0ef622e885c84e310cc3cf411b81961002043c34b120501fe1e083bb0a521eac08d85650f5e0ef42d987b30f360f2c1e083bb0a521eac2b285b90eae1bb4153807f0ad2021c13885b30f6608ec1c4838b070a236c18a844b05aa2454160891287970f041dd85290f561cfc2b443bd87820eec29487ab023615942b487af077a1c941e589c10eae16d43d9857f0e161e8c521879a93831c2c3d1823b0ed619dc1d8829d13810f2e3d5811b0a520eec1e085690f461ebc13283cb0ead28d60718292879708ec1c4838b070a098c16486ed122a0a9c45143bd94ba28d43d1411b8f5e0ef408d87a3148a1c9414e876b0cee0ec41e587b30afe0b6c43685a10b3e217c46d83170a02087c1ce84211282025440c4a4594ba0e241c583850b22164c3cd844b122a0b2453347a78a0223c23cfc15509290f2e29487ab07760efc1e085b30ad616bc11d82cd0629046e52283bd0f3e1ebc1e586ed054e1dac33b83b10e4a254c3cd844101f6237c2cb85830b020e6c08d89b90c660b5c12685ce8f1305bc2e7411b92a61dac33b83b1062e0c540b7824102350f2e3d584cf09e613dc3d38789148a1c9414e849b0ed619dc1d8817312a60f2c21b8445137218cc2f389e70c7a19142e7853b02de026425b8487069611aa1e5c95302e6126c3b586770762165c2c983cb0a3e160c40c89e7137129862208a5b8672237a522ca5d146b296c2c9479f88fa0ef418785290f560eec1e085990b7a1e7c2b54a09837e0a223cfc7af0f3e08ec41c870b04c61bb43b5867707620c7440b816f02ba28d23cfc2a70dda1cfe1318a60877b14a43d583bb07821d5c1de86ed04d629b42b546ab858629821dec7570a521eac1dd83c1077a1e8c2dc856b04ca1c2c5048a68877b1ebc3d5875714ca1aac1c58389070a0ef415d8912877b1c941de87b30b6a28221dec3bd077e0b9442b892901961e7a355c7570e7e298c3d186ab05861c2a355c79b0d5629141c4838b070a03041628914948b29143cd4a638f560eec29483c10b7215ac2dc8a6294d320e43d9473f8f560eec1df8a690b72062c39f84950f6629ae21988da94d31eac534873f14d529a63d185b514d21eca532c7ab14ca29b62da85b914d71ecc3d18a6994b6236a533c5210e15299615087250a521eac1dd83c10ad6298e39f82650f66298641c870a94bf0ce4258473f877e0f0439f4a5d87120e2c1df8385078216142bf8913121e1eca39fc2f70b5d14a6294850f057a1fb439f4a5b88821e6a52cc2490c25295e1248818901b0aa4406452987160e142944a5585520c52529c5e7047e09242ee4a51830a12524c0c27513010bf651882fd0111293e1508762949313940d7833f1491293637784e90f79292e28b87d89493145c2584a478fba1f3c2d987d8923b030c2fe42b3817624720f8c1f105652916220852113ed290e29088fe94830b344694a3f89ce0ce44fa4a3d88820fda2f7c5a10452167203bc0770c911786290858e81c317842f780e0946b15fc0b9885f0b26147c21b881893d328c414781a304620c322fcc5f902e1274622b890e919313ac46449b180b6043241dc4e31075244612889b0853f0a7c48849af89e627a2023c035008d26a61948a3493430edc4d44459876e1162067c037019d23c61db88f0933f1ec44d049558f52267a449c2a712a91b2e36588929057010441543c5813e0f1240ac0111029266e18489ae922f160c2c54905854a266a44cc2611209135626a889892271cfc48b43918f5e244a1acc04307210d5e02183588343010c1ab404983420752023c049008e27421e2c3c5031d))) (q (q (ReplayFast.packedGroup 6 0x2372186c087065a00ac3e880c70db6110c08b89eb031e02940f789f114e61e5a063c69504fe03d4092827d0f92110426d805500b601843cb80c701bb1f5c0e6807f0526291418640c787be0d2c1ff83fb07e20fbc0a080af004e037406385df0bd5136e34a811713d605fc04481cb03ce1c2c147445d84960c72196c0870fba1f443b28693005609fc37d82a704fa1f2453686db02ce0cb440943978a42165a196c8cf0ffe228c4db8316861b038c3204087810e239c3ae4087865a00ac26d803d00b6021c13e81cd0c0628c41cb8088810f0cb426d805b0056021c07183bf0221021e015832d09b601840d08897008a0c343e787cb0f6e1e3c3e084d3010d0c36030805b00aa00f449f830d0f3e19840e4807e861b117418687b902361e2a186c603059a0c3432781c900fe24a43a3430d88ba046c409830d0d91136e196802b09b601040e6828f03ce1c2c08b44db89b600ac196804104fa298c31787cd0f9e1f2c26c852f140e249c0da874503ce01fc11d82610aae1464388462f927e242c3dc862f0fa5242e31b890b0f75298e27b8a7689b70684015889709b61f2c3db878f0f820d2c53888dc89b700ac19681a1112e0104531893f08ba136c3dc87910fa60f24220848289b7136c485879289b7117426d811b0fb129de0f7872504da03941df89ec94c7298c3e187b908ba2174538c0cb0225298e49f845d061a298c36488130f15298e4f58725146606d40f3493f861a2902200c85d0801046e26e834b02351006200834b0f150f6e27b83da9257134c1a5845d0235211e07181128f3f211c3a545e98d761b5435e849b0c21046e08d879e87b70f6c1bc432d865a1edc2f48809847a1b4a2f4c12510722642196c32d0c6e1d62196ca6312560cb4015827d0bd11ffe15389b4865b00ac13e832d02ce202422e87fe90130494520432d84fa294422e8809065a18dc1538817127e1b3c3cc88db086e111416088510e19294615f86d091cf00ac13e875b08ba1d6413e875b10ba032c04f48b38936135c30845e98c6e17a43da427d81d2027e0898111013e0efa015c8e704fa00ac3b288b30fa2105c3df80610d2a2944072844114e607bc3928a7094a3239c13e802b0eca22cc20b8061021a09f43e888e700561d9445984170f7e018452886db08860d5c1df80a714e60dd453ac33511bd29ce27b8a718fb629ae28b859694d3191429d495b83ce0954130808891671f4407484130f7e06844ad86db1166204a342c1cb03cd09f6473827d0d0a29a407480e50216105c2bf88730f9a13dc39281ee94d309f401588e714d20184086868505221c2c2bf887303de13dc3e64a6983421e3c20b895b0f6e27c43694a2f862e0c5404a823f0bf10ef624d89e684fb0ef413e80cb01d21d6c22e8a2f0eb10ef613e80cb01d20c3452083bd14d129063da86d10886236a2f4c8470e810c3615f82c9061909f652088e700c217a413e4a6993fa1b3a2f4c5e902192906520841694bb06d45194a418056104c14881a111662902517c85d0eb51e7e1fd85730aee16843cf84ba82eb0154516810d02ea0222516c05b02fe0432078c17501e1256e074804105220a4c5288235021a016c517808891cf239c4ad87be936f09044d0495b91ce1bec3ee87650fa20a9c349827f12b61f2422089b70db6059c46787ff062e0c7410e824d134126de2c98585057e1d324adc8e70df61d943e882a701d20a441668317062a059c122899491cf239c3ac88e70c6e1d72473c8e70de61edc3e782a711b6112c3698991057e256a473c8e7125718dc37748e7805618dc47387bd08ba0fe4153832d1012205c49f82a70f721e6451688db0a6a111421b89b51031239e31b87bd0c6e0a9c3da80e905220b3446d88d308ff11fc18b422f852624ac1484049845e0122463c315062e09342fc432d86560cb43b8845d07f521464ec89b710a1223e04785f8907b0d2c3644809806e00ec20044c3807a239a015c02b039a0a4c08580e910790e5e11c886680570e5c3ae8765005627f4361439780560e5c36988090fa110e622587b6872f130c0158a5d111e1bec3e486db02ce0a9c3d887830d2610e422387ff063a164c2cb848908be09341208581072d223e015827d91b618dc13e4851854e231a261c02b14ba03a414882cd09861f4437d86db054e1fda261c02b14ba130c3698809847a1eda261c0e905220b342618851054e2022428c6e1119e1aea404c31702ce18dc36744c381d20a4416684c28f4f110444744c3898627f435d44c3854e0af418a8317048a059c35e402b80561d943d3875d0eb611742bf8759082e0f7c42884f109851e9e015875d08261d641b4ca610ea500ae52e83690fa21dd434186f300560a9c2bf87c10f6e0afc3a282d5128a236c18a885f11a6167c224824d0f4d0da6537802b057e0da416682d5052220243a1874111df032c42e43698afe1b1c07d87b4861b20e4477402b86d2074c52880e908260a4408682bf061a01ec0a58063005629ac096436985260a3c07482cd14d20da43e8495b92b61d12534ca6914df1efc536c2bf033a1d32534c28f059a0a4c0748369882e29a4295836894d315fc2cf493f85be24fa533c0370076237433f4a65848a076a477c70f108e1bfa447c33911de223a41ec83d09ea105a531c6370f7929763de87dd0afe17be07d87ce8b3b) (ReplayFast.packedGroup 6 0x1b945588a568dd701045278503039a1cfc02d807e8bd308f4358847d1502166c2bf88390bd20b242bf893d0cae2a6436045e9927a1bfc32f8a988b3708f415f8839097f0af435e403b94c626742f4803b0d62231c2bf823d09661bac50b882309a61ac423e8a81127a28644818a67097e2994094834b151e166c45446eb954e1bac32d86e50dc22ac616a87768bd3298c4ce803b118e15fc11e8a630d6212cc50c893d149e285c53388231206137425f8a6507be11c225fc6d1097e04a201dc57f047a2a0426f86b108fa00ec2f44a9985aa16822f4c93d093600e42d082d50d82184454c403b847a137c0ec84b30bd100e601d8039097517a615e82bf0bd12676558857f0d461aa43298aa70b221ddc29082d513392ac62bf88070d2e1aa432986b108fa2a042d082d50d3e22cc160869a955f18243254aad88a20e42555c51f09552aa620781a0954f152c4634aa589860dca2e3c133128215d414245338a6606ec2e34a8f862e0c5404a8a8e94f7139c52f47b3854e1eca45fc4f5117d24a60208928812f0ecc04b4503882a29ea197c32f0a0501fe020807e8abb13cc2ae4175800e05d23cfc4d70f3d256e008895a917f104c45f43db80be0f6a551c18713612a8602d81e687eb15dc1fa4035806a00e432d824f153f13b40ef40ef807e03bc0444a9d82ca0c72536c52b12e9214620a8a6c8eef15fc2cf8a810d6211f44288315043e1dda428c8db087611242bf8a8111a6167c18a831708ca087c42880950fa12a6e13b88b695330b2437f4a978196237254ac91113312a4e15f86d8951715fc2cf8a8b0b2129b603086ec8c0723d430148c793f629b22d0c8c70b4129b62bf880714d9013e0278102911f00d444749c5920a271446d493f889224fa453c2cd124911c61a588a708e12a4619c84e313ea12ac05d80c30a0527ae0ac89ea951f04dc2fc4a8d826617e2545c54f06292a26194832f0955231e40b8317026e231a543c51d0e0d2a1605b814b0521047e27b87251406072c0f440eb81d6047c05b4a0389ee1c945018088950707240f44a8182360aa453149e98e2e0af454041fd83fa27a2540c2c90e9629fe4a186d894fb032c1a488dc94f710441aa859c9047105403088228ddb060408b411b823615fc53c829d0dd929e62bf88390dfa0b2440386be94ef1c8414e879494e71a7414e86b694770c3c14c89b9053a1b7a4dcc2990df126de02d811692eb092c4ba48b5839a219a238c8b5123d0e9651d86d4823726e408d847114c626dc3588a170afe29c40e683a510cd29c62bf88070daa20e451dc2c90e2526de2bf8807107226da50bc41104f911c608d89b9142e28ec238857f09661ac44038903082a01845368823904609f41ab4a6d9072264a481c6c910720b24383482389ee208a238c4b306b6068451d81d90afe046c13f89b90d62298c26e85a311a62864403845708e2299c25f818114ca0f7c1a583ff01960434022890294cb20e4164870e897f1b14368833909aa0d2c23184650a3e216c25f4a638afe1bb640388390dd928ee2bf880710721bb44dbc2a711e31b7416486ba8ddb1b64164871688e3104447c412987be1bb208dc0e10d32046c35981cd008228c44fd86b509e623c208dc6b701c21a644dc86b114c61ad4020811b02521a9c27b89b70392072c238884110721a6a238c40f00b2017c2388688825320e434d82c913e21a5a08dc6b102361a9c27b83d7025126de51888f18e4a07a2238c08908e226da094c57f0b3e164441c852b0a1e28ec34d411b8d5e15fc3518653023613741a5859f1432164c29a8449025223c2531c57f1372249252cc11b09ba0d2c2cd84bc94af1b84527c2bf0d75275626a86c8937320e42bf82d510121bfc16488070d8120262bf82bd057e201c35e46b18c6e0c3c2cc802b0d62293c4dc89d50e221dd434187a110120afc3a288db089210ec18a894714a708fc42849b985aa26e43a24a4f8d620aa43e749eb82d217724eac2c9101126e615f880881c30a9415386b6806f00dc07049b781da10224cec69b057a1a7a4aec5130b1d24fe28f858e925328c439281e69237089425c485193b2295a3f4c3e107c604723e8c7e904a511fe1ef857c805711fc01587dc8ebb254c52989b881f70a744a989d914ae26e2015c47f0eca00ac39987d10f7e0a740ce874d08821ec43c18693057e0af407d88df0b2e1b6c38c85810b060e6c3fb875d14b226e23aec29d0882246c07d88df12a6165c16b85830736214223fc47f0eba00ac39587cf0f6e0a742bf82db0d061e8407a823d0b3e21b418b8095043e25042fc49278a5e2672485c6d9053a0c5a23fc02b0c6e1c9c3ac87bd053a11fa472c8e513d60222473c23b062918ee2718519079221822d1c3b9076e168a23fc57f05b6236c23f863a912f0f7c1f180de81cf039c203479f837e21623c4c21b043e171e2e38282878b06bc1e2464f92ba0132323c0cb081118be1138282863709340b2831a8c5305743c445df806e00e414442998532293c38e429985320a9c39844db85921c321fdc33d11360e742584097812e17e21e2c33f095d0cb619c8706861b0b6c16a871a81bb0ce441740c7837e2992043c9d90b2627542ee402b810e1efc04387650fa21a54015832d018e1b6c0b38443061a015402d8061078a1e5c06e848508ae18a43e4834b0c8e)) (q (ReplayFast.packedGroup 6 0x1ae4b2885c802b01ec00a86f100d6017a232c3b506ff263c3ce437d87ba16cc11d856f122e022c1be81830d8a0fa21bec08b0a9602e43c287d10836294c27b86e4862301d413f807100461cf4188874502da0dfc10e837d0286274a1bfc16d11550df622080bb09b50c4603a82cd00e2008c1be83110452087447a837f0e9223a44e4437f855203d42d9820d109616b42d58a0100f60f743a184570a8214fc406898f0e8e1ce4489831d0d820d2c03581550e7602e402f86e086fb01d40388023059a04d409f814302b621743608743109611bc2d985b10e920aa43d986e1114a221c1488a2301da03bc2a4881f063a22b4285850d00ce08ec10a86fe8623008c39e866700ea0b3405d88f504fe01c443a808b041a1d2439b873d0cce046a106c5b30b5a16ac23987aa80eb01d410682cf033a1caa106c07500e2008c333873d0e6e1c6c3a282d705b205b422084890552258c48b859311be02642c089c280eb01c41068a6700ea161416882d3059e250c48b859312761c8c35f8449055a0b2437e42ad855227645298999103101d6038820d00460b3438d874300ea241c22b85b30b59083603882cd109616cc03a8585059e21cc397411b8552245c28880c3020b2a5440c40758046199c3a4873d0e6e1c6c16b82d90186245c2888911103205a44274071817601c43ee40738d22022407a80f310061b641dd845300d604b2038c023059a1d2c53f874b0b0a17bc3a582c90b0a02ec07a871700e214a423e8691148e1f642d685ab140215042a2853f08e61f541dd839101120f54229806b0932106c02f88b30df1017e392805e80e31c5c23e83f90a5215a2011c023059a01c43d0816d12a101c605d87b1076a0edc4c7879d07020dfc1be807500e601c41dc83b3109616cc3d48105057a25e2082c24b0a3a1562032c42f1039008e08d8161097e046c188816d02d205640b082ad017601941fc8a67122e27640a4859b10ea088c15f86c50045019608d831102da05a40ac8161055a0b3405d820d057e041436286570a3a21d4111891713b2052403240238c6617642908022841b046c0b4815902c20b5c48b89d908ca052622484ae80cb17042ea8023841e083401180648237046c1548a93018220cc05d850102360aa414d8a930896030445081488bd323642d541498896049410282cd0292173628e859682931f74422828f0b16168c15c8149016a04842178a470b59168e286891885370aa414d87308237056c08d459b81760b6448380d508d2237431e832b0bcd162e3e788fb0f8d15a6523855d90961f1a28dc46911ba18f431f832b0bce112416f44af8a46165a0f9ca470b55046e257831d0a0202ec125824903e60e5c4ec8917055a0b34224811b027e050c42e844102090bbe2d985aa820b0ab415f8a4f0db61b5c08286d282370bbc43a811b0c2d07ce16682d912b2245c4ec81f311be21ec2cb839b14a507ce12485cf0c86092c05d8441089207cc234899f14a6255448381050ee114060ad84be89b70bbc16f8618895f087418e43e9922e05cc1298818861b115c48342df922e164c2cb88df10f616041cd85c884a711240cac33d11bd04162d9884a8187112428d40bb8a060aa405d831702b2055418a80950b3610fc55380f50afe236c42f859f086610ec224821f0a0202e441c87d104a619bc30a40bb8b360b5446d844908761cdc33382dd05be10fc05d810502d205cc40c40bb8b360b54281830d11b6112421d857f0e6e199c16e82df059a10fc05d80c307da0fa40b9832f138a18cc2be86e10b9a0654452882f0e8d119615f86ca887f15fc49e41058a060aa446d8449063a041404882dd05be15fc2c5817312f5017e02f80aa86370b9c19784af139a12aa08dc66f0bcd01fe01d807f0d9e20e426d407f80761ab440486b1023620e4386831b15161eec37783330bd21c9c50b807e866713dc420407f8f6a2a2c3dd857f0eda1e642c888db0a1e147c289843f0c66234c232807e863715fc37785030eda1e6414e8727142e1ed44fd87bb04c6234c2cf885f02e626f4232852b0a1e147c319807f07ae13dc2b4407f8c12167c29587b50dde1c9c33d87990f160d5419987b9143228cc18d85cf036a1d04045807e866715743c0431b9432208c519827b0389046e01d876d0cf61e644048503054e0c6c2bf859102e60c5c40b89bd0a3e055c40c403b80762024358823d08fa046c2bf85df0b46234c2cf8333062917a62d185df062a0c5c0b281570f121f4201dc03b14f10b9e21d82e68b4313dc2b6403b847a1684354803a8667087c547403b918e09fc2f4803b066629c2354c23d0b4209fc358803b0bd21bac46345a1847a1aa4351865310121ac423e857f02362a9c2d087768d13003c00386888dd71bac53846b18b320c3c01586b10d592106030884090130b6c41c8809061a0af437e480990720b544048a518e820af4386480985b60b54166803b0bd220243a388a50dc1293e5288742916f0a0c14281c3038222da522c1c90cc112fe15f84be943709d4457480f881a203c218486b90be236c1ce842110d5273e29185150c6526763f58088920703544e788ae83fb07f40d148a9849a2a72411c2af1466286450d473f873a1412281ca630f790cce18785990d62010441184f30a06287439f8055148a202c0718332904715fc49e8aa70cb6) (q (ReplayFast.packedGroup 6 0xfa41218365042e0904397872d0dbe16cc2a089e109e62672067c00100460c5411d80cd0d021dc4121836507d21f143e18351042e16cc3ab878c80e70d3c46e405f860225f43a54023804603343e3804b87be200c36c87d912fa0afc3a5402381de16cc06680f50d220474398820d07ba01cc2a085a90b5611b4180874b0b0a03e406086d9019e133c278805f06aa1e5401184cd009622c207cc073019a1f1c06784f111221e52067c11d0e6216cc03985410b560c043a585850d2208341ee807b01161dfc3d6868f000215942b687eb0a1e029412b809d0df2165438b84330876112c22486d90a0204b40d5811903e101ce348811d0e62083403e85b3019e030436c80730c5609c2039c0cf01821b640668691023a1cc410683dd0f8e16cc00080f508ae11b403985a706021d2c2c2805f00460c4c07b885c80bf060c03e85b305921be438b805f0a4210cc2ca40738d22083403d807d0f8e0f7c23e854b017607cc29f8072819f0334348811d0e62083403e87c70b66033c3158271075e1b62067c0cd0d220474398820d00f601f43e383df08da033c29f85a700e70e440398290819f03343e387d508ae22443ca846d0d220474398820d07ba022c3bf87ad0b660e0437c802310ba000418980f909ae209419f897303be06f4067411d819a1f1c00083af14361b643a5830d0d2216cc31585a90b5a151413886aa8237022435589da819b033408d8553043d046e06683f908de0474160837d104e20b41dd88730a2e15c454484ab0672046a1ddc77d0f520d443c9437d8fa61e94343877904850b06000849b09a617540ac8039062a245c1608517018625fc54489108583134c24d80390efa1ea41b241a589c612ac2b88872823b0474066c3f90a96033416085530eea1e8434183650f960d443c781a50f5d0d462a980010672139c48b88df08920c5c0b981690c5a170430e863506a20f4c1b143658002126c26985d502b205a418a89e707d10b0606680ef80021fec3e740cd819a11bc41584090b66212c18089e30a8a11bc31580ef0bae17540aa87f9086620d439c42718d220eec00a8aad0ff103362a98271019a087e3ba87a10d06090c3e640cd88de09c41fc821f104e0d9441683bd00020c5c0b48159062a14a42eb86d70e5e1c5406682c108610d9634787ad0efe292c3ec8795122e030c548421f84e200041b287df06fa0f04397877d0f521f4c4ef887f14120c54482891d043e2a6a1bec7df06fa0ef643985170aea25fc544866304850df600083150efa1a2c3d487d3077a0df21b2c271023b000434787ad0efe04743ec42718aa600041b282710de61dd43d086830baa05640b483e904820c521b2c54b0aa60fe40ec8271081613cc2a085e5098a0d240d281b506c909c6000882b0bae09c21b2c0010f9e1cac27383390baa0a2407c83648817154c2ec80010f9e1dd43d086830936134c18a89e706f909c62d989e310961514138840f002e102c0aa83bb12161afa138c54508de16cc1fc81a1081a00fc0a78089001a0f7435f86c90672242c13888de8bb3154c3e540a38a8213cc39280a30ad90c4606083108813102420645d782c21752204caa9081117560008316875f0f7c401405f8d220884236847301121c941ee878508360e0427b805f0a7e1dec1d783908b3711d44074589828e0c2a121c0010239005e2d983d708de005a08dc001062e056418a87950f0e19cc3c9824302350836366820c8ad30504234455986020a3a1bec001062e0c540ac816906fa1f42280c24500020c4a0d5c1590a4209144f588190bae06aa011c23b004609142b583910a4a1c5a1c0c4f70fd508864b3841b0925065e1fc8a6701aa240c4838289076a11a410d8772823b0c5c18a81590a0103362c2800104ea24ec2ef828505061c2415882af023a0c5448b8591019a08840cb83810ab1047613a8001050a0a0c3848317062a033407b821b02d227ac2e785f30b120ac408e87e9084e0fc22acc2070c1910c6000830f0e861cdc333873d0aa61d1418b831502aa056428087490b66278c218884b0472052c3f88668886311bc2d486c10a7e142c39c84311225154e00087fa8aa3092c18a4529922e092c0a489d9047e2552285c45312d500361dd87f908a2005429f800c8a03030c48b891089b70c541bec149122e294a188c8330f9d0246048824510010b461e68488855b14ac48042338a1a08cc2a4425182d2094418e410587c20fc203ac4e5035a076a038c3b708c901ae09a895e809f160c2c08104806f20dc36e4023847609142b585270e2d00561dd84530ff1000601180bb00e200043a682d105a602ec3a685850f061ec43498943122e164c36d8449055a000e1648718800301c401182cd00ea0c4416882d3000216144a189170b26110422487a10eea1a0c1568990800300040b48161002a161443987a90d161df42e789170b22273c4c9400185520c7400a85850002299c4a18593089221cc48b87a900d5000600a85850552250c2c985910892256400088730f5100061fc827f05520df4128811b0f6615442a985db0656000400183290ba200dc1b1804e86fb245c035c77d14a6264a00ac58511ea0aa407a85b3041a212c2d685ab1402115c29f8a671286164c2c884330892143c232837d063a055405c87850836005403586d0802b05541ee88f5002a) (ReplayFast.packedGroup 6 0x1f54110875f00461cb409387468513160c21b858e84e30bac29942678b0e206a128c4e901a314840d6888480d7034407f806b026e1f82117c44b0bc1088616187130a420aec3a38585058a1b5451487b8841b0cfc2e24023804608342c280230586164410fc5210e25083615d874680471d7c10f87cb04421ee400086b3041a03a4011420d8ebe1f543dc80010d66087c3e587c307be083411784150f22139c19c83ef08961b54164871304871484382422f8f721d7c00086b30442087c3e5893500b608bc376879113e21b52117c0010d66016c1ab885107b21b541b9844b14e908863eb875f0f7200ee000803a841b1bd410687d4819b033403285ac843f1ee4220821f072e1c4a10fc441057a20d43a3420d841a0e9410ec4e90421004e00980e3045d086e2238a6a843307245508934842f038c5168934824f1e943bc80b18b0a0b3c13a829d050a0ac405f83170b22164c0588427024e1cfa02fc51d0a2216442cb855b0b06120402f4213862a076c0f08135044a223a106c4e9041a1c4c108c521035a21e2106c7b912860af43a342078eb211042cb82c90a421c02100c06109ea07aa0ffc9d90292245c31641f3805e0ea41a3413f888e173206fc287050604fc06f411d93e60e2c0f882d9023907c628889bd071620644888a9c83db16142be41ab8a8228aa0cbc2130571011e0df8a090f3e0a1c114804683270afc36141618b02257209dc61f0c7104be16a812a825b08040d1412b8afe234c2cf831510be153c43541218b2e1114316411d937a0c5418b8157122101d61238074823307244ad410389e621a207ec52110f103e60d686e281ef1324266854109fd00de3708585006d03ce2c985970b0a04aa05dc37b06e613c41ab4087810e1b8c15586a0810f0aa4153869880ef16142c882af017e0c5410c82070fa100ae0c481790055013e1a584dd0975005e1dc80770a75005616b823f062900362cc8001061e03d43cc867b0eda1c3400680150e4e005c3db85bf02da013c51189d90f6a106418e8249047e1fec16688a505221ee41ab80cb010e16144a385910b26177429181ec810f0b3443a89a1025e10041ed84ac809f014c0b6800100820244511898500f60c0442288a5051e032c3dc81b5023e1e2c26e85210206126c48f835f0955005e000801500a61c343b6867b0f321664187847d0b661eec508851d101a1174128855102b227642c885970b0616142278875073e04ea00ac05300021c343b6867b0f320c3c07c87b70b661eec508887d0aa2213c16b82d9002d0036000804f001a1c3407a8041102a021c3db80150f7614742a88591059a161414885ab01761d02043c0010e1a1db433d879901ea1fec4b182cd043a092414880f3019a1d042c28947010d03362f4876e809f0034000870d0082288c4c2807b01220c042d685ab04ce0a3c23a85a30199005651180010e1a0c3c07a8015102a013c048c8c30e81013e42280f3075607fc3b74015944611bc4c2862b10860b2c0c1801501ee1fe2006c05300021c343b6867b0f320c3c39380f9001a284443e845d02b2154416b801793d6182c027400d80021edc39380f50f7600343a08275059e22bc3da846f105618ac44e83170d9e055428580170dce0684228859a801b00043dd87b70e4e1c3407a800d0f6a03544ec809102aa14842cb8591086615cc1fe8220812300043da80d50f761db433d87990b32213c18b80ff0206092411f82d9003a17742e780910b86192c1ad82870a760d540da89a30f720d2c26e898a81f305b442782490c261fea006c3f9000211bc42589e3059a0c0c182882100f2003444e86ce81ef114437340ef839a213205dc0f3142901c631685831375017e1ca844e809f276428e85970b22013c1cf820f0422064c0fd405380021ef2025c1cb060e0a5a011c46f0811000e0298030800302ec011800105521f72000c0bb0046175c36d80030176008c3c187b10d2600042ea815909b5008e01182a900e2292c02588050f9d012e01182a900e2012c02f40ed9526033a02fc47d00460aa403887d914960a6c15286f9144601043e3898500be01ec3e38a230522162c45280ed0a920e3c28680cd019f1fb43a540cd8ede0afc090407180460aa403887cf08820c4436c82c9072e1c5a051c52109a901c614d82a505521be451180410b66083403d8071019a1f540e680a2819b0f7c06684710f29033603d8a0280e31be4020820d04da16cc51180710f8e11bc41584090c5609c4065828b0db2058406081e7008a03f2038c5b30ab9008e01180cd01de033c2a980bb058217540ac8071122e05cc07c80f70a36217207cc3df129622444a4862d0bce187431e834f08d2263a067c0230aa6033c066800101f21dd43d086830baa0d940ac81690f960fa42a08315048222d437940f9804603bc06685b30aa60f7c05d80f50baa05540ac807114ce245c0b980f910ba263c07b832b129622441b289230c5903e648b845708d2088431f843305bd03be066867f0f3a1dc407782430f8903be066877100461e7433f83650f86154c3e08681019e152c2d9820d0a820d441ee82ef0f1a1f9c180850f0fda1d0a067c0cd019e154c00087c10eea1e84341872b01aa17540ac816907d20a2410d8314819f008c0668553000202ec2ea815902d201c45338315122e033c0cb86650e3e))))) (q (q (q (ReplayFast.packedGroup 6 0xdfc10941ff86fe07fa2eec37f125901de1bf807683e30dfc0f8431b86fe0c6a2edc37f139d17661bf87ee87d30dfc1f445d786fe22da2eac37f151d173e1bf8a528b970dfc3e845c986fe1d7207dc37f01f5171e1bf8a2e865f0dfc19745c186fe18a22dfc37f0bf116f61bf89a88b730dfc50745b786fe244209cc37f027114161bf8504853f0dfc14f42ed86fe0bb22d9c37f10310e0e1bf83828b470dfc2e0459d86fe17222cdc37f0bcd162e1bf86328abb0dfc2e7455586fe17722a4c37f0bb514361bf862c8a170dfc2e544ff86fe1a9215ac98110ae0ad40db886282030f641b9406b86fe13a4381865f07e627d41f1839d0635011e1bf80d500d6011c08042b386fe13a422088b902c224fc15941ed84ea0f7c1f984a303d9119634d80010e0110fe237841108090ee615d82c3076f110407943b582fa02221d9c3d9031a10e21bfc37f09fe1eb21bfc7ad07721eb43cc83b507660dfc285878686ff0dfc286879886ff11942ae837f021e15243c3437f8f320edc1da843f068600b42aa840f06fd15563cc83b7076a0de40eb837e887f15541d38565008610fa286c50d07ad11962a487870aba0f5c0878799076e11941b8c1d7081e0dc22a4c7ad0a921e622aac7ad0aba15541dc455d8a1a1e621dcc3b90f511556299843f887e1ec227fc4d309fd0ee61dc83b30a2e13842aa44ff893613fa2a9c493014e12422a7c3d70add15261da83b30a17139c2854547811209740ea856c8a8710540c584988a8307640064501826a171a119c4f70a0101f62da8232805701f4015447d88fa16f220bc47d082d107623e841c892f11f42df447988fa11e223bc47d08ed10e624b8438892b125421c4493892610e2248c4910871126624c84388313062421c418d831a10e20bbc177087105ee0bd843882fb05f421c445188a210e20c5c18b087110462088438881f103c21c4415882a10e21eec3dd08710f661ec843887af0f5c21c448f891e10e2246c48d087111ce239843888db11b421c446f88de10e21eac3d50871114e22984388a6716cc21c4181830210e20c1c1830871122e24584388a5316e421c451b8b6e10e20c2c1850871143622089828a170ce41b1450184d6234227fc3b5077212da27ec489090a026422c412182e6048227dc315062e090454644f587e215dc00783f702c20ce415985e70372188c4bb4439887213d436944f984c20954044410782f2072c0838828887310e43db844b0b26161415e874489eb0b2421c44f3889629aa278c0e31089138e02d893489b713dc5024203840608521e7c1b513c904ee1c9834102760f3a26bc4e1042110e63888521087113360c389b68873165c2c885850e8a0afc21c86d28997113425744c980b607ba1c5c44b0b2d03be077838b00c20d52263c2290a75131602185aa8983076c0da88ef052512ce02185a880f3068403c44ad85a6055c18b422d8b5616a42b3898902a60ff411684070615120626784d3062111d61dd805b05e511c6179832688330c8c14a841888c30734100444f82ea04260728088800f001c084402b800e00aa078c00701e1046e003811a886f001c501411f800e047a218c00711c90e9600383a4884f001c4c24179800e05e21c5c00707151066003879a81a7001c069440b800e1c92198c00706610e36003838c85e7001c1794409800e1c2a203c0070d990ff600386aa85f7001c17d4257800e095a12ec00704b90226003808887b706b453d42b3923a003c15987ee87a7145c3dd42f988c2250424240c789be031a119c54505f216ba003c0070d21004e2598012835712cc11940238356008a07bc0f70045080610080228207040c01142fd85fa008a077c0ef00450ef650e80228777229401143ab8b3a008a1d4c9ff00450e963b58022873f23dc01143958f02008a1c5c9c100450e06475802286fb1f9c01143658a8e008a1abc8bf00450d4e4338022809312cc02443518996008a195c5e500450c4e4f0802281a7034c011431191da008a177c75500450bae405802285bf235401141d383a6008a160c4c1004507460e8802283af0d4c01141d58a86008a0e6c1cd004506862798022831f12cc27e410f89e2008a082c4b303a9020e25981d6810313340114079898e008a021c541004501062598356807f12cc27d403d896613e2019c4b3034100663f2802280230bc42d5400f88760412003c083010201e441080190082010c01f80330d02001c00086550822101c22b846f0cfa1a52003c011000e003c01e40338022001c0078033007b19b415d82c5103e250c3264033803200f40088007007e003c00086550066043c32640338032010414e80330cea04962258676821f06040864033800219540208043007a19c433c80330022001c0078415021e193408e844b0d1a237c1eb8870821f195401e803f021d00660088007001e006416082df05de02040928079031e0baa186c44111bd0bbe003800f0022193404080790106196400c819d057e19a2175c03d007e043216fc011000e003c34480190cb2000433682c18022001c00782bb058a207c467864c8573241c06a88948083010433242a5955e14f2109c2130639025e16c8096843f22ec146410982f2042441441278826238a011c023024e1ee4225859700460af410f42978a4229ea110c51713ed049e15f86d48047) (ReplayFast.packedGroup 6 0x9dc0db819e830705844b0858f0ae212ac1e2833d0bb1049e3df81270d7200043b288cb024e056c35c40178696126c19c812911ba28cc25b84d510b60d8c0a082270a0e153400b413d878615344d34127827a1e5c03087bf048e049c03286db089604f40c18796845b13dc1eb837a824f04f411687968057049c074802a848f04f43cb822d082900ae01583be845b1efc53786db0886060e2cb85210a2e1c6419987da827b1f743df84e70672237c22586db0592090c38c413b8b3629a2075c0e3145a03ac044412f8a5e262c49387a30979017e02f831481b30bec2d740b583060222041c40f010501960c08116801b04bc38680650f7a003406c8759016a20e43df813b0d5a1504079413b801a1ef4097870d00ca20e43df8521043a1bbc0d085910b0a131418987410606102c264808881e7087437740d9825e1c3429082bb06f102d615382a9053a1bbc356807f0e4e1efc059c9dd077a03a4077400d8f7a091c006408387ae11bc1d9807d076a10e2006c0b50eb2003403280b30f161bbc27b87bd09a6126c041856d0a560f3c25c4083816a1d6404186ad01661e2c03283c307ae0b1451286ce816b04f437780830d5a04ec3de400d827a1bbc04186ad0f7a0194097826b001a1d62041c0f300ca02cc3c5808309ee03643df80b509b615842af822c816b02cc3c5806100ca13dc13581ee810703d4059878b00ca020c3df807f0eb202d437784f704d62812123c12f0e1a06b41324083810603ce05a86ee810703cc04280b30f161ef4269849b00ca13dc03081eb036a2774041800b097212ec295834914261592079c0b30f16019405a86ef09ee0184063c40b03dd02d609788b30e1902ce032812f06b602d43da82470e4e031c3ac80b30dde09ac13882bb055e10440c58327059a0ac4249843301e50ac622b846f083d0abe06387590576119c3a04271818e1d641ad80b50f6a00cc3568271083a101422b82c513561b3a138c12f0e1a091c39387bd0d5a0a8c2908a390362031c3ac80b50f6a1db415d88390e821efc13a854705f60b3404585d6818f091c39387bd025e1c3414e80c70dde0abc13886ac855f1ef426982470e4e0a741ad8033016a1ed4097870d093619ec3b680f500fe1efc29080150b2212ac2c1833701f610fa063c29d035a031a138c70d107215043df4247816a1ed4097870d0a4220e42c885970f7e16143a083010a8e111c15f86ce83eb115c408846e827b03643df40b5816a03643de80650a9604bc09e870c82a306d4027413d8f7e0d2c1ad84d3093619ec51981b50ab20a4c147874101960b3420384b708020ffc04582270af615cc15882af027a07d400b40d9825e20e438640b58f7a1c9c097870d0cf628cc0e0834b09a6126c29084ab0b2205cc2b985830b7a03641ff40658f7a05443a080650f761c9c33d876d057e0aec367875901270a7408e4021816a0a8443b8247035a138428c80930ab6155c0f0894d019212c41e483c7004214f41a086210c9102d61508247035a138428c809304e2156c0f087f309620f241e383cd004215c41a085e30b7101960a887410f7604bc38682bf05761d6426b86ef00ca0b3418083c10f7d01963dd83bb13f61efc51588450b5a06ac3b780b500c904ee097800d85520032049c4e10a3206b412381e10962156c049802106c204ea0a8c97d0f7504be161875905921b3c29a83d302a2137c15e87410b0a1ef429a850f03ca04bc02185a9119a11b4239818d07ba0f543738407070104be37782a70eda04bc3df41e5839a068413181e882a30af43a082c90d9e17a43dd815103ca233c1eb41e582a217e42f487bb05921b3c15e87410b0a14d4287867b0eda079437784ad128a22a44de85930aba0e740b9858a83cb098c44441518bf217a43dd82c90d9e1ef426f85350a1e0af43a0878b09ba054421386ef04c617cc2b7856b113a14ac24d82cd097207940da8928884f16142c9839d137a12b433d876d084d054629a82bd0e8216142fc8593073a10cc16486cf137a12b446785e90f76137c33d876d02a21bbc213c945115205cc2d9415187ba0af43a085ef01ea24cc44e87bf059a288c21382910112106c4cd8151092517e62f487bb05921b3c3de82bd0e82137c2c285350a1e0a9c15486ef0d5a0ccc3c585f3119a17be35683dd126a17ba2f9c4dd04c61ab42b5807f0a56126c3df893500b625a40f344df8f7a0af43a084df0e4d17be03f87be8bd30af42f3c97d0e8117860e688808a6b0af41bc44df8eda02c41618758831b095c2b5417d82fa0634044441f91a61efa1d8c5170b1e15c41d843798fda1d02132c52110c9063e1eb83788167126c3de81d9031e1e2c15081bf09be19ec3cf86110a561c3413285670a1e17844b084ab083e290c3df857f0a6a16f413c857d01660a1a2f2c3dd0871178629385250dcd177e1c28317012a01da2a7c4f70a9d151e23785ac832f11cc2d3840b0ad9053627c83050b6205340cb43c18f762a2c2818371855201fa17ac2a70781075e2178478805b0f5c087840f03ae0dfc1b8849906f20bd4016437f8a5206340be854684770d0430f850c841714cc11d8257062a11cc10541f188de14cc315405f863a04d428e855700be08a40f8412186fe0482038c37f00e113ee1bf84fa89eb0dfc27a411d86fe0472058c37f0161017e1bf805e8427)) (q (ReplayFast.packedGroup 6 0x117c22c8549093a17441e2804c81cb0a9c34982450482093438c82c90db6233c3fb89a11025018e3ee84e90f4d006e4ee801b0a061f7200dc0f500fe27743df80e50522277417f874d033a039414989dd05fe1d340a386fb054e1e0c34980eb01ca06d403183a90c82006c088810d082a01143cb84ef067216142c8893f06360774252897080c7051c072807b010a0414005811900c6043208cc415022103ae0728a84818f06244db40a98392068c49481aa8147166c4eb402f80c210540c74019803203ac209802f00661782017c0190152028c44f81cb005d028e054801901d210340a980c71062028c32c838d023211e43268a2d080d028e00c80e9024605d405141238032072c44040a3803203a420680c70152001c051800d0b4a11f2051c119003203a4051803b0db62114360819d018d046606384430146006401d80e9081a07d409340eb84fa0062063c0a9003203a420888810396073406383bf0112041c0a9803311f1031e02d80b783120452054c88b0031028e051801880db01b41a140a3800e09f43ac841108260da2017c27d082203a407580b7146e052c21781d7108a048a00cc12f003207242718929005e028c19a80a8805f00640e481190e1e04bc51880070eb603bc3e287c709c2067a00cc12f000e1d6c00c802f09c607ac26789290f8a067c097802f09c624a40f5803d014604bc01784e303d6079c1b7811708120a3a017c0a302720cc4017812f003208140038935027a031c0f187b506860e8409f875102fe0b2a09fc0a3066a0afc4f786d0827b04bc49a807b0146073424d8019066a047c3e284d10a3212aa09cc1cd01460cd4097800901c620fc1a2811f015302a43e24019814604bc387801909e228d449a826100da00241a3406d870e0e9c036820280331c3c051812f09c60cc400c81e7113213e4203829480331c3c09784e300321f140e680a301570cd4054c4d10936271a00cc0a3005e04bc13187c70032079c269849b036a12e429580a90da20af43da89430e8502a613181e703de07e4078844f02ea02ac14585630b55028e05487c501461c3c097813f059224d4368805b0006194407184f1021a1d0c4678188814704e405487c509ee1e340d080a30f6902a609c8359099e04bc003875b0a9605e438789970a32086c01e8061126a02a404581b506b6126c3b8867f140e12ec255855b0a5a14c41a6813d0726188c31384150b3615742e087b5086a116a054c12f0a9604e410d803d00c205e41ac89350ab2079c0548373082a0edc3da421b800e05e4387875b0272133c0e6819f94da0d4a0bcc179039a04660978a3509c624d45188899023219420bcc54b027200f428b812f126a0af43da87430b0a23fc0c48266800701a40014139825e04e449a805b018e09840f740c782f204bc49a870f00b601ec3c6819f018e1f120cfc51909aa1ed20bcc35505d504e6097893508c201840208375015207ba097c0070eb604e43e4410b800e1d4c07a810b025e001c3a980f500fe1e5c49a878b01c600cc423810d042e05540c486c9082e110c4298a36825f04bc0bc879709c6067c30d81c9007a07aa0fcc2550d09067e003812f02f21e5c27184d3007a07ac0f781cb033e277427c419f89361e4c38382730a32027449b84aa82f304bc3c98aa70f1504fe10c826d126904be097849b000e1d4c26980f512521e2c03f81b5024e24d409f80cb01d20a2c3c6885d055a12e209fca2d021a21143648189119e1cea097c0070ea603d4085c05b126a01fc3cb41098ae212e2083c061082a0452003c107000e04241728327033e0bca084c269063e180a083c1f9020d001e003810b039605e426681090221042e20c81e700b60bcc3014007825e0184003841903cd001e085812f082a018400381cb0392043407180e50cc210dc04489f90fb20dbc018806700d21b6409f8716825f04bc179832300b6079c0cfc28b154504be097888b082d04be08583030822146c29487950f8e1f743ec87bd0afe0d04453830282170c94085841509b60b141dc87bb04361b3a085c32111160c94181810b082e146c0cf828d0f261e5c3c684d90afe164c097844b107a217c1638a86851b222c181828d10be236c22583630f8a1474513436386060d061a5896511b90a3648b87c90fb61e0c094834b018614442cd88dd0c7a15a2085c32111160c941818007051a038c072810b03ce07bc0da81cb03920d0401e8089121a158c470836300ce01a41bc8a330f2e20e4383437994821f22146c32111160c941818417033e0a321b1c6510c3624ac32043618696013c2bb83fe851b222c4b7828d036a1efc3c587bb0f6a15fc52c89248683067c20a803c865f1ef44d687c6860707341d2847503cd0b960f3810700b611c20bdc18902f60222158c18907b210e2157c49509260f5c20d427187ae126212cc0010325025604a829d04b21b0a133c41511e5096616188390d7904e607a807e812b15fc07a86c50446236c42f839d012a064c172827510ae099c2318138812b15fc32b86c505b604ac436890b0b3e14dc28080950b7d091e1eb8564840f081c361422393fa1b1c17282db0327088c15d81928447242439a41f984b205e20cfc52903160c9a0cdc1610306147c1c1850d0bb2183c0cf819b036e07e41118282834f031419f83f50789067e2e2832f034e) (q (ReplayFast.packedGroup 6 0x1c1c2e2834d008e037c25d82a106ae1b72023c00b0dfa06d40db81c10dba010c1a8402d805a163445c402d8cbe1c0c00586fd0e2e1c64016800f01361434035859d0c7e0e0c324858b0e2a14cc00f869b008e1bfc15d8701100e1af403980cb01060a0c05283fd011628b436e84e90bfa06ec0db85d901ae1572052c5330a8e1314387849b08fd020e16682d70502131429d84d310b101ce38c800b0dfa0a1416682d90a8e11a442e870e80d715ec13b8279041a0fca023c50f008e002c37e82750e2a14cc38b870307ae0df424d80b10e02020c2be83df0e1d011e00586fd0e2e1c0c19683f70162112c38082c50d7900b638a8533003e1a6c287800b0dfa1c5c150829d0dba1c0412f818b00c60c9c17d80c7065a1044412870e803f144c00780f508ca0004287802d0dba145c38a825f003e018c04e401f8c6e007a016c5170cbe1c0c38b800b0dfa0a8c00f851f0a1a18742cd871500d600b444880d5008e01ca035c4e9054617f4159816b04ee0bb414f402d8e1e1c5c27485fd01ea1194294802d0866112c35e818500d60cb41eb840f093100b607a84650a521c3c38b84e90e06197c1fb84f5005a0cb200fc71700161bf4151801f0a3e1c0c28b80f508ca1c6438a85b50706192432f80a50dfe1c2417081ed0a7616cc387879f011605ac237804301b1029607a82bb08c9007e38c801f0a2e1c5200fc6dd0a3e1c0c28680f508ca143c135801f03420c4200fc71701ea119436e826b090216d400f84f7013b0cb41fb844b1319007e24d871700161bf407a84650dba09ac300861d0ace15bc29583c3097212dc0e0809d067203741b3801f0365027600586fd0e2e0a8c383834d07ae0ae4450409b8892253a036c41500ba045a034c1450111002e005870d00cf0aec37f8585100e2632032c3b914460022031c5290a9d01560da88590399012e25b84bb044e0712005c70d0096002a029c415016d012e232870100761c644ee804b060e130c18086ff059610c40ce841480971c0401d871908ca2774147829101c6012c02b84c3039e1892025c46511161c3c1ef870100761c6414880cb051e06d41ad87030096110446f833d10ba0ffc48b81730b2e115c28684a7094616c430e852b09720d3a025c70108ca222c387803b0e320a44065828f13ba105403286bd0896105446f833510ba040422b82370b6100c629984c48017002c36e84650e0200ec38c87170e0e13bc15387030cbe0cb448b88df14c2112c224803f097e05cc38786ff0b36005c2c28945073e21cc2c8808b0e2a143c2aa853307ba010c16988e70ad5002e38387010076119438c89dd0e2e006432f8339001600be2738016801700641fc80ef0e2a145c0d240038006002c3a587bd058a29fa005c2bb00050026294817d064d000e00180078d6e014c3b140038df2000c3ec8009039a068400340098df2000c3ec80090f2a140c3ee89dd023d002637c801914ba1be428187dd00061f6449a805b1251001e28187dd0ffa24d2002c4f7005d000e00186f90a061f7400c83f9000a288c0188007039a080451a835500161982003c717000e00c43de85030fba152c004804b126a086405281c900b601ec00c83f904ce068c0548497045616a41c78476809700c400385030fba198410b82ca8063140c3ee84f1148a1562005c3650259001637c85030fba001449a40098f2a146426a40058df2001400187170a32073428187dd0ab2033a002c6f900320fe400180090016105c0028055022d002e0c486f9000600243ca8055021a032c3de89cb0031002602a85030fba002420a89350312045a004c5030fba24d423087170a32126c26889a5000a015400580090a96001c28187dd021a00c4033809d03ce0a2c165849701990016268849b00aa026c0188335138d000e37c8063000a198403683330fb2018c330806d08c2140c3ee89350156000a002c6f9000a00641fc85030fba01a449a818900b6105c42340058df2140c3ee84f1126a01a4071804b01e21b640c487bd00320f7c3a583f9146a073441f80ad040a1a3c3bf84370fb2126c1978585018a28342be827b000901a603185030fba01a407189b11269018e28187dd09c6018a034c66100d21984036c0550a061f7449a89af04c2000c15e806c80d3140c3ee893504c201a451088e106da000a031c1c9135e24d2022c2fd0086043c1aa8080805700ac3df403f882209f2015c6fb0fba09fc031802b007e0b3408282a701ca0c5201fc2a709d209fc44587c901d603940888797007e032c46e83490bea0cd415384e903b6077c0d680450e320dcc16483c312da1b6a01fc21f022500ae00d86fb00c61f74088879700561f240758335020202ec14880cb01c623741a4828f03a6073c320805706ee0dcc1eb803e817700ac16680b7046202ec02b8a350346190205dc2f50fb60f5c05d41018112130c0c4810114fa045205bc28b046a022426180b68057222c440802b046a130a088c33901d6041613e87c881d713a408240638fba13a4075833900c610443e4810587be0fbc22582111329018e3ee80eb06b60a9c20b8063111606b4166871905921fdc36d40eb854e09fc3cb841508261f2407280eb035a1c6416488a30db503ae13f84e90f2e105420987c9054e03943c1869301ea0fec0ed81e1136a041407582250629041615384c081d7) (ReplayFast.packedGroup 6 0x20ba063c43b08921b1432b85130bb102fe03286c300021a5c36280bf0afa14141ef82cd059e1b4444586be80cb045442f86db00ca11041cb898c80fb0aec4be86c080cb019436b830f01ae14743f6819280cb1b6403282f105ee1b0435f858501ae09d40b6406581ae01f403286be80fb0c3c0c986d901aa1aec13580c700121a5c03e845708de241c368406580ca22cc35d406585ee09ac032416d89a6126c29084ab0afa0f9c2ca40db89d2034406b404781b6011a098c6a700021e2a024c049026101ee03d843682d7134c270814b020105761f180bd07e1053608680d70e69002e0a6800a82a70634005414b83ca002a0a3c20b001504fe27c800a827b0e540054037840a00da09dc1fd001504e6199800a826f095c0054131842a002a097c525001504b6293800a8257098c00541238592002a090c2090fda07ea08ec1a7026202f448b819a823320e406b41158a42035a038c44102c20654530859711be26d448b80710bba12a419f859b0ba61224055804d04820782089c52107b5041618083ba8203040436b810507161eea082c1050a42002a082c2bd020904462908883045d043615e800a820b1d2408086d712861eea080c2c900160afc29087ed0e9103ee2ea81430145029614e80a4807b079c0f48061007903be38e80190dc5035606a819d01de0f4407780d505420ba410340ef919e035615081bf05d2035407787590a360032077c9810f7d035613f8585127609d4150887f037e0a1c4c082e105d21e7c07d897d128616141668275020a002c06a80ef058e1b6a06ac52b01aa04043b040d58a3616bc23782c70d2e035436841058292276448b813a81f7250c13a82a110fe0b343cf852b01f6041428d82c50b5e031c239825d12fa1b5a082c2a10f3e09d4174827f10fe0b341718585127603ec07a81bf050e04043b0852d130e041424d857c820b0f8444b85f10b150406295853301be16bc3ad845707be263c25a857c81f7250c13a82a110fe06fc4c088cb01df0b3c42440eb87ae043c1bf40e584ea0b3c14e85de81bf14cc23785ae81bb15fc50c82dd025501de1248076815b0f5c05640d98076293206bc2c30015033e1eb8542819b1abc00087b4818f062c28d8326817704dc09987e0816f0c5412489d90b8e15744de85db0712162a05ac317063a0b642e740af87ae14cc24840ad82f610e2054c24b0a3a005418a831d13b2030c48b82cd05b216c42d9852b143d029640285230a2a26fc2e4409d937e005407d8445095d00762758339123a00741f7409b880e0a3a025c58f0b06060a01cc4e7007208fc02581ad054e06f40ed404b89ce029419c804b007208fc24d809b063205b418a809d053a1c9a01cc0a5066e0ca424d84e7007202a425b84b906ba0d7c05d80af0c0a02ac056852110f203ec0d481c4815f139c052849b015212dc1ae8337065200e405786070c1227642c580ad02ba05bc28540ad815a1222057c4e7093600e40528329066e02a425b835d015e0d7c05d84b9067602d42be80b713b2166a057c0af0b02166a05dc245054e232205bc4290846120a05ac1990b860712057c42b084a120a054c63b014a0ca419b80a8815b108424340ab82ba05bc2aa40a98a4220e414481730275012e05283370652126c2738039069628cc25b83e5044e22cc29080fb10ca04840d486070095029624d84e70a4212aa04ec6ad00321bba04dc229123502661f0843d07dd020e0bb80b480e717ac06f406b8a2e1384382406781321772031c2d70c5d011e16c8284805b05bc16840278c9e2a7a005c70d00ce002a00fc5810b06143200ec57707c62aac18d400b8e2e002c37e80470dba007c381865f0e02000401383ed089201fc274801d093612ac1e2858d005a0c6a00ec43b0882112400f83ed0cbe1c0c38b800b0dfa0a8438c84e900c6000400f81730706166c2c586490c7a01ac18d8a49078a00740d787150af215c40f08533014a093403982cd09f501ae32f871700161bf4150871909d2007c13c80af050a01cc16b82d90a66157429e8715049a2722013c0470dba1c04000807f0e321c5c00586fd05420584274801f0e06197c48b85970b26215446f85170736161401387150b16066c0578285050e0b3416b82d9037e13142ae89b50a65018e38b800b0dfa0a8400f87030cbe031405e844b128626f4274819a808f1c5c00586fd0e06197c033870108ca0a74023811d0896201c38a89bd0b2e237c2c0839b066a0cb40308063082a08b2031c59d0c7e00ec14e87f71026228c4a9816705ae13f423540478e021c5c00586fd0e0612fc05886fe803f007c4fb844b097e1fb437f401f8a2e144c00f402d84f2255a00fc715003e1a6c38b800b0dfa1c0c32f802d0afe011c007809b00fe1c0403186dd09d217f403585290316020c383832d11820f8c18d40838a1a18741ad83d7082a10e424c8457086614e4450834d124101ae38b800b0dfa13a42fe800f0afe1c0c32f8441117a0be41f182b50335018e016801f00161bf4023800f0e06026c03f87010cbe143403585ed0e2a1a6c287825f0106018c1198223117a06d41f180de810700b400f807f013a1c02023c71700161bf414e80670e0100b601684410e2e1c6438a801f0d36002c37e87030cbe003c04d8a3d117a2284286833506720cfc25384a30af60f8c387861d0bda)))) (q (q (ReplayFast.packedGroup 6 0x1db4269803b007214841218879072e26fc014800a80770084080807f005614cc006402180fe00ac04a80210dde138401d829d0e4e0aa4356805f001200643b688730ae216143a080570ab20544082405f857e024201dc24b0eda19ec02f4021812a1464270807f0cf60a9c0108975035a219401d4095812a01fc015800d024614cc00488cf14a1026e091809300110256080810d0bcd01fe41c8503021a1d0416a858706e2164c219807f01ea025443780b8812b01fc187800d0b3216ec2a5874105aa1db433d831701ba05a40ac85cb14a9023e299802a810311bc015407d8246002203bc9e90f7901d6287859680e31ef41c584a713dd01be275879480db0cac01540698e4e1ca41d7869c80cb152c2818a4680c70a3c14881d300d101863de87270cf61db404e405d80ca1b8a018c0310ddd015e4de89d90a420e5c07e8591089a06c42b8823b0955014603082d9063a26f426585ce806f09d4167887d00ee0e12018c03711e204340184037808a002415f8036808b112c1cb40138026295c00980091186048a009c01314760c3c043804500a210443778a810056110c07481f50819014637786f100260c3c0438051082a049437440518886250c02840459476011437886ef150200ac0188349152e2112022c01314760c3c04388810826100c377803315020b04015890f0063250c37040138dde0c3c0438a3b04fa1bc400986e906e20114269865b002d004e51d8371005601141878087002609f40208031022e015c0c080f102fe1bbc183809b061a08dc19a85ab06e60ddc2b1849680af0024377844b0b261614028c6e1072e0432018ca3b061e021c13e86f1008a0c3c0438a3b003600c40288a5d0dd1014602b84c3039e18c2018ca3b051e00c402284d3061e021c51d88810de20aa403f86e90cb6005c377403194760c3c04382a900ba101c018404594760c3c043801b00a2018c02284c303a628d4147863104720bbc1b58080808b28ec187808700c6211c31881d1051e014402281a302760b7c15b810112fa1b82022ca3b061e021c423811702aa018c31883a901d2074414782cd055200c402289390201018e1548031061e021c0288057022e28ec1cf817f0012062405386ef08960c3419a859706f6043c37b405194760c3c04382a90dd2014408b8031073e05fc00489f10ddd014651d830f010e0aa4028839f0061014651d830f010e0aa4028809f04fa038c1aa863103a203dc018c07f0055008e27084d3020200c406c802b0a66008c01b403189c2040426986df00c60b3416d80310055018e51d86df00c6019600086ee80c70c5c00a85210cb61b942c880b70aea04cc1424061802a0c5c44e8157016d016e24d83aa80a70604004403d882a01844f6803c80970b14004402b8f7e2314004802b0096049c37d81ad0fba13a4088404b81ae1d92015c04b0f06049c3ee87bf00021ae40158733016204343a6404b824e1bec10e87dc807714640d68075129a03244b082a5038d004628b844b0095002600486ce80170e644ec823a80131b6400580090022014c360803b0d862a9c153829d0db61aec08286be8023004405f805392fa0022027c44114d50046004897d04b2002400586c50022013c01d86c2809f147412589170186144418a831d100a16741c181350bf619240b8806f0a7a287a01dc07d00110046284800980121b0c000869700161b5c02786bb03421b64362803b0db602cc00886bf0a6602c436084b30626131408d83dd032d004636c804f0d76002436180010d2e002c36b86c50cae02cc35f80b1014a02fa004c00b0dae013c35d81a104d6002436d80430b6a0c44008856d0a1e1b04262858505f623fc1ee40098c6e1b5c02786bb04d6002c0d080530afe14ac0ea859f059a0022029c5290ace143c42f404f8dae1b6402782a705560a8436186970d7e002c069826f030e243408c86da809f013c36b805300b610cc294800b0db2018c36480eb019e0aec05c40638db2044c06b405b809e036c36c40538db213a422080d101ae013e36186d90dae13a4108800b00761b6c02180010d2e1b1432b804f0a66051c01882cd062a090412685d509f621743688a4303e2014c1d1891480a714cc06f841108de0b344378492809f13a40008070808f04ac2a7403d80da0222005c04f100a013c36c80650d86000434b86c50cae002c368804100a61afc14e8095007a165c2c88917089215d42c080470b36028c42e80cb00b61aec00281070dae05542db831c80b7191414e879f037e21fc03184c70aaa093c3d9808f153d014e00586d10db2134c03286c300761b6c02787ed0b221b042ac8845036a032c084885d0a56274201ec0650d8600ec02786c50d9220f409488dd0b2e164448b814108921604051400b809e275436c80650d86013c000869707f2014c35f829d0fda1b041ad84110d8a195c01d85970b221b6c21984490ae2007c23780af0c3a1b5c1a684d9015212ec25b81b5037e14ac35d800b0079014e00c801b1116014c440404f809e148402d40bf897e1b0202dc4bf106a1b02027c5210876112422080650d8600ec36d86d900021a5c36280bf054e0a7435d86bf0032288c4ee817b011204fc02d81e7036a01b4364804f02520d842508141014502fe24d86d90b1a12fc360843b089225c405f857b04f6031c19f83f3004a) (ReplayFast.packedGroup 6 0x296c2cb81010262143c023401d8016008c00e403d82f600f2011c00300fa112c52d8a6b020201d4023810b0045000e0ec8002803b01dc0ec807d0896296c2798101027219cc39080e50039010605388fc8013002405982ae8037006c02086a1001614841e5801b0a421fb401087348083002c003801b00c6006c290800b000e010400c805b002213cc3b08065023d016e3b183f90ea60d54273806b06721d8402d84aa8083002c0038069002201842798761000b0f5c002804100ca034c064406181020184024c04900db020406e80ad017101a6005801b0ea601a4225822f0ae61f8a034c00b0ea601ac3b0801b0a42001c034835509aa0684036406980a6006c2908081082203542494063811e0404035875300bf0044026c44b0b99012604080dd017208e42c4830b029e041a01fc1cb0151006e003807d003600bc3b0808f007e015c024875307ae011c08f80d90166029c1488145092901264f8800a807f00bc3b0800704be002c03e844b09b600c652d87528057073403c401b8016006c014c08f0056040200dc00b00fa112c003802f0ec2006c3a983d7008e04e406c812f025a1a8432e80c100522284248840f0eb5006e22581d90672006c35080c107ed006e3b184e708960ce444d874f0cd603d4077801b07de0fdc04c815d0a26147c2bd80c507d613fc2cd819100e500be005802b89e601f2012c0c10441008e021813c80370ce427385f705ce1124012401180a6099a003c0310022001c0058001003613cc35a86b7011e004c011821d0055008e008800b0002006c00384f30d6a1adc2258a5b02620f5c0478081081e10e40aa8023010500ae274844b14b6000432986a3019a228444d85930b2e02f4062833d0952160c2c28581003e176434f85d3023a22a4026806903ba032c0dc80428037002c003801b011e13cc0804023859a02e200dc00b000e112c00d84e909e60404011841507ae0194015849b0b2e143c290813702a614ac051817b096e130c044834906e607cc3b4402b808601d406740238896296c10e85930b0a0076086873a8037112c03b807101a100460038011011e1d84279800a8023004414c8763010e00fc003800b08961d8c27480d10ec6001c008800b08961d6c53583df010e0a6400d801d082a1f8c3a9401d8ec2007424884930aa60f5c0bd802f00c500760598029003a1d4c1eb802b018e05ea00ec6770eb5006e3b184e90016112c3ad8a6b0ec20a64043866b01b2006c20a848b0ea6005c05d401b8ec613a4005844b0eb629ac3b0866b003602ec00e80170ea500761eb806500de028c0a9401b816600a4246848f026e11540a9809d075a010c024828e8023001c00886a10016112c06082210ec2023c450875b01021d3c335801d0ea6103c110876111421d6c3a7866b003a1d4c1eb843902aa191c07f4011800e002c2258011011e006a008c0070016112c3b184e90e9e19ac02f80230eb6228405e889b067203443a98011082a1d841eb802b00ca124407e817a80470204208849302f6008c05180dc80bf001c005844b0ec613a43a7866b00be1d6c45080bd11360cd419c80d10ea61054008876101b20f5c03281530146010c0208aa480cb021406d401189d2004202fc41100be09f438e405f8016008c05280dc8047001c225801b8ec20ec44a180f90299001e003801b0dc6004c37c401b8036087403e401b8ec6001c070807d0ec6001c02989b9003600fc0788065004600ac02f800a80571054138402380ca014c05f80c30722027c05b802b01be122c2468089022e028404e40078046001c02e8698800f01f410e80068207000400540fd8052031e05180c702a604b432e40078046001a07bc0010d6d03ce19c8242804703d407b80f300fa008c01881ad048a084a012c33909ce28fc25884ab125e009424f85a30bfe06ca07bc0f30dc601f407c800b0a42014c07b808f052e1d4c20a83d7093202fc06180d90cba027c3fa80ce81ef1d844be819281e701dc37c80f100ca03dc079800c81ef03c40328053082a0f5c24c80bf018603641c8809f1166033a079c0770df2017e0d685210f2a017c52f40f18fb203ae2728210815b08e4056808881d3036424840db816601ba04ec09d0931029629580da80a30a74052844b0b26014400a85830b0205940ab81490b65039e04a83ba815302a414740638152018a071c4110166039a05dc0430055027606c84390ad610b405d809c81bf02a405b40dd810200aa06dc79f0085015e02b8a730d41036628780d58866165a069c1d50582235c044406b867201ac3b14079808601e2067c10f048d032e04a80b68193102c2d040c7825e054a004c1770011030e2298008817f114400440bb8b3211ea015c5a9005502e62d6802a816f16ac01540b388e600aa057c51b005502b6182802a81530c1c01540a7861200aa051c5450055027e29f802a8087010c015409d8b4e00aa04ac3010055009e2768026812304840fb4083854e0c5a03fc1350175008e274802280df10540564061882a0ac201ac0130069015e14d805680bf13a40374013854e004a005c00b0eb1015e38e82a30ec500be3ad866b0ec600bc3a9403b853a154201cc083001100a6236802a80430afc004400b8f7a0254079800b0e4e0a740108101012a01fc015800d00c214ca005c021020201fc0158103012a)) (q (ReplayFast.packedGroup 5 0x1a840058441009e040409c80308007000c02e80030206000c07a80010e9e081c3b180870016111c0b1848902c20304446800704a6003c0af85dc800700140018013002100160058001000a0034086819d0dc10016001800b00020044002844100110046005800100ee003622083968007002c001800080130874129887b02c201f40b3848914b626fc3ff85dc800b093c272844101d620ec28b807704a600d443d816111fe0a240168557003e166c2e98027044e16cc05584850286224a001c2070ec61b8c225894304a20532000c001015e000c002852107160032003c44b0049001606b80008007012c000c01b0016001c001800501ee00e409880090102103c0088041023e040402680010042230c34f40118002148432986a30d3a015c0088101011e0f5c06a84908023148400084e10076024c017845c8013006c002800b0006000400380f7007204c429080cd002200fc00a8101011e165c03d843308960024044401590e613cc2c280210d3d004600080390a42194c351869d00ae0144129801503fe05cc48b80b50706187407d807f0c1e263c2e783e9069e0234132820f03520242002c0030016004400380050822020401c80170202023c011806d0032007412d806e8033230c39d4017803600e4003800507f2006402f87210ce61d9c0588093008900460058003000a1044040800707f2006400b8795002201340808a470046012200bc3f900321044040835b002e0404523802301ba02e403680a3008600cc1854017867214840d24005802e006c0038005007200fc0bd80290202099c1aa810b005500a601f8873007a161408580e70e7500160ec80290202023c00280390e4219cc3b38a7700a200dc022c0210e7500e627380f280531484000824b09c213cc029826700521c84339803b109e00be43082d7012d00a627080f2802f011429080ec8007006c0058007000602040148017005e04040478041007e10dc044813107ba296c219844b0072125200bc00b0002011c32986a30102076434e8057002e0404072808f0d3e01b406e80b9011614ac02182cd09a6126c25c81c300fa0c5c0ab83e8808f03dc0054029800e00a400d40338066038a014c00300ee002c01483f900321044040800b03b200bc080812b003a008c036807d0896296c390867301ca1cea011c1890bc900761eb80e90a9d000e00580290005005e00086530d46026c34e40038016000400e8653019a008c0018047020204ac0b5814b002e04c408f84f707ae28c42b6852b00a9011e00084e10a2e1fb434f8095019602e4295845700aa24c442e40238016000432986a30d3a03dc03e844b0126) (q (ReplayFast.packedGroup 2 0x429089b280070004001800d0015000e0028103000a000c000800900ee040400580070a26147c007812b14c2004402b86a7023e13dc0538a8303de0a4402c8a0a802304e453b810b0295003e530807d088221ec0b388a3091226fc03340098002145c003c805001500160018001000a002c0ad807c800b) (ReplayFast.packedGroup 1 0x2000c03e4001800a000411e800a800b035c001c8390003000406b80028003000402580028003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2251438 : (runProg 6 (evenMask 217) (s2251438,get4 s2251438 0) p2251438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h50 h59 h62 h64 h90 h92 h94 h122 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u82 := (R u122 (R u94 (R u90 Z1332 90) 94) 122)
  have u74 := (R u122 (R u94 (R u90 Z1333 90) 94) 122)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2251438 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z1073 u69 69),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3491⟩,⟨(R u71 Z327 71),Z1358,Z2450,Z3924⟩,⟨(R (R Z570 u44 44) u140 140),Z1592,(R u37 Z2703 37),Z4002⟩,⟨Z797,(R u37 Z1880 37),(R u62 (R u57 Z3110 57) 62),(R Z4098 u124 124)⟩⟩,⟨⟨(R u1 Z39 1),(R u7 Z1141 7),(R u37 Z2278 37),Z3639⟩,⟨(R u71 Z366 71),Z1403,(R u57 Z2499 57),Z3945⟩,⟨(R Z647 u69 69),(R u94 Z1636 94),(R u62 (R u50 Z2771 50) 62),Z4038⟩,⟨(R u65 Z849 65),(R u101 Z1932 101),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4118⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1187,(R u62 Z2341 62),Z3756⟩,⟨Z453,(R u94 Z1534 94),Z2639,Z3964⟩,⟨(R u7 Z723 7),Z1734,Z2837,(R Z4056 u106 106)⟩,⟨Z932,(R u101 (R u71 Z2000 71) 101),Z3318,Z4140⟩⟩,⟨⟨Z187,Z1220,Z2392,Z3902⟩,⟨Z519,Z1564,(R u50 Z2658 50),Z3983⟩,⟨Z770,Z1831,Z2901,Z4075⟩,⟨(R Z996 u148 148),(R u57 Z2070 57),Z3386,(R Z996 u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1083,(R (R Z2219 u105 105) u123 123),Z3506⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R Z1366 u59 59) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3930⟩,⟨Z579,Z1598,(R Z2722 u181 181),Z4006⟩,⟨Z802,(R u101 Z1895 101),(R u57 Z3123 57),Z4104⟩⟩,⟨⟨(R u1 Z45 1),(R u7 Z1149 7),(R u37 Z2287 37),Z3661⟩,⟨(R u71 Z370 71),Z1413,(R u50 Z2560 50),Z3949⟩,⟨Z659,(R u37 (R u1 Z1666 1) 37),(R (R Z2804 u114 114) u126 126),Z4042⟩,⟨(R u50 Z871 50),(R u101 Z1938 101),(R (R Z3258 u123 123) u125 125),Z4124⟩⟩,⟨⟨Z158,Z1196,(R u62 Z2346 62),Z3824⟩,⟨(R Z465 u26 26),(R u94 (R u90 Z1543 90) 94),(R (R Z2644 u113 113) u123 123),Z3968⟩,⟨(R u71 Z742 71),Z1765,Z2855,Z4061⟩,⟨Z945,Z2028,Z3324,Z4146⟩⟩,⟨⟨Z285,Z1225,Z2406,Z3908⟩,⟨Z529,Z1569,(R u50 Z2662 50),Z3987⟩,⟨Z775,Z1852,Z2908,Z4080⟩,⟨(R (R Z1018 u82 82) u92 92),Z2124,Z3415,(R (R Z1018 u82 82) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1102 u30 30) u150 150),Z2256,Z3525⟩,⟨(R u7 Z340 7),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2482,(R Z3934 u124 124)⟩,⟨(R (R Z595 u74 74) u92 92),Z1614,(R u62 Z2755 62),Z4010⟩,⟨(R u1 Z814 1),(R u101 (R Z1904 u69 69) 101),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),Z4109⟩⟩,⟨⟨(R (R Z87 u74 74) u82 82),(R u71 Z1169 71),(R (R Z2325 u105 105) u125 125),Z3668⟩,⟨(R u1 Z398 1),(R (R Z1470 u30 30) u157 157),(R (R (R u50 Z2567 50) u58 58) u178 178),Z3953⟩,⟨(R u7 Z707 7),(R u101 (R u65 Z1692 65) 101),Z2813,(R Z4047 u124 124)⟩,⟨(R u50 Z883 50),Z1958,(R (R Z3263 u123 123) u125 125),Z4130⟩⟩,⟨⟨Z178,Z1202,Z2359,Z3868⟩,⟨Z499,Z1555,(R u50 Z2648 50),Z3972⟩,⟨(R u71 Z749 71),Z1791,Z2872,Z4066⟩,⟨Z958,Z2034,Z3351,Z4152⟩⟩,⟨⟨(R u7 Z306 7),Z1229,Z2415,Z3913⟩,⟨Z540,Z1583,Z2679,Z3991⟩,⟨Z780,Z1865,(R u57 Z2923 57),Z4087⟩,⟨Z1025,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3430,Z1025⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u7 Z1132 7),(R (R Z2272 u106 106) u124 124),Z3610⟩,⟨(R u7 Z344 7),Z1399,Z2487,Z3940⟩,⟨Z599,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u50 Z2766 50),Z4016⟩,⟨(R u1 Z825 1),(R u37 Z1910 37),Z3211,(R Z4114 u106 106)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1175 71),Z2333,Z3691⟩,⟨Z441,(R (R Z1499 u89 89) u125 125),(R (R Z2616 u59 59) u179 179),Z3959⟩,⟨(R u7 Z716 7),(R u50 Z1726 50),Z2829,Z4052⟩,⟨Z921,(R u37 (R u7 Z1974 7) 37),Z3310,(R Z4135 u106 106)⟩⟩,⟨⟨Z183,Z1213,Z2383,Z3898⟩,⟨Z509,Z1559,Z2652,(R Z3977 u124 124)⟩,⟨Z764,Z1817,(R (R Z2883 u64 64) u184 184),(R Z4070 u106 106)⟩,⟨Z970,Z2055,Z3380,(R Z4162 u124 124)⟩⟩,⟨⟨(R u71 Z319 71),(R u57 Z1251 57),Z2432,Z3919⟩,⟨Z551,Z1588,(R (R Z2694 u114 114) u124 124),(R Z3996 u124 124)⟩,⟨Z790,Z1869,(R u57 Z2927 57),Z4093⟩,⟨(R Z1047 u5 5),Z2170,Z3469,(R Z1047 u5 5)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z1075 u69 69),Z2201,Z3495⟩,⟨(R u71 Z328 71),(R (R Z1363 u59 59) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3925⟩,⟨(R (R Z571 u44 44) u140 140),Z1594,(R u37 Z2706 37),Z4003⟩,⟨Z799,(R u37 (R Z1888 u5 5) 37),(R u62 (R u57 Z3111 57) 62),Z4101⟩⟩,⟨⟨(R u1 Z41 1),(R u7 Z1143 7),(R u37 Z2281 37),Z3644⟩,⟨(R u71 Z367 71),Z1404,(R u50 Z2547 50),Z3946⟩,⟨(R Z649 u69 69),Z1641,(R u62 Z2773 62),Z4039⟩,⟨(R (R (R Z859 u82 82) u89 89) u113 113),(R u101 Z1933 101),(R (R (R Z3236 u59 59) u64 64) u191 191),Z4119⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1191,Z2342,Z3757⟩,⟨Z455,(R u94 (R u90 Z1537 90) 94),(R (R Z2641 u113 113) u123 123),Z3965⟩,⟨(R u7 Z725 7),(R (R Z1759 u106 106) u114 114),Z2839,Z4057⟩,⟨Z935,Z2011,Z3319,Z4142⟩⟩,⟨⟨Z190,Z1221,Z2394,Z3905⟩,⟨Z522,Z1565,(R u50 Z2659 50),Z3984⟩,⟨Z771,(R (R Z1839 u44 44) u164 164),Z2902,(R Z4076 u124 124)⟩,⟨Z1003,(R u57 Z2074 57),Z3388,Z1003⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1097 u30 30) u150 150),(R (R Z2220 u105 105) u123 123),Z3519⟩,⟨Z334,Z1384,Z2462,Z3931⟩,⟨Z581,Z1600,(R u101 Z2729 101),Z4007⟩,⟨Z803,(R u101 Z1896 101),(R u57 Z3124 57),(R Z4105 u106 106)⟩⟩,⟨⟨(R u65 Z62 65),(R u71 Z1158 71),(R u37 Z2290 37),Z3663⟩,⟨Z386,Z1414,(R (R (R u50 Z2562 50) u58 58) u178 178),Z3950⟩,⟨Z661,(R u37 (R u1 Z1672 1) 37),Z2806,Z4043⟩,⟨Z876,(R u101 Z1939 101),(R (R Z3259 u123 123) u125 125),Z4125⟩⟩,⟨⟨Z161,Z1197,(R u62 Z2348 62),Z3825⟩,⟨Z493,(R (R u94 Z1550 94) u126 126),(R Z2645 u123 123),Z3969⟩,⟨(R u71 Z745 71),Z1773,Z2859,(R Z4062 u124 124)⟩,⟨Z948,Z2029,Z3325,Z4148⟩⟩,⟨⟨Z288,Z1226,Z2408,Z3909⟩,⟨Z531,Z1571,(R u50 Z2663 50),Z3988⟩,⟨Z776,Z1854,Z2909,Z4082⟩,⟨(R (R Z1020 u82 82) u92 92),Z2126,Z3424,(R (R Z1020 u82 82) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u94 Z1104 94),Z2258,Z3545⟩,⟨(R u7 Z341 7),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2484,Z3937⟩,⟨(R (R Z596 u74 74) u92 92),(R (R Z1627 u30 30) u160 160),(R u62 (R u50 Z2758 50) 62),Z4012⟩,⟨(R u1 Z817 1),(R u37 Z1906 37),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),Z4110⟩⟩,⟨⟨Z88,(R u71 Z1171 71),Z2329,Z3670⟩,⟨(R u1 Z402 1),(R (R Z1471 u30 30) u157 157),Z2594,Z3955⟩,⟨(R u7 Z710 7),(R u101 (R u65 Z1698 65) 101),Z2815,Z4049⟩,⟨(R Z885 u26 26),(R u37 (R u7 Z1962 7) 37),Z3298,Z4131⟩⟩,⟨⟨Z179,Z1205,Z2370,Z3895⟩,⟨Z500,Z1556,(R u50 Z2649 50),Z3973⟩,⟨(R u71 Z751 71),Z1799,Z2875,Z4067⟩,⟨Z961,Z2035,Z3353,Z4158⟩⟩,⟨⟨(R u7 Z315 7),Z1232,Z2418,Z3915⟩,⟨Z541,Z1584,Z2680,Z3992⟩,⟨Z782,Z1866,(R u57 Z2924 57),Z4088⟩,⟨Z1028,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3443,Z1028⟩⟩⟩,⟨⟨⟨Z35,(R u7 Z1135 7),(R (R Z2273 u106 106) u124 124),Z3613⟩,⟨(R u71 Z362 71),Z1400,(R u57 (R u50 Z2490 50) 57),Z3941⟩,⟨Z605,(R (R Z1631 u64 64) u160 160),(R u62 Z2767 62),Z4034⟩,⟨(R u1 Z828 1),(R u37 Z1911 37),Z3231,(R Z4115 u106 106)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1182,(R u62 Z2335 62),Z3746⟩,⟨Z444,(R u94 (R u90 Z1527 90) 94),(R (R Z2618 u59 59) u179 179),Z3960⟩,⟨(R u7 Z719 7),(R u50 Z1728 50),Z2830,Z4053⟩,⟨Z922,(R u101 (R u71 Z1988 71) 101),(R (R Z3312 u124 124) u126 126),(R Z4136 u106 106)⟩⟩,⟨⟨Z184,Z1215,Z2386,Z3899⟩,⟨Z512,Z1560,Z2653,Z3979⟩,⟨Z765,Z1818,(R (R Z2885 u64 64) u184 184),Z4071⟩,⟨(R Z992 u148 148),Z2056,Z3382,Z4164⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1253 57),Z2434,(R Z3921 u106 106)⟩,⟨Z557,Z1589,(R (R Z2695 u114 114) u124 124),Z3998⟩,⟨Z791,Z1870,(R u57 Z2928 57),Z4094⟩,⟨(R Z1049 u5 5),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3472,(R Z1049 u5 5)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1076,(R (R Z2217 u105 105) u123 123),Z3500⟩,⟨(R u71 Z330 71),(R (R Z1364 u59 59) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3926⟩,⟨(R (R Z572 u44 44) u140 140),Z1595,(R u37 Z2710 37),Z4004⟩,⟨Z800,(R u101 Z1889 101),(R u62 (R u57 Z3112 57) 62),Z4102⟩⟩,⟨⟨(R u1 Z43 1),(R u7 Z1146 7),(R u37 Z2284 37),Z3645⟩,⟨(R u71 Z368 71),Z1411,(R u50 Z2548 50),Z3947⟩,⟨Z652,(R u94 Z1647 94),Z2783,Z4040⟩,⟨Z865,(R u101 Z1936 101),Z3247,Z4122⟩⟩,⟨⟨Z141,Z1193,(R u62 Z2343 62),Z3820⟩,⟨Z458,(R u94 (R u90 Z1538 90) 94),(R (R Z2642 u113 113) u123 123),Z3966⟩,⟨(R u71 Z736 71),(R (R Z1762 u106 106) u114 114),Z2841,Z4058⟩,⟨Z938,Z2022,Z3321,Z4143⟩⟩,⟨⟨(R Z269 u5 5),Z1223,Z2401,Z3906⟩,⟨Z525,Z1566,(R u50 Z2660 50),Z3985⟩,⟨Z772,(R (R Z1842 u44 44) u164 164),Z2906,Z4078⟩,⟨Z1006,(R u57 Z2076 57),Z3390,Z1006⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1098 u30 30) u150 150),(R (R Z2222 u105 105) u123 123),Z3522⟩,⟨(R u7 Z336 7),(R (R Z1388 u89 89) u92 92),Z2463,Z3932⟩,⟨(R (R Z593 u74 74) u92 92),Z1603,(R u101 Z2742 101),(R Z4008 u106 106)⟩,⟨Z804,(R u101 Z1898 101),(R u62 Z3166 62),Z4106⟩⟩,⟨⟨(R u65 Z65 65),(R u71 Z1163 71),(R u101 Z2304 101),Z3665⟩,⟨Z387,Z1447,(R (R (R u50 Z2563 50) u58 58) u178 178),(R Z3951 u106 106)⟩,⟨(R Z700 u74 74),(R u37 (R u1 Z1677 1) 37),Z2807,Z4045⟩,⟨(R u50 Z877 50),(R u101 Z1940 101),(R (R Z3260 u123 123) u125 125),(R Z4126 u124 124)⟩⟩,⟨⟨Z163,Z1199,(R u62 Z2349 62),Z3854⟩,⟨Z496,Z1553,(R (R Z2646 u113 113) u123 123),Z3970⟩,⟨(R u71 Z746 71),Z1787,Z2862,Z4064⟩,⟨Z952,Z2031,Z3327,Z4149⟩⟩,⟨⟨Z289,Z1227,Z2411,Z3910⟩,⟨Z535,Z1572,Z2665,Z3989⟩,⟨Z777,Z1856,Z2910,(R Z4085 u106 106)⟩,⟨(R Z1021 u92 92),Z2135,Z3425,(R Z1021 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1125 u82 82),Z2267,Z3551⟩,⟨(R u7 Z342 7),(R (R Z1392 u92 92) u123 123),Z2485,Z3938⟩,⟨(R Z597 u92 92),(R (R (R Z1628 u30 30) u64 64) u160 160),(R u62 Z2762 62),Z4013⟩,⟨(R u1 Z819 1),(R u37 Z1907 37),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190),(R Z4111 u124 124)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1172 71),Z2330,Z3689⟩,⟨(R u65 Z424 65),(R (R Z1472 u30 30) u157 157),Z2606,Z3956⟩,⟨(R u7 Z713 7),Z1712,Z2817,Z4050⟩,⟨Z917,(R u37 (R u7 Z1971 7) 37),Z3299,(R Z4132 u106 106)⟩⟩,⟨⟨Z181,Z1209,(R (R Z2380 u106 106) u126 126),Z3896⟩,⟨Z503,Z1557,(R u50 Z2650 50),Z3975⟩,⟨Z758,Z1813,(R (R Z2880 u64 64) u184 184),Z4068⟩,⟨Z966,Z2051,Z3372,(R Z4159 u124 124)⟩⟩,⟨⟨(R u7 Z316 7),(R u57 Z1248 57),Z2420,Z3916⟩,⟨Z546,Z1585,Z2683,Z3994⟩,⟨Z785,Z1867,(R u57 Z2925 57),Z4089⟩,⟨Z1032,(R (R Z2142 u58 58) u170 170),Z3446,Z1032⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u7 Z1137 7),(R (R Z2275 u106 106) u124 124),Z3633⟩,⟨(R u71 Z363 71),Z1401,(R u57 (R u50 Z2493 50) 57),Z3943⟩,⟨(R Z621 u5 5),(R (R (R Z1632 u30 30) u64 64) u160 160),(R u62 Z2768 62),Z4035⟩,⟨(R u1 Z830 1),(R u37 Z1913 37),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4116⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1183,Z2336,Z3752⟩,⟨Z447,(R u94 (R u90 Z1531 90) 94),(R (R Z2619 u59 59) u179 179),Z3961⟩,⟨(R u7 Z720 7),(R u50 Z1729 50),Z2832,Z4054⟩,⟨Z924,(R u101 (R u71 Z1997 71) 101),(R (R Z3313 u124 124) u126 126),(R (R Z4137 u106 106) u124 124)⟩⟩,⟨⟨Z185,Z1217,Z2388,Z3900⟩,⟨Z514,Z1562,Z2655,Z3980⟩,⟨Z768,Z1819,Z2894,Z4072⟩,⟨(R Z994 u148 148),Z2057,Z3384,(R Z4166 u124 124)⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1254 57),Z2435,(R Z3922 u106 106)⟩,⟨(R (R Z568 u44 44) u140 140),Z1590,(R (R Z2697 u114 114) u124 124),Z4000⟩,⟨Z794,(R u37 Z1873 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4095⟩,⟨Z1054,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3475,Z1054⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1080,(R Z2218 u105 105),Z3501⟩,⟨(R u71 Z332 71),(R (R Z1365 u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3929⟩,⟨Z577,Z1597,(R u37 Z2712 37),Z4005⟩,⟨Z801,(R u101 Z1892 101),(R u57 Z3118 57),Z4103⟩⟩,⟨⟨(R u1 Z44 1),(R u7 Z1148 7),(R u37 Z2285 37),Z3651⟩,⟨(R u71 Z369 71),Z1412,(R u50 Z2553 50),Z3948⟩,⟨Z656,(R Z1657 u92 92),Z2795,(R Z4041 u106 106)⟩,⟨(R u50 Z868 50),(R u101 Z1937 101),Z3257,Z4123⟩⟩,⟨⟨Z155,Z1195,(R u62 Z2345 62),Z3823⟩,⟨(R Z461 u26 26),(R u94 Z1540 94),(R Z2643 u113 113),Z3967⟩,⟨(R u71 Z739 71),(R (R Z1763 u106 106) u114 114),Z2843,Z4060⟩,⟨Z943,Z2025,Z3322,(R Z4144 u124 124)⟩⟩,⟨⟨Z284,Z1224,Z2404,Z3907⟩,⟨Z526,Z1568,(R u50 Z2661 50),Z3986⟩,⟨Z774,(R (R Z1844 u44 44) u164 164),Z2907,Z4079⟩,⟨(R (R Z1017 u82 82) u92 92),Z2122,Z3413,(R (R Z1017 u82 82) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1100 u30 30) u150 150),Z2254,Z3524⟩,⟨(R u7 Z339 7),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2465,(R Z3933 u124 124)⟩,⟨(R Z594 u74 74),Z1606,Z2753,Z4009⟩,⟨Z808,(R u101 Z1901 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z4107⟩⟩,⟨⟨(R u65 Z68 65),(R u71 Z1167 71),(R u101 Z2317 101),Z3666⟩,⟨(R u1 Z389 1),(R (R Z1469 u30 30) u157 157),(R (R (R u50 Z2565 50) u58 58) u178 178),Z3952⟩,⟨Z705,(R u37 (R u1 Z1678 1) 37),Z2811,Z4046⟩,⟨(R u50 Z880 50),(R u101 Z1941 101),(R Z3262 u123 123),(R Z4127 u124 124)⟩⟩,⟨⟨Z164,Z1200,Z2351,Z3866⟩,⟨Z497,Z1554,Z2647,(R Z3971 u106 106)⟩,⟨(R u71 Z748 71),Z1788,Z2863,Z4065⟩,⟨Z954,Z2033,Z3328,(R Z4150 u124 124)⟩⟩,⟨⟨(R u7 Z305 7),Z1228,Z2414,Z3911⟩,⟨Z538,Z1579,Z2667,(R Z3990 u106 106)⟩,⟨Z778,Z1858,Z2911,(R Z4086 u106 106)⟩,⟨(R (R Z1022 u82 82) u92 92),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3427,(R (R Z1022 u82 82) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1129,(R (R Z2270 u106 106) u124 124),Z3608⟩,⟨(R u7 Z343 7),(R (R Z1393 u89 89) u123 123),Z2486,Z3939⟩,⟨(R (R Z598 u74 74) u92 92),(R (R (R Z1629 u30 30) u64 64) u160 160),(R u62 (R u50 Z2764 50) 62),(R Z4014 u124 124)⟩,⟨(R u1 Z823 1),(R u37 Z1908 37),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),Z4113⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1174 71),(R u62 Z2332 62),Z3690⟩,⟨(R (R (R Z436 u74 74) u89 89) u105 105),(R u94 Z1475 94),(R (R Z2615 u59 59) u179 179),(R Z3957 u124 124)⟩,⟨(R u7 Z714 7),(R u50 Z1724 50),Z2824,Z4051⟩,⟨Z919,(R u37 (R u7 Z1973 7) 37),Z3300,(R Z4133 u106 106)⟩⟩,⟨⟨Z182,Z1212,Z2382,Z3897⟩,⟨Z505,Z1558,(R u50 Z2651 50),Z3976⟩,⟨Z761,Z1814,(R (R Z2881 u64 64) u184 184),Z4069⟩,⟨Z969,Z2054,Z3373,Z4161⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u57 Z1250 57),Z2430,Z3918⟩,⟨Z547,Z1586,Z2692,Z3995⟩,⟨Z788,Z1868,(R u57 Z2926 57),Z4090⟩,⟨(R Z1046 u5 5),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3449,(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1139 7),Z2276,Z3635⟩,⟨(R u71 Z365 71),Z1402,(R u57 (R u50 Z2497 50) 57),Z3944⟩,⟨Z626,(R u94 Z1634 94),(R u62 (R u50 Z2770 50) 62),Z4036⟩,⟨(R Z833 u145 145),(R u37 Z1914 37),(R (R (R Z3233 u59 59) u64 64) u191 191),Z4117⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1184,(R u62 Z2339 62),Z3754⟩,⟨Z451,(R u94 (R u90 Z1532 90) 94),(R (R Z2620 u59 59) u179 179),Z3963⟩,⟨(R u7 Z722 7),(R u50 Z1732 50),Z2834,Z4055⟩,⟨Z926,(R u101 (R u71 Z1999 71) 101),(R (R Z3316 u124 124) u126 126),(R Z4139 u106 106)⟩⟩,⟨⟨Z186,Z1219,Z2389,Z3901⟩,⟨Z515,Z1563,Z2656,Z3982⟩,⟨Z769,Z1822,Z2895,Z4074⟩,⟨(R Z995 u148 148),(R u57 Z2067 57),Z3385,(R Z995 u148 148)⟩⟩,⟨⟨(R u71 Z322 71),Z1341,Z2439,Z3923⟩,⟨(R (R Z569 u44 44) u140 140),Z1591,(R (R Z2699 u114 114) u124 124),Z4001⟩,⟨Z795,(R u37 Z1879 37),(R u62 (R u57 Z3106 57) 62),(R Z4097 u124 124)⟩,⟨(R Z1072 u69 69),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3488,(R Z1072 u69 69)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2251438 ok2251438)
