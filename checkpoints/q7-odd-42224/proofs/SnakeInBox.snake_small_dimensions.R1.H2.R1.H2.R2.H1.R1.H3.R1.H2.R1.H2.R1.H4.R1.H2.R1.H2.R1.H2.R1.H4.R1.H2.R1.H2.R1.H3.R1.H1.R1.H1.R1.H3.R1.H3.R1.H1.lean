import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2446697 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3457387) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 90673421184014633310388236) (lf 46734814781461) (lf 139104127590605)) (node (node (lf 13825851536) (lf 15033171992) (lf 13825851536) (lf 13825851536)) (lf 1466531) (lf 68725718605853) (lf 1859763)) (node (node (lf 85835946946058649289785356) (lf 126455917625396) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1556640) (lf 7181492323) (lf 3227907)) (node (node (lf 95119098552453) (lf 131955623329876) (lf 95119098552453) (lf 95119098552453)) (lf 12175328519692063703106) (lf 136904835916005) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3408249) (lf 13221568645) (lf 13221568645)) (lf 7449468971) (lf 972894631594852500) (lf 69826438324327)) (node (node (lf 11879587985) (lf 116558702215196) (lf 11879587985) (lf 11879587985)) (lf 12752142502) (lf 139103053766813) (lf 2056315)) (node (node (lf 6375596059) (lf 139650460008506) (lf 6375596059) (lf 6375596059)) (lf 55531042054213) (lf 13134550210374361710628) (lf 3162383)) (node (node (lf 10847144907794593103878) (lf 136354877866086) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 7315628109) (lf 136905372803241) (lf 3162443))) (node (node (node (lf 79790579942186610048679940) (lf 3383707) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 26941055115281) (lf 66526963769417) (lf 1974385)) (node (node (lf 29138736029701) (lf 116559507521576) (lf 29138736029701) (lf 29138736029701)) (lf 138001260044443) (lf 9298167940976408625308) (lf 16846250171)) (node (node (lf 2885984291) (lf 16644595832) (lf 2885984291) (lf 2885984291)) (lf 125908377182341) (lf 108203214782563847118798918) (lf 3522845)) (node (lf 128104447402149) (lf 909391) (lf 16040943787) (lf 3424597))) (node (node (node (lf 86321394720901) (lf 15301640199) (lf 86321394720901) (lf 86321394720901)) (lf 132503030833297) (lf 6241869907) (lf 1085497268139327664)) (node (node (lf 5972893717) (lf 123156845821996) (lf 5972893717) (lf 5972893717)) (lf 68723570745373) (lf 12986944728738600517712) (lf 69826438225983)) (node (node (lf 29140078370853) (lf 15033172047) (lf 29140078370853) (lf 29140078370853)) (lf 99135754527527676485877828) (lf 62129454243913) (lf 3326251)) (node (lf 129204361732267) (lf 132506252353741) (lf 68726792429645) (lf 3514795)))) (node (node (node (node (lf 13020446852) (lf 3375473) (lf 13020446852) (lf 13020446852)) (lf 130303739125925) (lf 12544200349672429731860) (lf 9298240007368016167116)) (node (node (lf 3288473613) (lf 16643981336) (lf 3288473613) (lf 3288473613)) (lf 4094074901) (lf 68725987057741) (lf 8121147495)) (node (node (lf 88521223397517) (lf 139650057355316) (lf 88521223397517) (lf 88521223397517)) (lf 1597507) (lf 15369789603) (lf 3350935)) (node (node (lf 125905424130181) (lf 125359358771296) (lf 125905424130181) (lf 125905424130181)) (lf 1925325) (lf 132506789404873) (lf 3227973))) (node (node (node (lf 11074183301) (lf 3506553) (lf 11074183301) (lf 11074183301)) (lf 12819243183) (lf 1777875) (lf 140203907735787)) (node (node (lf 1812111379) (lf 131951865233436) (lf 1812111379) (lf 1812111379)) (lf 8120508441) (lf 139103322218701) (lf 8389615675)) (node (node (lf 53328528793629) (lf 1597519) (lf 53328528793629) (lf 53328528793629)) (lf 55531042021381) (lf 128108474425541) (lf 3293455)) (node (node (lf 11745435815) (lf 138554572243056) (lf 11745435815) (lf 11745435815)) (lf 15906513101) (lf 8855486620552901755048) (lf 3293515))) (node (node (node (lf 110510650499205) (lf 3506559) (lf 110510650499205) (lf 110510650499205)) (lf 11215841098488869093392) (lf 15101272277) (lf 111225344864161882050265136)) (node (node (lf 46732801187861) (lf 131952670539816) (lf 46732801187861) (lf 46732801187861)) (lf 1126004372998013082) (lf 12913153249393756454942) (lf 1711436586065690716)) (node (node (lf 12013838499) (lf 13422420040) (lf 12013838499) (lf 12013838499)) (lf 1630279) (lf 128108608413863) (lf 3326241)) (node (lf 792726454291169416) (lf 1958095) (lf 62129722712165) (lf 3359067))) (node (node (node (lf 112710479126669) (lf 17046683655) (lf 112710479126669) (lf 112710479126669)) (lf 16174686353) (lf 16846135515) (lf 974899)) (node (node (lf 32437673631771) (lf 136350985551916) (lf 32437673631771) (lf 32437673631771)) (lf 1432179320012783646) (lf 123710025212065) (lf 14093884496544365527102)) (node (node (lf 55528088969221) (lf 15435874383) (lf 55528088969221) (lf 55528088969221)) (lf 99135754527527676485861384) (lf 57731273269289) (lf 3326257)) (node (lf 129205167022243) (lf 132506252353681) (lf 132507057873125) (lf 3424613)))) (node (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (lf 8707655931444491223180) (lf 119311307530437) (lf 9298226494919463764140)) (node (node (lf 5436088337) (lf 94568469331996) (lf 5436088337) (lf 5436088337)) (lf 12148162724) (lf 68725718556701) (lf 8121032793)) (node (node (lf 720662262378037388) (lf 13893058618) (lf 720662262378037388) (lf 720662262378037388)) (lf 811075) (lf 8634112179769926238370) (lf 3490053)) (node (node (lf 125906229436549) (lf 138553498501216) (lf 125906229436549) (lf 125906229436549)) (lf 1925339) (lf 128108608430249) (lf 3293511))) (node (node (node (lf 73735) (lf 3375485) (lf 73735) (lf 73735)) (lf 16040452267) (lf 122060287918278) (lf 140203773485287)) (node (node (lf 15944596496403) (lf 94569274638376) (lf 15944596496403) (lf 15944596496403)) (lf 94902964506261946789871642) (lf 121510330736797) (lf 8255266875)) (node (node (lf 53328528744465) (lf 15033172035) (lf 53328528744465) (lf 53328528744465)) (lf 125907840344261) (lf 1062977070778040516) (lf 3473689)) (node (node (lf 15503515811) (lf 139654889193596) (lf 15503515811) (lf 15503515811)) (lf 15906611405) (lf 7449960491) (lf 3244369))) (node (node (node (lf 109960827576452) (lf 11274616839) (lf 109960827576452) (lf 109960827576452)) (lf 11879702697) (lf 16711950553) (lf 132507192107217)) (node (node (lf 117110136348821) (lf 98967589650476) (lf 117110136348821) (lf 117110136348821)) (lf 33539064504349) (lf 17114603743) (lf 1711436585126035516)) (node (node (lf 8338730055520019054755) (lf 125357748158536) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1035941177416278210) (lf 1071984270166769830) (lf 3211559)) (node (lf 1044931881915941000) (lf 62128917192781) (lf 59930565189677) (lf 3277151))) (node (node (node (lf 918828892453732493) (lf 12080021528) (lf 918828892453732493) (lf 918828892453732493)) (lf 3557187619) (lf 14967070875) (lf 811091)) (node (node (lf 10404368998033204142098) (lf 12080144436) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1564847) (lf 1013431976714764448) (lf 140204511707358)) (node (node (lf 88253503491431971867082756) (lf 16643981391) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8560226109437932765320) (lf 66527500738633) (lf 3506485)) (node (lf 1417261) (lf 1728595) (lf 130307900350637) (lf 3359079)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3391859) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3288719399) (lf 119311307415701) (lf 69826572574827)) (node (node (lf 11879456909) (lf 13087506460) (lf 11879456909) (lf 11879456909)) (lf 12148048020) (lf 139103322218715) (lf 2040024)) (node (node (lf 2214846491) (lf 126456320278586) (lf 2214846491) (lf 2214846491)) (lf 1859779) (lf 59930162274341) (lf 3211529)) (node (node (lf 8412526040113556504708) (lf 136354743648356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6241787981) (lf 136904835899593) (lf 3424585))) (node (node (node (lf 40133852209157) (lf 3473789) (lf 40133852209157) (lf 40133852209157)) (lf 1450033) (lf 53332287332377) (lf 8855513644349823500462)) (node (node (lf 46732801122323) (lf 13087604776) (lf 46732801122323) (lf 46732801122323)) (lf 94905178115550791936065562) (lf 8265136760400524181660) (lf 16980598971)) (node (node (lf 15100813457) (lf 15436636262) (lf 15100813457) (lf 15100813457)) (lf 125907571875973) (lf 1062977070777794724) (lf 3244315)) (node (lf 2751782949) (lf 1695823) (lf 16846266603) (lf 3277139))) (node (node (node (lf 24740957888517) (lf 13422362631) (lf 24740957888517) (lf 24740957888517)) (lf 97318390276241) (lf 136903762026697) (lf 1085498367919587504)) (node (node (lf 116560313417877) (lf 109962706092076) (lf 116560313417877) (lf 116560313417877)) (lf 68723570860061) (lf 53332690051153) (lf 16980590812)) (node (node (lf 55528088969251) (lf 138551887888456) (lf 55528088969251) (lf 55528088969251)) (lf 40136939708425) (lf 66527500755045) (lf 3424553)) (node (lf 58827831877675) (lf 101553310987325458780586000) (lf 62129722662957) (lf 3408225))) (node (node (node (lf 647199) (lf 13422362648) (lf 647199) (lf 647199)) (lf 1482931) (lf 53332555817045) (lf 2056419)) (node (node (lf 14631010459) (lf 13893009460) (lf 14631010459) (lf 14631010459)) (lf 17114325179) (lf 1859683) (lf 1148555359906676926)) (node (node (lf 99517413499043) (lf 17047347326) (lf 99517413499043) (lf 99517413499043)) (lf 647245) (lf 66528037642281) (lf 3522875)) (node (lf 59927477755949) (lf 1745107) (lf 132507057823917) (lf 3506535))))) (node (node (node (node (node (lf 1335429) (lf 3309933) (lf 1335429) (lf 1335429)) (lf 90673421238059478307602444) (lf 51133264076869) (lf 139104127590573)) (node (node (lf 1187857) (lf 15301640216) (lf 1187857) (lf 1187857)) (lf 12550824099) (lf 53332555767885) (lf 1728691)) (node (node (lf 85837127663781805736280084) (lf 131953475846196) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12752126112) (lf 6913024035) (lf 3252619)) (node (node (lf 125905692598437) (lf 136353669906516) (lf 125905692598437) (lf 125905692598437)) (lf 1695949) (lf 128108608659657) (lf 3547567))) (node (node (node (lf 10000375941) (lf 3424633) (lf 10000375941) (lf 10000375941)) (lf 4228243495) (lf 990909030104334484) (lf 69826438291503)) (node (node (lf 14027071633) (lf 123155772080156) (lf 14027071633) (lf 14027071633)) (lf 3557105689) (lf 123709890928845) (lf 8523849851)) (node (node (lf 6375858207) (lf 13422362691) (lf 6375858207) (lf 6375858207)) (lf 46734143692805) (lf 13134568224772871192612) (lf 3211535)) (node (node (lf 96218610196643) (lf 138553901154406) (lf 96218610196643) (lf 96218610196643)) (lf 100344827939109294114897932) (lf 132506789159081) (lf 3195211))) (node (node (node (lf 79791760533807327459983364) (lf 3408255) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 62125695672361) (lf 53332287234073) (lf 62129856946257)) (node (node (lf 46730922074117) (lf 123156577386536) (lf 46730922074117) (lf 46730922074117)) (lf 855786745484361882) (lf 1826911) (lf 16846119099)) (node (node (lf 87650737709102135901454371) (lf 16912449603) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 7822338331541218279556) (lf 108203214782563847118798886) (lf 3178785)) (node (lf 97318121824393) (lf 1712335) (lf 16846250155) (lf 3473749))) (node (node (node (lf 95117487743109) (lf 16107044871) (lf 95117487743109) (lf 95117487743109)) (lf 11879653521) (lf 104576584825608357357961242) (lf 1007735)) (node (node (lf 2214797321) (lf 125355869110316) (lf 2214797321) (lf 2214797321)) (lf 1564735) (lf 12986944728738600517664) (lf 14093884496544902529118)) (node (node (lf 55528357437477) (lf 15034081376) (lf 55528357437477) (lf 55528357437477)) (lf 99135164195684672269221896) (lf 62129454243881) (lf 3457325)) (node (lf 102815948431523) (lf 132506252353737) (lf 68726792429613) (lf 3539297)))) (node (node (node (node (lf 1089541) (lf 3408241) (lf 1089541) (lf 1089541)) (lf 130304007577765) (lf 12544182333624451366932) (lf 9298240007368016167084)) (node (node (lf 5435957261) (lf 16912449560) (lf 5435957261) (lf 5435957261)) (lf 3557072917) (lf 53332555702301) (lf 8523800679)) (node (node (lf 121506840682651) (lf 13087752250) (lf 121506840682651) (lf 121506840682651)) (lf 565315) (lf 15772475619) (lf 3416479)) (node (node (lf 99517413499013) (lf 126458870415456) (lf 99517413499013) (lf 99517413499013)) (lf 1794255) (lf 132506789404841) (lf 3342661))) (node (node (node (lf 13221666949) (lf 3539321) (lf 13221666949) (lf 13221666949)) (lf 16040468655) (lf 1827033) (lf 140203907735783)) (node (node (lf 5570207763) (lf 136349911810076) (lf 5570207763) (lf 5570207763)) (lf 171527303921688) (lf 123709890863261) (lf 8523833451)) (node (node (lf 53328528793625) (lf 1695939) (lf 53328528793625) (lf 53328528793625)) (lf 97926090784102505085681668) (lf 130307766132901) (lf 3326223)) (node (node (lf 15503532199) (lf 139654083887216) (lf 15503532199) (lf 15503532199)) (lf 14832738501) (lf 9150666052579047833768) (lf 3342667))) (node (node (node (lf 110512261111941) (lf 3539327) (lf 110512261111941) (lf 110512261111941)) (lf 97318524526761) (lf 14564368585) (lf 13577312605488242360368)) (node (node (lf 46732801122309) (lf 136350717116456) (lf 46732801122309) (lf 46732801122309)) (lf 1126002723126591642) (lf 12913288357382577569822) (lf 1711436586065690684)) (node (node (lf 15235063971) (lf 13893173320) (lf 15235063971) (lf 15235063971)) (lf 12027628456416746422278) (lf 1071984270166999238) (lf 3359011)) (node (lf 1044931881915957412) (lf 1712209) (lf 68727060930667) (lf 3178845))) (node (node (node (lf 112711552868493) (lf 10469212184) (lf 112711552868493) (lf 112711552868493)) (lf 8855234388183685070992) (lf 14832853147) (lf 1007715)) (node (node (lf 32437539397651) (lf 138550008840236) (lf 32437539397651) (lf 32437539397651)) (lf 1564859) (lf 123709890961569) (lf 14093884494345342271550)) (node (node (lf 55528894341157) (lf 15436734566) (lf 55528894341157) (lf 55528894341157)) (lf 114912455614661) (lf 66528037642341) (lf 3375413)) (node (lf 1053937981860438178) (lf 8855446076609906966728) (lf 139104396091627) (lf 3457381)))) (node (node (node (node (lf 2483200005) (lf 3506545) (lf 2483200005) (lf 2483200005)) (lf 1062946280693907596) (lf 121510330785989) (lf 9298240007367613317292)) (node (node (lf 5436219409) (lf 98966515908636) (lf 5436219409) (lf 5436219409)) (lf 12148162708) (lf 105181121531399715726917660) (lf 1693419988264484952)) (node (node (lf 990879889489084564) (lf 116560715481146) (lf 990879889489084564) (lf 990879889489084564)) (lf 1614019) (lf 1876069) (lf 3514795)) (node (node (lf 6641602578041397330052) (lf 139653010145376) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1053962173398220994) (lf 136905372803301) (lf 3342663))) (node (node (node (lf 319495) (lf 3391869) (lf 319495) (lf 319495)) (lf 16040452263) (lf 1777753) (lf 131407411994799)) (node (node (lf 29138736029715) (lf 98967321215016) (lf 29138736029715) (lf 29138736029715)) (lf 94905178124558541550665770) (lf 139103053717661) (lf 17114833147)) (node (node (lf 10625473221738958618640) (lf 15033983072) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 112713432342661) (lf 1062977070778040484) (lf 3490073)) (node (lf 15503581351) (lf 14832738445) (lf 109412288176133265261609002) (lf 3260753))) (node (node (node (lf 109962438189188) (lf 11543085063) (lf 109962438189188) (lf 109962438189188)) (lf 132503030849705) (lf 16711885001) (lf 132507057856689)) (node (node (lf 117110136283269) (lf 102266124582956) (lf 117110136283269) (lf 117110136283269)) (lf 68723570860085) (lf 17114587355) (lf 139105067180253)) (node (node (lf 1351717) (lf 126457259802696) (lf 1351717) (lf 1351717)) (lf 1646665) (lf 1071983720075411622) (lf 3227943)) (node (lf 1400875) (lf 62128917192777) (lf 68726792478765) (lf 3318163))) (node (node (node (lf 918828892453707908) (lf 12482723864) (lf 918828892453707908) (lf 918828892453707908)) (lf 3557187603) (lf 16846119067) (lf 811059)) (node (node (lf 10404369013426501148690) (lf 13087703092) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 2089151) (lf 1013431976714698912) (lf 140204511707326)) (node (node (lf 95119098552483) (lf 16644694136) (lf 95119098552483) (lf 95119098552483)) (lf 8560262138234951729288) (lf 66527500738601) (lf 3522869)) (node (lf 26941055131685) (lf 6107603027) (lf 139104127639725) (lf 3408231)))) (node (node (node (node (lf 9463472261) (lf 3539315) (lf 9463472261) (lf 9463472261)) (lf 4228259887) (lf 121510330671253) (lf 69826572574823)) (node (node (lf 10805715081) (lf 109961632350236) (lf 10805715081) (lf 10805715081)) (lf 1564851) (lf 123709890977949) (lf 16712007896)) (node (node (lf 4228128799) (lf 131953878499386) (lf 4228128799) (lf 4228128799)) (lf 1613893) (lf 13134568226422340206660) (lf 3227913)) (node (node (lf 1368103) (lf 138553766936676) (lf 1368103) (lf 1368103)) (lf 5436448781) (lf 136904835899561) (lf 3457353))) (node (node (node (lf 40134925950981) (lf 3506557) (lf 40134925950981) (lf 40134925950981)) (lf 26941189365801) (lf 66526426865737) (lf 9372026984762365821102)) (node (node (lf 15944596496389) (lf 109962437656616) (lf 15944596496389) (lf 15944596496389)) (lf 94905178124557991190806554) (lf 9298167940976811344028) (lf 17114816747)) (node (node (lf 123156108116112) (lf 16107044931) (lf 123156108116112) (lf 123156108116112)) (lf 125908377247941) (lf 1892455) (lf 3277083)) (node (lf 57727649128487) (lf 663631) (lf 15906726059) (lf 3342675))) (node (node (node (lf 42334217805837) (lf 1695751) (lf 42334217805837) (lf 42334217805837)) (lf 132503030833321) (lf 136904298930377) (lf 8892402629997261095088)) (node (node (lf 116560313360516) (lf 11543371820) (lf 116560313360516) (lf 116560313360516)) (lf 33538661785629) (lf 53332690051105) (lf 139105000063196)) (node (node (lf 29140078338083) (lf 139651399532616) (lf 29140078338083) (lf 29140078338083)) (lf 48933703852103) (lf 57731273498697) (lf 3522857)) (node (lf 10994736874783114616866) (lf 101553901283135817486237712) (lf 68727060930637) (lf 3440993))) (node (node (node (lf 647215) (lf 647192) (lf 647215) (lf 647215)) (lf 12550840499) (lf 68725987057755) (lf 2056403)) (node (node (lf 14631256219) (lf 116560312827956) (lf 14631256219) (lf 14631256219)) (lf 17114325167) (lf 6913040483) (lf 3162371)) (node (node (lf 125905692565667) (lf 123159530176596) (lf 125905692565667) (lf 125905692565667)) (lf 745549) (lf 62129453998121) (lf 3211583)) (node (lf 59927477723173) (lf 14698586323) (lf 139104396091597) (lf 3359083))))) (node (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (lf 97318390292645) (lf 51132995510293) (lf 130307497500845)) (node (node (lf 1140957193) (lf 15435874328) (lf 1140957193) (lf 1140957193)) (lf 1482805) (lf 68725987057749) (lf 137454121795762)) (node (node (lf 85837127663781805736230924) (lf 136351522422836) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12752126112) (lf 15504023779) (lf 3285391)) (node (node (lf 99517145063557) (lf 138552693194836) (lf 99517145063557) (lf 99517145063557)) (lf 1679555) (lf 128108608659625) (lf 3178821))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (lf 7449600047) (lf 990910679573102740) (lf 110620845065368920025317422)) (node (node (lf 14027202705) (lf 125354795368476) (lf 14027202705) (lf 14027202705)) (lf 8120606761) (lf 139103322218709) (lf 8389615723)) (node (node (lf 1318945) (lf 13423370312) (lf 1318945) (lf 1318945)) (lf 55530236715013) (lf 13134568226422339960868) (lf 3244303)) (node (node (lf 11342766243) (lf 139653412798566) (lf 11342766243) (lf 11342766243)) (lf 14027432133) (lf 136904835670185) (lf 3244363))) (node (node (node (lf 79791760605864921497911300) (lf 3441023) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 62125695672337) (lf 66526963769369) (lf 13577312605488510992464)) (node (node (lf 46732801155093) (lf 125355600674856) (lf 46732801155093) (lf 46732801155093)) (lf 1126004372998078634) (lf 69825498701915) (lf 9372081034554964132026)) (node (node (lf 11208532131) (lf 16913031292) (lf 11208532131) (lf 11208532131)) (lf 8412634141899923931268) (lf 108203214755541699262988326) (lf 3211553)) (node (lf 128104984289447) (lf 1695943) (lf 9224444023324234498218) (lf 3490133))) (node (node (node (lf 112709673787525) (lf 16643981319) (lf 112709673787525) (lf 112709673787525)) (lf 16174686377) (lf 14967087323) (lf 974947)) (node (node (lf 10330573015638421438472) (lf 126455380754476) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 69823216705583) (lf 12986944728738332016672) (lf 14093884496544902529086)) (node (node (lf 29139809902597) (lf 15301640271) (lf 29139809902597) (lf 29139809902597)) (lf 99135754527523827993837576) (lf 66527500755017) (lf 3522861)) (node (lf 129205167038635) (lf 123709085524113) (lf 59930162339885) (lf 3375461)))) (node (node (node (node (lf 872488965) (lf 3441009) (lf 872488965) (lf 872488965)) (lf 792728653582860428) (lf 12544200348022960848916) (lf 8855504637150434525356)) (node (node (lf 3288473609) (lf 17046683672) (lf 3288473609) (lf 3288473609)) (lf 11363464594523139899412) (lf 68725987057693) (lf 2039929)) (node (node (lf 121506572230805) (lf 109963645616186) (lf 121506572230805) (lf 121506572230805)) (lf 581699) (lf 15504007331) (lf 3449251)) (node (node (lf 125906229502117) (lf 131956428636256) (lf 125906229502117) (lf 125906229502117)) (lf 1794243) (lf 136904835915977) (lf 3211591))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (lf 11745452199) (lf 1777863) (lf 132507192058031)) (node (node (lf 10109185075051814354963) (lf 138548935098396) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 1531963) (lf 139103322218653) (lf 8523833435)) (node (node (lf 53328528777241) (lf 14227767363) (lf 53328528777241) (lf 53328528777241)) (lf 97926681079912863791333380) (lf 128108474179749) (lf 3424531)) (node (node (lf 11745419427) (lf 138555109113976) (lf 11745419427) (lf 11745419427)) (lf 15906480325) (lf 9150666052578913616040) (lf 3457357))) (node (node (node (lf 110512261177481) (lf 196615) (lf 110512261177481) (lf 110512261177481)) (lf 11879702701) (lf 16711885013) (lf 13577312604388730732592)) (node (node (lf 99516339626117) (lf 138549740404776) (lf 99516339626117) (lf 99516339626117)) (lf 9224227823600260169882) (lf 15101321435) (lf 1711436586065559612)) (node (node (lf 11476983971) (lf 116561655005256) (lf 11476983971) (lf 11476983971)) (lf 12027736546106338197510) (lf 1071984270166999206) (lf 3178789)) (node (lf 1044928033423917192) (lf 53331750395977) (lf 62129722712109) (lf 3277149))) (node (node (node (lf 95118293049477) (lf 11274616856) (lf 95118293049477) (lf 95118293049477)) (lf 1466419) (lf 14967070931) (lf 1007699)) (node (node (lf 50031738724379) (lf 139649520484396) (lf 50031738724379) (lf 50031738724379)) (lf 12819325103) (lf 1013431976714764496) (lf 115457101795695841518534718)) (node (node (lf 55528357404677) (lf 16107044943) (lf 55528357404677) (lf 55528357404677)) (lf 8560262142083443769540) (lf 62129454227529) (lf 3424565)) (node (lf 1053944579064430763) (lf 8265082710607389065360) (lf 132507057873069) (lf 3506533)))) (node (node (node (node (lf 4630683653) (lf 3539313) (lf 4630683653) (lf 4630683653)) (lf 1062944631225090188) (lf 121510330785941) (lf 1957999)) (node (node (lf 9731940489) (lf 102265050841116) (lf 9731940489) (lf 9731940489)) (lf 99517749035156) (lf 105181121517887267174711324) (lf 16712007896)) (node (node (lf 990879889489084556) (lf 123157785346106) (lf 990879889489084556) (lf 990879889489084556)) (lf 1630403) (lf 59930162520133) (lf 3522821)) (node (node (lf 8412490009117514285188) (lf 126459138850916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1679437) (lf 132506789388489) (lf 3375433))) (node (node (node (lf 581639) (lf 3416479) (lf 581639) (lf 581639)) (lf 16040583343) (lf 53332287332425) (lf 140203773452463)) (node (node (lf 46730922074131) (lf 102265856147496) (lf 46730922074131) (lf 46730922074131)) (lf 94905178124558541550665754) (lf 139103053652125) (lf 16980599019)) (node (node (lf 10805813393) (lf 15301640259) (lf 10805813393) (lf 10805813393)) (lf 125908377215173) (lf 1044961022799544484) (lf 3522841)) (node (lf 1035923583082487970) (lf 15906480269) (lf 16040960235) (lf 3342673))) (node (node (node (lf 1155085) (lf 12080021511) (lf 1155085) (lf 1155085)) (lf 16174686383) (lf 123709622493385) (lf 132507057660081)) (node (node (lf 98966516703364) (lf 11543273516) (lf 98966516703364) (lf 98966516703364)) (lf 33539064438813) (lf 1144037465621479630) (lf 139105000063196)) (node (node (lf 24741763391523) (lf 131954818023496) (lf 24741763391523) (lf 24741763391523)) (lf 44535120453701) (lf 1908841) (lf 3309863)) (node (lf 32438747504683) (lf 53331750363153) (lf 68727060930661) (lf 3342687))) (node (node (node (lf 647185) (lf 548888) (lf 647185) (lf 647185)) (lf 3959840803) (lf 9224371956933029675162) (lf 679987)) (node (node (lf 120409073885339) (lf 109963242962996) (lf 120409073885339) (lf 120409073885339)) (lf 17114325167) (lf 1013431976446263456) (lf 140204511576254)) (node (node (lf 99517145063587) (lf 16912449615) (lf 99517145063587) (lf 99517145063587)) (lf 8560262142083443769480) (lf 57731139051561) (lf 3227961)) (node (lf 33538393350181) (lf 5704933395) (lf 139104396091621) (lf 3424615)))) (node (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (lf 7449485359) (lf 990910679573217476) (lf 62129856897071)) (node (node (lf 11879456905) (lf 10469629980) (lf 11879456905) (lf 11879456905)) (lf 1466535) (lf 139103053766869) (lf 16712007896)) (node (node (lf 6375612447) (lf 136351925076026) (lf 6375612447) (lf 6375612447)) (lf 46734412161093) (lf 13134568226422340206628) (lf 3178765)) (node (node (lf 56627600613411) (lf 139653278580836) (lf 56627600613411) (lf 56627600613411)) (lf 6241755205) (lf 128108474212521) (lf 3490121))) (node (node (node (lf 40133852274697) (lf 3539325) (lf 40133852274697) (lf 40133852274697)) (lf 62125695688749) (lf 48933972287513) (lf 9372026984762097385646)) (node (node (lf 29139004497941) (lf 11274936360) (lf 29139004497941) (lf 29139004497941)) (lf 105015911211163) (lf 9298167940976811278492) (lf 17114816731)) (node (node (lf 1335331) (lf 16107724912) (lf 1335331) (lf 1335331)) (lf 117111747289221) (lf 61029808136231) (lf 3293467)) (node (lf 7046766601) (lf 647239) (lf 16040943843) (lf 3375445))) (node (node (node (lf 9887797112474236461060) (lf 14227767303) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11879686289) (lf 1117015867454554312) (lf 1085498367919390896)) (node (node (lf 2214797333) (lf 13892943916) (lf 2214797333) (lf 2214797333)) (lf 68723570810925) (lf 53332690018385) (lf 16980476124)) (node (node (lf 55528357404707) (lf 14227767375) (lf 55528357404707) (lf 55528357404707)) (lf 57729796874309) (lf 57731273498665) (lf 3195179)) (node (lf 10994736881380318601250) (lf 123709085556937) (lf 68727060930605) (lf 3473761))) (node (node (node (lf 9961593105864873607174) (lf 1695768) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12148170915) (lf 53332555816989) (lf 2056371)) (node (node (lf 1286173) (lf 123157382692916) (lf 1286173) (lf 1286173)) (lf 12752126112) (lf 7181475939) (lf 3187075)) (node (node (lf 125906229436579) (lf 125358553464916) (lf 125906229436579) (lf 125906229436579)) (lf 745551) (lf 66527500509225) (lf 3277119)) (node (lf 59926403915789) (lf 1794259) (lf 139104396091565) (lf 3391851))))) (node (node (node (node (node (lf 1597603) (lf 3342703) (lf 1597603) (lf 1597603)) (lf 95119232770189) (lf 12544200349672429731908) (lf 139104127393965)) (node (node (lf 2214731789) (lf 16107044888) (lf 2214731789) (lf 2214731789)) (lf 4094074917) (lf 53332555767837) (lf 8523817079)) (node (node (lf 88521223397525) (lf 138550545711156) (lf 88521223397525) (lf 88521223397525)) (lf 1441952) (lf 15772459235) (lf 3326211)) (node (node (lf 125906229469349) (lf 139652204838996) (lf 125906229469349) (lf 125906229469349)) (lf 1794253) (lf 136905372803303) (lf 3195205))) (node (node (node (lf 13221601413) (lf 3473785) (lf 13221601413) (lf 13221601413)) (lf 11879702695) (lf 14967054547) (lf 132507192090855)) (node (node (lf 7674638256168252833928) (lf 126454307012636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8120606745) (lf 123709890928797) (lf 8389615707)) (node (node (lf 18144022470681) (lf 1695811) (lf 18144022470681) (lf 18144022470681)) (lf 55531042086981) (lf 130307766132963) (lf 3260687)) (node (node (lf 127004935774371) (lf 136355548954736) (lf 127004935774371) (lf 127004935774371)) (lf 14832771277) (lf 9150666052579048063176) (lf 3260747))) (node (node (node (lf 92918464454789) (lf 3473791) (lf 92918464454789) (lf 92918464454789)) (lf 62125695639569) (lf 66526426767385) (lf 13577312605488510992432)) (node (node (lf 46731190509573) (lf 126455112319016) (lf 46731190509573) (lf 46731190509573)) (lf 1126004372998078618) (lf 69825498701855) (lf 2072701)) (node (node (lf 11476967587) (lf 17047249022) (lf 11476967587) (lf 11476967587)) (lf 8412670172895966150788) (lf 108203214782563847118569510) (lf 3277089)) (node (lf 97318121808009) (lf 1827023) (lf 1941613) (lf 3539285))) (node (node (node (lf 95118293082253) (lf 16912449543) (lf 95118293082253) (lf 95118293082253)) (lf 132503030800529) (lf 14832853203) (lf 974931)) (node (node (lf 1269787) (lf 131952938975276) (lf 1269787) (lf 1269787)) (lf 69823216705567) (lf 12986944727638820388896) (lf 14093884496544902398014)) (node (node (lf 55528894308389) (lf 15302516836) (lf 55528894308389) (lf 55528894308389)) (lf 99135754527527676485877768) (lf 66527500754985) (lf 3178801)) (node (lf 129205167055019) (lf 132505178546321) (lf 110016382146554406048989228) (lf 3391845)))) (node (node (node (node (lf 4630585349) (lf 3457393) (lf 4630585349) (lf 4630585349)) (lf 1062946280693907620) (lf 12544200349672429617172) (lf 9298240007368015970476)) (node (node (lf 5435957257) (lf 92369446043676) (lf 5435957257) (lf 5435957257)) (lf 99517816152213) (lf 68725718556749) (lf 8121147481)) (node (node (lf 121506840682645) (lf 12482895930) (lf 121506840682645) (lf 121506840682645)) (lf 680003) (lf 15772442787) (lf 3482023)) (node (node (lf 125905692565637) (lf 136354475212896) (lf 125905692565637) (lf 125905692565637)) (lf 1925315) (lf 136904835915945) (lf 3227975))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819226795) (lf 1827015) (lf 140203907735727)) (node (node (lf 1220629) (lf 139648446742556) (lf 1220629) (lf 1220629)) (lf 34638710399003) (lf 139103053717709) (lf 8523833403)) (node (node (lf 53328528777233) (lf 14228676692) (lf 53328528777233) (lf 53328528777233)) (lf 117111747322053) (lf 130307497435301) (lf 3408153)) (node (node (lf 127005338427555) (lf 139654620758136) (lf 127005338427555) (lf 127005338427555)) (lf 13758931085) (lf 1925227) (lf 3211601))) (node (node (node (lf 92368641532036) (lf 10469212167) (lf 92368641532036) (lf 92368641532036)) (lf 132503030849709) (lf 15101272265) (lf 132507192107241)) (node (node (lf 117108525670533) (lf 139649252048936) (lf 117108525670533) (lf 117108525670533)) (lf 33539064504365) (lf 140202833862875) (lf 14020088513050138345532)) (node (node (lf 15235080355) (lf 123158724870216) (lf 15235080355) (lf 15235080355)) (lf 15503794375) (lf 1044962122311188646) (lf 3326245)) (node (lf 1044931881915957384) (lf 62127843418185) (lf 68726792478821) (lf 3244383))) (node (node (node (lf 112711552966797) (lf 11543085080) (lf 112711552966797) (lf 112711552966797)) (lf 3959857203) (lf 16846151899) (lf 1007667)) (node (node (lf 10404224882845128286226) (lf 102266661453876) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 17114325179) (lf 8302034753247350751392) (lf 140204578824415)) (node (node (lf 55528894275589) (lf 16107823216) (lf 55528894275589) (lf 55528894275589)) (lf 7969930299079227113608) (lf 62129454227497) (lf 3473717)) (node (lf 1053944579064422562) (lf 8855446076609906966672) (lf 139104127639781) (lf 3539301)))) (node (node (node (node (lf 4630814725) (lf 3359091) (lf 4630814725) (lf 4630814725)) (lf 1062946280693858444) (lf 121510599237781) (lf 62129856929895)) (node (node (lf 10805715085) (lf 10469531676) (lf 10805715085) (lf 10805715085)) (lf 99517749035156) (lf 123709890978005) (lf 2040040)) (node (node (lf 990879889489035404) (lf 125356808634426) (lf 990879889489035404) (lf 990879889489035404)) (lf 1728707) (lf 57731139018789) (lf 3547567)) (node (node (lf 8412526037914533249156) (lf 131956697071716) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 5436448837) (lf 132506789388457) (lf 3408201))) (node (node (node (lf 1122313) (lf 3441021) (lf 1122313) (lf 1122313)) (lf 8781505959783715651750) (lf 66526963769429) (lf 9372026984762366017742)) (node (node (lf 46731190509587) (lf 11274838056) (lf 46731190509587) (lf 46731190509587)) (lf 94905178124558541550600218) (lf 9298167940976811344076) (lf 16980599003)) (node (node (lf 15100813469) (lf 15302418532) (lf 15100813469) (lf 15100813469)) (lf 117111478853765) (lf 1062975421309026468) (lf 3195163)) (node (lf 1384489) (lf 8707854109071898083468) (lf 15906726115) (lf 3227987))) (node (node (node (lf 24740957921293) (lf 1597447) (lf 24740957921293) (lf 24740957921293)) (lf 11879686313) (lf 136904298930389) (lf 1085498367919587536)) (node (node (lf 116558702747780) (lf 13087637548) (lf 116558702747780) (lf 116558702747780)) (lf 68723570860077) (lf 1843297) (lf 16980590828)) (node (node (lf 29139809902627) (lf 136352864600136) (lf 29139809902627) (lf 29139809902627)) (lf 48933166964805) (lf 62129454243941) (lf 3408169)) (node (lf 32438613270563) (lf 62128917192721) (lf 62129722662989) (lf 3375457))) (node (node (node (lf 253959) (lf 1597464) (lf 253959) (lf 253959)) (lf 3959840787) (lf 1810525) (lf 13651140118577370775602)) (node (node (lf 12483526811) (lf 12080242740) (lf 12483526811) (lf 12483526811)) (lf 12819325103) (lf 1013430876934635680) (lf 140203706269886)) (node (node (lf 125905424130211) (lf 17046683727) (lf 125905424130211) (lf 125905424130211)) (lf 8560262142083443753096) (lf 66528037642313) (lf 3359035)) (node (lf 59926672416805) (lf 12470404363979179180050) (lf 132507057823949) (lf 3457383)))) (node (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (lf 4228243499) (lf 990910679573217428) (lf 69826572574767)) (node (node (lf 14026940553) (lf 13892812828) (lf 14026940553) (lf 14026940553)) (lf 1564839) (lf 121510733455517) (lf 16712007896)) (node (node (lf 4228112411) (lf 138550948364346) (lf 4228112411) (lf 4228112411)) (lf 55530505183301) (lf 107598382910851810972958756) (lf 3326221)) (node (node (lf 10846892702916925472774) (lf 131956831289446) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 5167947789) (lf 136905372803273) (lf 3539273))) (node (node (node (lf 40134926082057) (lf 3359103) (lf 40134926082057) (lf 40134926082057)) (lf 62125695688745) (lf 66526426865689) (lf 9372022478413690945710)) (node (node (lf 46731190542357) (lf 13892911144) (lf 46731190542357) (lf 46731190542357)) (lf 102816351084699) (lf 9298154428528259072156) (lf 17114816699)) (node (node (lf 2617548835) (lf 16643981379) (lf 2617548835) (lf 2617548835)) (lf 125907840311429) (lf 65427854647335) (lf 3490077)) (node (lf 89464347790445215167578120) (lf 778319) (lf 16846282987) (lf 3391829))) (node (node (node (lf 9887797121270329483268) (lf 15033171975) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16174686381) (lf 6376104027) (lf 1085498367650955440)) (node (node (lf 1677893641) (lf 116559775957036) (lf 1677893641) (lf 1677893641)) (lf 68723570810909) (lf 53332555735073) (lf 2089087)) (node (node (lf 55528894275619) (lf 14228774996) (lf 55528894275619) (lf 55528894275619)) (lf 48933703852041) (lf 66528037642343) (lf 3309867)) (node (lf 102816082665643) (lf 132505178579145) (lf 62129722466349) (lf 3490145))) (node (node (node (lf 1433745) (lf 14227767320) (lf 1433745) (lf 1433745)) (lf 1532083) (lf 68725718605909) (lf 1859795)) (node (node (lf 18143888236565) (lf 125356405981236) (lf 18143888236565) (lf 18143888236565)) (lf 1556656) (lf 6778806307) (lf 3195139)) (node (node (lf 99517413531813) (lf 126458065109076) (lf 99517413531813) (lf 99517413531813)) (lf 876623) (lf 132506789404901) (lf 3309887)) (node (lf 90673421238059478307651620) (lf 1744981) (lf 132507057627309) (lf 3441003))))))
set_option maxRecDepth 524288 in
private def p2446697 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26f44d7870b0d2d26f635989bd13a3274446749bd8d6619f44a38a1911c91c2e38589bc8f4b1e941c049bd8d6623944a38b1f137a2c544724b1f8d6626bc55588ce962b19f41484aab8d662746154888c936f288c59647e7928e26f2387c4fb0a351c2e2aa832111ca1acc4a38979155619f434c8293052210cc05781530fce274436e899308ee2cb43df87c30e161c3c3cb87eb0a4213ec4d2858f0b0e233c4d583d3163e0da23f3c4330642251c2e385fb0a4a26ac3f3870b0f2e11444c983d306d2223450c803f119d2396359894712f22aac35c89210d6a24241378b27135e26dc59d895b167a223415180c5119e1a5c2cd899d064211444c988e50fd61c3c3b787c3051a2cb40b58477162a23b2472c58f134a166c4ce84fb0aaa2394290860704ae054c36e83b3042d2cf63598b270d3226ba59dc6b30d2e16944468b398546233a59bc3210ada149259ac0c91667121c59648e591da05ac2aa88e50a42176427d89ab0b0e2692598c5210ce2102a597c4530d292cb621a8321081d2cae2cd869696530b8c1504b278d662c744844b258d122692591c5850a652c86062840a963f00fc4464b1d8d662c6e153888c80d301a408a4b1984ca198258bc5a30cc126de4bc894705a20b3c45788ed136e2c5630386dc8f4f0694150470587021c143d34b1383361512588c67b065e112c20e4b0f845a05340f74b0d8fc21cca3b6c3390a6908a6114809d01011c363b6876f0e1a1c3c41b87eb16171b3c335851c9613192c1b086150692154a583cae5031207342998535075a00841a14b05831229b2581c57b07a60d9a4e8c6dd0dae1ad44e84b018a0a0d3c2c1854e91cb155428d852509f605ac0b388e50b1e22c257fc58503952bf628e866b0d952aa655486d707562aaa57dc5930d2d1e861e883d7070201743d0882d0e392ba624e8ae895f309fc17582c695ef11ac07c4af584f60a423bec727100a1df2579c56b0baa1a4c578c9c50d952bbe0c481cc95db02840404aeb86761072574c3fb08452b9e28283350b0614d2572c189068214d2571c4cd07fa10c2129c25301012b862f48adf8a0e14c256ec1ab0a9d2b6e33c86f295b318ac5404a938d662a4a56bc26904aa020256ac0a10456020237ec6fd0f420e02569c4fb0a392b461eb864c959f1a8c3654acd84de0b4c14689eb0d952aa636e86d90bd617ec55446eb833606ac4d084fb0d16150a374c6eb0cc61ba2565c6af05652b26334866f0dcd2b1e41b8ac5904a1f02561c25715612b06040873f83be1cfa55fc3350a612af630d8644957719e436d4ab98a1214ca3d1c7a307011cfe17b82c48e271c4c39f4ab793fe0a3255ac28100112ace1a78900956305cc0e44aaf83c60b2a556c2ed01012aae35a8aa98d6e0e4a553ca1b10612a9617a80809547073c0a281d09473121427347f194721fc2550c4fb14f92a7e0f1820e953b096c0c181d0953714142984a998bea14ca54bc4770da92a561d683ab0da92a4e31586f295231c2c547c8210d252a3635185e30d952a2e35486cc8ec7080c3b186ca9513204441c4a8784ae05fc0e84a85866a14d2541c6b315030bcc3794a7f86260c541b94a7d93b2148253dc7eb10221f0a53cc7e1107529de12881a9039d1d0638b87408ec720e440887629387270c3f34a7584a20202539c64d0a4a29c64058a6f906a1f9a536c177001129ae0ba829094d30b8416a891e94cf09f41484a658bfa1b5a1bac37506e60e941a34a6385be12340824a6185be12443674a5f869e153a52ec487086e103a39bc82f0e6d288e2738a230f7d296e12b817f0391296612b826511cd295e30186d694ab060c0e4475d905e1d72529c9d3104124be497800894a319fc20e4a4f904a1fa2526c90b0011292e33e86d6949323fc2ca8902948f099432f469f8b361a7a522c3fd0d09290e3718a1b0fad290613c8290947f14ac1484a3d8d6a28ee2878684947321044044a378c3a185c51ac07d07021c8c41787a29467113434c44118cfe104429a4a31894e107a517c5930d2928b625986d894571acc36b4a29894a107a513c5810d2d1f7e3f087de944b20cc511c8350fb128864f2880a943f191c3718a1d943620223fac8250fe9282e50582909437210441f4a19937a0a4250bc7f5104a211250ac6b90d09284e412882294231fc42a14a0f8a0a16142a64a0d93c2207a505c17d03220022504c4c30dc5281e1fc8684940b12cc36d4a03889a1a6a500c27903560a842a785510a1608d431d44ab87f61a1224dc4ab09360e4a4ffc7170ee527f61fc843093f712443664817902e19da4fcc1530a6527de068829693eb019c10b49f38f261c2603e87090e5527c624684e293df04d404049ed827202024f5c9cb106d27a638987c493cf085c109814703dd279641a883293c71f944f0c8410fe1277e2cb826703a2027c33049dd8b421a5a4edc1050206016407580e90e07000403e86ff105e1c8a380c0010e061c024ecc76f13af20443f549d5893a12bc1c949d3906a1efa4e8c49909520e4a4e7c00107021c0440e87a4939b0e4425f49cb8e1a1db24e4c6a90d95271e1f482670cbd271641989c3906a20824e0c721105a1d9a4dfc2bd042526f60ba8185001126ee2c581ab039d26e6486891712260c84203438f871e00224dbc4a1096a0e4a4dac3d10916139a4d9c3350839) (ReplayFast.packedGroup 6 0xbcc17186c707fe0e0c4e684bb08ee126c4188833106e210441a8825107e20843e08b1b0d461a1c3728b990c2a130c5e889c717da10cc21d843f10f221ac443804d0192186c5e9888497db1a1c34982a710d6221c064856b08122ef444149c782720fa44e384f50aaa10cc3494beb830207225b0cb610d992c165828beb04ae093412e8081054a22fa5f5c13705fa04dc23b82e3054e2fb413786a905a62dec41888410eee0ad415980e703a62fac35481110426083405785c702a62b325f6c2eb10e52fae033887d17a12fa613f86c103ca0b125f2c9c50d912c165f2825d049a1b1c1ff8b0501012f9e436816711052f9617f86c707fe2c145e88135060d2f8e1d383b10cb90986344855f0d25093e130824f01012f862fc853897bf0b7c169889497bb095c1834bdb8802101a5ecc7810fa91d0e03e81330e4220b43a14bd78bf2060c29c4adb8c621bca25fc9c50d99126e23b8b7b0936248416f838b8d461b321c1c383071612fa3bec77d00f91c9e4028726859318ac56d8b9085870b2433e82c297ab10dc21f8880960b0e0c1c584b6868f0c4c1a3490b85de0c0a24dc90b0936225255ac5890c56197a536c125060528464208a1093db03f425f44018ce2100429045bd854e27b42de8ab5111a2c1416e8b6b10f211dc35186cd0d0e20cc41a88210d2615542b2857104ca21dc4428883035626ec0e5801f14d92c961e483c50aa12a465488832956b2c9455a82dd08ee208c41288370d9a1a8c4464ab585ba223455a8b0507c611dc35186cd1062210441f85a304ca197c30a86e517730b8c17f4ab590fa21dc1ff86c7110210dc152869310da155455a82650976020409a8ba1053e0bf25d8cbd105412ad61788a77009a012c0408ab5160306a415045bd854e221c4f682a708ee16f45808b6b887621e2580cb01164b1a1c4464b0185ba17743688833106a2084349857710f11fa6171872b8c2a1b922dec2a70b7a1cac21b88808e570a9c2de888108ee0a9c4f685bd0d8e0ffc39581f117621fa256ec46708ca10c23f4c2a505ba17743688833106a208441b88250fd221b45dc8bbf03562c04441472b86a60b742ee86d1106620d4410880b1062210441f8add0e5610dc349855f11091cae2ee885f12c2264c4c586a30e552b763438b248b7b27b415384d706a611dc16e85dd0da220cc41a880b1062210441f888d109a21ec35182a510da1cac2de88848e571a1c30d855f0dc61b9432286470246024c11e807d0e561e043ea87b509920dec1ec45bd889e21f443b8591069e2b8c5ea8b6b072616f456e4bd587560e9c1b64a098c2a28225e9c591069e0dcc218831b07e210325e8c2f101012f3e0b5816111892f365e6857d0aca231a5e6c8bb0ace254a4f6c9ed17970a9c582c2a510d927b658282a710fa0bcc5e586f50cfa0a840d489ed06012f2e27483051793098c53a4bc78dee1bd41e4867d0b7e0a840d58638978b0a7c0e449cd871227325e1c2f306092c1658282a5054e21b41328bc185e60bfa5d9c6650a392c1636383ff03e22ec45d98477175a10dc15282a705ba221c43685dd0da220cc41b8835104a20843e087e917722efc4418b050aaa1614349868911092efe2b5851d0cca1a4a582c437177a101c18d8b050a712ef633386930abe15dc4428bab10f12ee641b88250f8210dc0a9816b1772220c2aa853906360a2c2074a7984fe0b1a3e2c7c514f21b425ddc6cd0cda101a5dcc837104a1f04419883510421a4c145866708112ede1318080976b178c2ee899697670e141c684b697630ec43078391096d2ebe1e9864c975b0a9c44044c18b2a14c225dc4c1070e12ea577c04b15dd2eae0d58b00975317040f54ba7831214ca5d2c17303c608325d1c1e302a12e861338b9f809a073a5cec26f05a60a325cdc8370d912e6635186e68df720b437d80008f1320743c44b978ad61a4a5cac6930c962e4e411882510191c6e40e871a972318ac2a54b8f8bf61b525c6c25705fd2e2e04d801d00a12e262598b8787f2108a5c2c6a91707123436647ab8f560e025c0c3f916ff112c20f4b7d893a11d25bdc2d315152de614a868308412dde01b815303912dd633786730d9e2dce3f5851c96e329ec28d4b6f8a02140c4e74b6d890a10225b5c34f15c6152c285839296d319b42044b6786421c3a5b2c3d306d12d8e18d85c70a6d2d86563840896bf114434c4b598b42166c5ac89aa96bb1b2c5adca210c992d662ea899c96af0bf45aac25d049a02024e0c249138201f258ec7eb0a352a2609684e694331b243f5ca890fd526f622189bc8e6729e439947358baa1b2a38bc7170e69275622b869888331acc50c89af12f21ad44a3870b130e275433d8b1d08322d4e226841e8833106434c47238e4601f25a8cb4b0a392d3e151888c963b1acc4a389790e16261c50c89af0d6a275433d844d083928663598b1d121222344a38a190552233a50cc67d14312d3627d8540969727641464b4985c60c125a3c0d105252d1607d81148d2b163434a4b438b4a2cba472c1ab05411c2e472867d0d661c2c467894714312aae34989c315a51c2e359870b12b62aac59d89ae968300a406b4b3f87520e9c36e4b3d85c60c0259dc4530d311d664128758964f19f458fc1870521282e2bf85328e171acc385899d11ca251c33e8a0a937b0f4c273470b8d66)) (q (ReplayFast.packedGroup 6 0x1a6434b82cf02c211442298555110221e461f8883064229cc4438587110a13ec29087e50fde2fbc4ff828d019221ac59e8c1694e7090c2ec83d314e530fe34b8555175221bc2c98a27110e221412183d3187e2234385c70b05e61b5437983050bde08ac31c4c3f8d5e186c3258c3d9012286c61dcb3d185d30e61908520947f21c434b8a3f110e1b7461bc653060d30ce1ea83cd184928fe34c845310f2114444086970aaa09e41e98c371866220c51f86dc986b204c3ef84e6986730cc61a864d14e22cda61bc243041621ba61ac153052130ce2e386dc986318643c34c2f8d16186c3724c2d8f322032615c57506422cc2606c0af017e22b46068117004a0a62614c5df18492df60028b7c984f17f436e4947800a251a5ecc97318122f62612c4c5098e28d2611c1d70a06050a120c24100ae080a56ac95f18122b52610c8dd11ce17ec600c0051801307e1fa8408983b23e436e86d90bd617ec35b8c1b800e00143ff4c1991f21b7436c8c090be6181c35b80070ffd082e36e86d90cfa0c1c1058290982f1b6435082b501ce044c08a802301b52ea643e8ba8982b03344004c138bb22cda608c58d165d303e13e817905213036149827d101d1cc63cd8730975330245d44c0b87a228d25fac57517e9302636c86dd0d6a1adc3038004980f161c34b4c01800e1f225ffc34f0a9619fc2184bd98db21b7435a86b70c0e251a5dec45312b12ea636c86dd0d6a1adc3038ba1800e20125bec00714992dbe00387fa960b00fc2218b0295ab1b6436e86b50d6e181c566c007125d251e00388008e07075438149458646103a4a0c2430c9924f61de89f3069924e6318854a926f22f445b87029267019c106492b83c62c1400349299022111440249258d8611d2479c8f31102111c4a748f3888a110443c48d78a0e1a1245cc2830719226607a86c315f109c613882730e0121de42b883304260ebc211485787620eb4211484184fe20d617c86bf058920be46285d5119120b614182ca904b19ec210481d8d06108a40dc3130845065e109820d0bda17e40038005032d20663548acc87271adc56a4351878a0d421a6c3bd06990d2e1de834a869b0c341a6434b861a0d2a003c007072500160028392801324f4004481192660022407c9450011201643b80089003250400447ff91e600223fec93900111fee44c80088fef24dc00447e1928e00223e9c8b900111f2646b80088f77249400447b9925600223d9c92900111e0642b8008871b0e340044315862a0022184c30900110c5e18b8008870b0e1400443138626002218cc319001100063c080008ed31e043b447618f021d823a7c7810e9d1d263c087488e3f1e0438f43818fa60e0203ec7d300f91cf63e9873c8f231f4c3c847a3900a1eca1fbc81d07ed1dd640e87748ea720743a9478f903a1e3a3c3c82f0f451bfe41786fe8f0720bc3c34715905a1c5200cc78300311d6e3c1875a8ecb1e0c3b240ad904a02b23ccc8250f311ea641a87a88e5320d439447078fc21c1a3cec7e10f391cb6408872c874720441d147b79022203a3d6c8110fed1e6e408879a8e9721043a544639082118a0a1c841028519de40d86768f53206433b45b38ffe16ca3a5c7fb0b651cb640085b28e531ff42d944638f92118a1fbc7b707ed1c963dd83f68e431ee41fb43a38f5a0e8a1c0c7a90701050e3a58142815b1cb4056407d8e5201f238ac72100f91c46392807c80331c5400c47078e220062000c7070001276e16a89da8f430eec3d04b07800a2c1a560c27f15812aa61888b6e94ff0c4c554437594fe0dd258dc5a317412b561fd8b7c953b1564569473f84fe1cfa41fc5971539068601981a0833f00cc0cf43f7861e0fda1edc3bb07b50cb6185832c8c4b0f0431244cb877e132a264c3bf09910cae185832a808b00c402240438062010a020c03100810d3601a834c869700d41a543d987760f623bbc2f917fd1dce1e48ad48d1f0f1c576434386260d0a1f6c3c307d90fbe1e183ee87d70f0c1f54639879218e226ac3c709a90d1618983448c6f0f2431b463b879218ea31ec3c90c79144618c85108c7f0f2431f4351862a0d4228bc23117510af60868af6828307c415e8c0117be0a9c28b84370d1e21ac439849101922f0c1378b7b163620c441e88410f061ddc41f8773173a2d2435482b3056a2e6437285b10282088407480ed077e076c2648bd90ec1208e30d87c189f6150a28bc2a717be300c24880c90f7e208c3498555179621cc5bd883d106e1e0c41287730f822e74204840f02a6145c18d8883177a2f8444348238cc6199c5b047bf904620844128835106e1efc602cb690d99300e153886a98030bac17e4bf9869e152a393c72700f90af61c183ff050a0a9c17e887d057a2fe25ffc6bf0df11df63be82e897f30bc45e88067022a045c06d80fb000600a41c88bf897fb04545fdc47101f51bfe37f800097f307bc1064bf7808e072215ec2bd15592fd6190836497e715cc2bc899697e3209c4eb85248ef31e0c3bc4bef90821dda15ec067057a045c01480da97db0ea405348179082205a5e9c1e305892c1636082c48b7b286c40f42bd822a0af410643838b7a0e0c24d49cd898610c224dc2a710dd0e0e1ff86c7160a0e0c5aa849a938f11a423286f490670ec41d982128937126c17f44bb8cfa0a8224dcbcb05d6) (ReplayFast.packedGroup 6 0x10e41eb81311471049e0748127020530ee21e83d3025a28e251bc64d0c8e0f5c1e88a3696070f4c2bd86c9106e20e441d87990f6e1f7c581864d0c8a138411f82470c3630ea682c48507a61b241b48799106d340e520818b02f20022680c43916d933f641b8ac5081d32a66548579055221f467e4cf9906e2b142034ca999f232a24fac25d13e933fe1fa840a99f713f46264cf999f20aa46604cf980d20aa443f887d19f210cc21d8bd509ee21e41f2808104f22f441508227060933e643e8cfb19f233f6667888699f321f43548cfd0bba33e267ec6cb106e284c3498687190a223267dc87d05ae33e662f886e99ef033449747a984ea13fc3d44cf584ee0fd43d449fb8d520b644fd4cc789fa146a4b4c3c1077a13e42828cc712d133ce3d284ff0e0133c63d2878f069533be28681b10a99200e441886f0bcf063414842b994de274c19481691661047e2f38381100503c615c82b3023e03c2676c3f3080d33ae223894c99d3228c066881099cf00fc1b34ce58bb61b22671c27919c30a4466fc191031a05f43e44cdd87760efc2704cdb861e0c2c2034cd987760f043224cad89fe32b259ec965126a218451a406980d22d1445a88cd167a334c36c86dd11921ad435b856b0e1618044624cd782fa1f4a66acc610d6e18043854b3d918221b421f88cd0db2334c20c88c90d0e2cf43494cd38db21b742fd85eb0d6e1c2a59ec81f1436317435788270f6e22dc42888bd0db21b7435a86b70b8e1c2c1ca8b3f0c0e22c459e86e70dca130c30c84f3118613146128c6b048a30c2668c6170a81333e56b8306999b142418c4ccb8a1214da5a2c069168a3326154888a998f1a242a04abb98e22aec2eb8786998b09e417982a09987175c2e485190f5600041fa80b508153286154887e959b257c5664b4580d2328443e82a510e20c1c180827919322f4436c829101321adc0148b4497431adc35a887d000a2e82660cbcb10e132fe2fa86d4996f32ec65b4cbd8bfa181c65c4cbb8bea180465cc96f000e00140044cb7932e259c2fd8007000a1fda65ac9030bea23fa659c19b0a8532c635a86b7183532be46886070be6306a656c1590a3932ae0668a4c99530aa44394ca781fa035a5d0c87d0d6a1adc5d04ca5825e139a651c13309cd30c63268c3107ae1c8a650c2a900d1327e35b80fa993b11e42714c9b80da1f8264cc2790525325e1dd83c10c950e661cc8397081d325618b83190d09324e1dd83bf09c91f361e8848309c1124e38287cd0925322e64584c8992303f4647c27905262d041484c8d861e0c2c2054c8b87e6117c2044c8987e611e426284628237046c08e86e6990f0f041df86e298ff0c3c188881698d71abc2638c6a98f7056427f8401102d30c6326864707a230c262ec6af05ca187c3724abb98e21494193878684172aec29b406980d2233410588ca80ab04142078055063600ba385c8bf0e15314e0c5829889bf1a5c2c982790dba290436c82930bfa17ac2fd86b70052001c0ca420b916a137c10588b29877131c49e4bcf8bae1e9226fc8c109be21b2385c005000e1f4a26fc26f018a22fc34b855509be317c458870b11922bec2cf8587118a2f3c45d88c715430c84550828c8e171a643858451118530361908c5305191c2e63f826f0d2e1a6426f88bf18be22c422988bb07a619042aa80c5181a202440a8a1b13fe0a345e78a27118e30ec38588ce98771abc61d4c0d8c9a192c2e385d90daa231420c8a270c36231a26fc8bf059e0c1c5aa88b080d301a44c2888b135a31744d482a3120e303434b8afb0d3215542cf8587133610cc4ac89a318fa0c8401f84fb0a421fbc3f687170f3a27a41b4840f08a2264426f80e4965f167c5974c5d98f6261462e888a990b0bcc1804c7f84720c1a62ecc0d0d321a5c62e8c7f133530d6096848707a630d262ecc7d18ba11444c84c8385c61b9262ec4330aaa114c62e4c8191d629040c58179101d31764ac803f06420f4c1b4879713a629bc62e4c7f948206440be880e98fb054c5204c7b91160a8c48341618af62eba034c161111201a463cc2a3120931de2618c758c361a2c3714c7381b6045a638c5c909fa1472637c3f308f21022636c6190b92191a635c2e70dcd130619884c098d325cc36e86d90bd617ec35b894680d31b6435a89730d6e251c13c8293052200a40344c6789a61bc2034c06901ad319619885830a6101a613c8973182a05141508bd101f601a250fc5630c36287a035c06b13cd318e50e864698c31ad42f786da983306440be880082c3058443f820b054623ea566c005159905860b082a31831317e5aa830698bb10f46154c5b88a625525b7c00516dd314e3b889e9164130a62e68c28983330641058c1d120530de537879684171a5c10586dd186e314a62cc7ef0a41306662c8c190d2e155434c88d10dba1b6435b8c4f11fe058c228845311fa23d41908a7298b319041058c5298af00fc1e984e70fc6315638b80e498a71a5c13c86dd0db2290414986b50d6e14ac014860d076a2d165a280d698a3114c4864c4f8c0217bc60dc8f9183531360b1851c989729c43234c4989aa10c261acc350c95311e3ef8812988b10e405f84870811310e28285810a6531063578c2e987f16645974a3f8a96153c119863a82c321cc0b08a3e982f02e406589ce82c309bc1428ba910de))) (q (q (ReplayFast.packedGroup 6 0xb5415a4df3800a03526f8cb690d9137be20586710a35330e28c8cc307e6102a6f6c47d098a138a6f5c3d309c133ce27e8cf29bd3186c2a14de789be24746f2c2a710e52dce5b98a8c9bc711f426284e0952718a4540408f95262b5c04747858df61e1419549c3938614726f0c63505ea1bca6efc21d0432150a6eec15f0e01376e2bf8a9a9bb3059c2924dd7896a2e3a2f6c217041a17b40f74dd58c4e142c5fc4dd384ca072a6e8c6270a16153255ac34f0aa1023e55a83e715490236046808f0c99373e179877386021dcc17f49b788ca271c4db86f09b9b0f2c32f4b5387f22d4a6e3c26304a2099455283010d1e1bd437b86bb1aea18e26e0c5cb184935763f58ace9ab310e424284e282b3173c0ac89ce98c7318c3724d478baa351a6a4c0b501861bfa616c64d185a0da2628cc2f0c36318a61bca1b185d26e628d8c3706c1246635186c914422af2469c5810d35137e4398dc1137223bc4698afb122e1a5c2c3891909f6167c48685550d32137c48f844d12260c846ac8485165a1f0c4eb8d48923702bc6b448d38d32314448d8d5d122e234c4dc88ef0d32326452080af02a628cc4898321166e29ec6e34d5d937223bc6ae89b9148223ba6e0cb5f1229234e4dc88d311dd36fe1218b5a95a717540b38ad2937326e451989129b3704d45e88d9a937326e448b8b2b1b7d2d6e5ad86d093731a6462884df123e370448d85d50d3210cc190845110e6245406289b90cda344a4dcc3210ada0d4c2ea851307fe12144dc87c3158a275c41b851b1b9719ac3644dc190e6370434b4dc985fe04d45e84dc78866137c48f840f090a371a6e0c5a11b81371e22889149b8b0bcc6e1c42b0de9370615188b49b7f22d415188729b7b158c30e864a9b77169422c869a9b73187c30c8a349b6f286c5cc4a25944a1b326dac01d005207326d9c021005a07326d8c59b0306072a69ec3d30ac22af24f8c12d13e1234e26f891f0b8e17742ea88d31a7a245a686cd0d06d134be1e984850d461b2441b883910762b143db87df0c8a341c273861f0c3203740958d2e9a0b1754190856d1a26037c6824daf94361b8a6d6c59b04ae060c0e889f50a7200840284dab944a1b426d4c6c9144a13826d3c5570d16186c5a648238aae208a6d2c6650cd62f965f286929b471fac3684da186de0c6c28d4d9f8c3634e26cec4850da119de33b881713fe1ef4418828d081a14643674d9b96aa0bfa6ccc3d309c9365e26184e49af305fc1484c43988635e4298405d8e2a1c7402e4d95885a153a6c4c6ab1b11364e1b085411b2327843ca4d8f8f1e2f3e2e48bce9b1b0fe420e4d8b87a613ec2eb831f157a29c428d4d898d5a28d26c3cc25127a361618f83609b07210c424884714de1e743db852106d2192c0a98037047207226c0c50b0d0935fe24e841e9afb1ab43714c0b87ae302a6bdc6710a45305e23c8483182d35e601683429aef05fc5204d758b1e1a5a6b9c3d30af6192a655c5d90c8d2df635b849d0db11a5622c86948fe31fc42a049b785ea18e226fc8731466244c26f85c7136e22d415188ef148232645be8b4089bf1a64229890d1466244c34b84df122e166c45a82a311de32ac68d44df8d3210cc4db83210d2e15545af8915122222d4151803f11de356452081530a4a352c3f684770f3a137c1b483d312352df648886dd0dae128425a8b7c936f356434b859b122e16944868b5f122a110c2d0891b07a624446b88895025a121c4db4d719ae229d65e88a7505fd35c609a8263060d356605780c5193223ba655ca411ab205f46554b7d8d6a2df26b7c341005214e2526c0d3149935b622589b29ad700ac18c4a7f8bea1b5c53f86790a6135666ac82929ad3054c6884d67830a05d45264d658f361f726b1c17b031e0e3a6a8c29516f209f46a84d618a0a153a6afc683083d35760c8817d1499356e35a86849ab30a640a481911499355e0c382989aab112c2104d538b2e2a626a8c3410625353e0c385349a9b11344fe4d4b864215d45968a7b0a492f4e1418bd284a7099c1294d479896146a62bc2790541268e5af89a30d3127ce4f9834a977b150c3388c44934726444d18487025a02fc62b8bbd1199315e4d484390b4a166c4ac899b07a6288c6a34bbd9346121c09680bf177a26a421c8c569347121c05f855513ba161c2cf8593119a268c4ac899b09f62cb419087c30546275c4838d4998fa14826a3cb2d1779351620e841f1a8700ac1a24cfb8ba233ea6a0c28106251c6619587830e3134fe19a85350cfe108269ec5e7031a0a64340827d0a6e00ac5264b038d4612145814d3b8dc628743224d39959e34de51086469a6b34ac2f18d3393ae20e43654d318d9628843224d2f886a103c637831d146931ee21a84850d9a20dc5278ac510620c842ba8b2d1a5233e420385e10b9e19d433383f508021eac63d8169000133f605f849119fa27ea696c25f060d34ae2f18c4c9a530c842ba8d278a3619c42034d2584f22384520829302f233a267cc3f308fe33e43664d238bba090c5ae4d21847e317450e864a9487290c2704d1f85260a6413e818d03221f2268ecb5f1315346e5208c990322035a68ccb5f11c1345e45380cd0ff9345606687ba9a2710e42428cfd0d91344613c82949a1f0eec1de8c97185a0d9a686c79b0f85342e4fd8a251875342613e88009a0f) (ReplayFast.packedGroup 6 0x72a4cacd7512a60d4c26b86df1d2e25fc7588b2b13293ac64b583d30886288c6b888a69d5f17644f18a7115793ab630d86a30baa2af4698880b050e29bc7114a25891a0b7c51284e69887280c21685050a9628fc1c485b518853aae2aa86969d4f01fc0288a769d430204750818906313a8674c8318839b382c02881cc9a43348447f8953160622cc47c83d308860d4c26b86df1d2e23ec5118dc19ae2224a17bc27f03520bdc1504d2196062cac4594c3780420742581cb030d2d30b606787fe960730dc5818d210d312c0e61b82a312a600fc22185810d3224045818c2d1b8209fc26f4b03848e08fc5814d6b883a35ac20f4b038d46215447888f707a61a2c30d8a3311f612145818a430b96176c6124dc1986e0a8c4a9857b07a6110c61684df05d60a840cd8d210b022404345861b1ae620244058813146627844e987df11f6150c51c867101ba2db2690c2a312a623fc6828e9e985b15ec01f84431a42240451388ff0baa30b2690c85511e223dc2bd803f07a6110c345861b1ae63484404880d102628cc50d87990fbe23ec73e8369063a341c6e08b02986f0a8c4a9857b007e06dc1e984430c82241c34c8c371202289c47f8ea70cfa1ad465886b91d423aac15081b31d5a181c17f8301014209aa756c4431d4a224c5118e9e9d5723e41788bd1185a171c2ec88d116aa01aa750c8f90472090c75088d105e22f44303806a9d4f0a8c4a98907186e240451388ff0d3223e42bd803f07a6110c74e8c2d0486234462f86d90dae366c1d885f31126306c511849d11f530b61e98ea718593aa6406879906d23a9e1908e9f889a23ea61bc57b036e0d4c320853b0d16186c2d48a3311f630dc350866b0d5e3a7c26f880905d609fc4f08ea399660a8261bc61b0af60f4c2218ea30d6e32c46278ea5112604b42438c3509ce3a843eb82e3186d3a9625a86dc9d47186c2bd84431d3e202450d8c2f05c63a8461a88930db21b5c2508c4e9d4308e417f4e9f8af60f4c3228e9d8b8e1b5a4a9c95316762d4267ac2a10d0610c25a8c8bb054623d24a9c4d70dbe2d0c47a89531d2e25324f1c16b0bb238824a9c94b1ae2226c34b859b12a2163c4a984fb0c361a2c34c84330aaa248c42c8949018a121c67a8b8d16a223640cd816b0bb2385c4f1851c96a31a5c2cd89510b1e254c27d8555054209b413f84df171a2364167816b0bb22d4267ac4fb0d160b8c17584df0d5e3104421884713a629bc67a87ad081e31bc6d3832906961e3437f815f15753a6e0408e9984c6011c0e84e9794060fe4226859b0b1e0d4474acd4d18920e1c2328b531a861072749c1311b71387e24286a307a6110c345861b0ac230bc48c8a431086212442385cb0bb6274c4f287df0f5a1edc70f8d070c9619c46ef8c249d23310426f4e419882360e27d88471b061eb47204d0588861a8c6824a23825a121c5118e8f817e2cca6c7c32107a615b43cc8ac5149e0da41b080df061a0ef41a68def18de363a746c48709cd2a9e5538c409d1729ec59b4e898a1a069c2a64e8783b21d2a742c18510213a0e2ad84fb18710f561ea84e49d0300b440e4e7f863e0c944e74d0d8642038c06e8d0c9cfb1a8c3714bc793ba2f1a73dc8a5019a1fda2d9c61703b216ca73cc30705fe0bd44f74e7786420f4c686cd0d165939d601081c89ce705d40c2880e9ce319045e34e578bb205ac5a58e209b87268c4c24bc785e61a645e382f31cae19f46e14bc7978e39be21586989cdb1b3c41b8ac5149e349a735c2dd02d60a32145c56d06422b145278def05162cda734c0d310091fc63f886449ccf28cc43f4e659cc61a0c14a4e6382ea061418b4bbb93a627945dd4e618962127c0024e5f8842107c18d84771b46146a72ec421083e0eac1a24e5b87a6110c6d54e5982ea06140044dab825a12346d584e69caf06a417d82a09cab17546998e229ca7072c00f81ce9ca30964023818103a1393e14087a69c9b14e433c86810296062464a4e4b887209bc7094e499c92241c16788ea9c930b4c16b88d09c8f098c5e84e13818a12147094e458542073c721c04d17a138ae70281cc976f09fc17582a103522edc7154e418336385a71fc5d5090a191c51086c894130d3c5fc8a090861387e35184851c3d38f6025818903a138ee14c8e3982ea06144024e3785c22282535c27d14d538d60668e2e9c67175469c47c5817e12443e284089c6302fc2488b609c5f061414c4a99830e2a62716c3ad068d1dfe2ea8e230fda293c4f488371be11cf62ea8d5d1c4509ce30d868b0d4604b424682df0d9a20c441e8a1b13fe1d0461786e3051a040c10d8123098a09cc07982e90e7a1dfa715c9ef05f9384e709828c9c530d3c1b94e2787961382712c2eb05fd388e2ea8e2189f6155c28e4e1f96da0a2436648238d16208a70cc68b1c31387609280e48e671ccc0724e1b8b6a18fa70cc61b1062278470bc4fb0aae150a70ac04d03a128a62248a288a9315241a84e138ee2272c4f488371809384614083149c1f2204706c2a31185382e0e5809d0399382607c82ca9c0f032405e887e97071a8c5c14e058a0a06240bb83150a9d2dbe4ce895b130e2cd4484489f913e2dba701c58f0d3538061fc8449094a35126ffc9730bde18044a34dfd92e617ec2f58946956b164455a4dfb8c0628aa6fcc6bd148937de0be8a669beb)) (q (ReplayFast.packedGroup 6 0x25fe30a861b120206ac2c8854c867b0a847238e448417279436440df920a111419e8893025a082c48289f911fe037c4bf49f98b3a0cd47268abe81bf11dc06f49958b3a14c24bfc6870ad61a4c40f882913c21f7c27184c3089627f41a4834f1b4e24024a9c5d9047a191a49ac3350b3a2b7a105c9050d0e241c351848d04160b8416c88d111de234e12b8e2484172bcc10586cc867b23e46b8420b91fe20dc2ce8335142614c413085051201037e36d8b111961019610c8905088a23e425582e90c820d4c06f88fb00ca0494095812d01c604c4449833d0a762edc46985c7126a12cc10586db11fe169c35a8cb10bb23a9c468825700de279a49ac9070bba2f74468420b89661b6c658833b1712082c06781770ffd234e482857707a62af44068a1304c10cf647c8855176e23bc2bb83d30d0e1a4c40f882914361e7462e893d06cd0196482857707a61a1c22288f900ca241c34988290fbe139c2468dc080cb241422280650aee0f4c343833d0b8e1a4c41487df09ce136e23b86dc867b15dc343844510aa23c447b833d06921a4c1e98829104e1e743ef87b706ce0d8427384e50c8a00f41ce84c5098e36e219ec901035615dc1e9868711f2215447888f70ef623fc3498829104e1e743ef87b709ca191426386150c32187c2a98d870d02020c5d84065920a15dc1e9806504c109ce1a085370416141c24e84af0009019630d881f1052209c50d87df0f6e139c55e864b0b8e08e423b84d704e6224c24689070db61a846588c2f05c6393c17e87ff02760cf403280a3076d09ce47c8bb711de2ee462040df843224142bb83d306a61a1c22284ab05d2135c1ff845d0d262084414882713a629bc3ce87df0f6e037c29d8abd06a2171c1398a3909ce13944838477098610c433d86da84e70f4c10c8905088a15dc3438693104e1edc25582e91042274c53788290f3a1f7c06f861b0c9608e440f8a1b11f204940968893176e23bc5a48c4081bf24040d583d311e223dc26d8349069a1e343bd88ff064209cc1b4848308f2037c3c385c91bdd1dee2c28d6089b70d9c1b08037064223fc2c28e2a89570aa463c42e991960a9c45942198c821b7c4a983531606348410c84db1d560ba446385811886234a174c4db06a6135c36f853b06a20ba4460844d06b30fe46a6835908ca3122174c0c505d10d66501844d07f23534624841d08de14a41a08d4109550ba630d868b09b60d6446686a3117e22dc42888bd07a6110c2428e1f1a5e290c2e585dd0bb6131426388b10f0e1dec174893509cd0ba63eb87d90fba27844e989e50f6e10245bd864b0ce2377c174493585c604945ab43598d2e16044638a33118203141ac86dd19aa1b621acc3d3088611dc1ac84e7025a223c25a84a10e16218635a85ef0dad0d6630d868b07a6110c3eb87e30fb21f744f08a1b0e2e274c3db840f0812192c3368671047230bc2a082e306b21cc670e830489b70d4c32084db0a7616a434b44db918a28cc2b688bf07a6110c4608d05144623344478d8f0fb6203413984770dba1b642e386b90c9a01a411c8dc884e7110c68684e6843326541398d2112a60d4c26b86df14222cac74b85610a760f4c2218353043225f443089f906a23abc09688df12fe2e343eb82e305d6286c74842198066158430d868b07a6110c0628ad5191a2ddc27d8d8b064224d45968d830816364c55e864b0cda0ef42e482190dc6309426d803d06d21cc40724b77818a158430d868b07a6110c4b38c370ce235c4452812d090e139c20787d70fc6278438b854106b2039256ac5610c360f4c22187c3158a1e6c4eb87b70fb6192c11c8ad512ce2ddc0968bbc96ef259c273848717792b5627d832106d22ddc2904935901620344e98a6f0f3224d41454a9789b60392508c9531a422a5c595856107a6110c1a98ad512ce2f245084ad58a760d4c1a8856107a63ab456a4a1189ae1b7c74b89670c361a2c4be8c370cda19c42a187f5108a1b941718305024a28445de4c3792ce31145decd7111492a5e4a985610c361a2c13983d308860d4c26b86df0f7a1f0c56289e114361edc3ed8e170a862af432584f90cd6171c11c86e505c6393c150867d1d2e2ef44be8305024a28e42738a9713352ef62cd8b07062614c2508c487188a139c3388a110fad09ce5958953132a158430d868b03360f4c221835309ae1b7c13989671ae23a5c452897d025a121c27387d70fb227844e98bbc84e7265413981ab12a60d4c1a8819b1a422b562b683d308860d4c26b86df0d16186c7578e170fe61fe44f089d314de1e743ef8809157a24d44bf812d1d2e27e64af8d71114125fe1e984e71b3211dc2618d4d130a2b5446f493589f615b40628321191a364c1b48b31006a0ef401c815f1985249e728808090c30f4c4bf897d0ac23ab2139c2731a42254c1a981a503520f4c22184d70dbe3aac4ca8e971d5a25f44b3893510c2259469785c70bba238c12b87f710b7060404083b980c6085a139cd2112a60694221859b1d56265450182730772216c493895f1a5e1ee42e385dd0312237429c8257186d09ce30d859b14061a8c0d281a907a6110c74d827304de0b4c69885c7125e166c7098ea113f109ce30d859b03523a6c50181a50886137c5db87fb125e0c4c18c80bd186a14d40a982729d37062474d4ea794ee06a41288ea7003e) (ReplayFast.packedGroup 6 0x200409680bd0016062474c82af0aaa255c22183d3015a074c4d686a31449074e35c82c715ee1b6a056c3d30c361a2c4b888650b8e2af4404880d102627843ef85431b3237b44da84e70ce619c42618aa9091a121c05689ad1306039c1c98dfe812b1e444004047808e1abc10c8065054e12ac174813f1332190436f828b13420254345861b18ea066c0d481a51092211c3ce87df0f5a1edc0e982af12ae110c1e985611b322af42a180e30b8e13e41b4831b0a6d0abe4b9859d01020a761318e14808f019410c82a709560ba409f89990c821b7c1458095034a011c0e9c1891001011e10c84ab05d20194153813f13321b7c320828b012a06a44b98081043212ac1748065054e04fc4cc86df0c820a2c04a81a50336268430d868b098e25c4432893f0106098c02381d10aaa16744ab83d303a613e42a189e10fea20244228abd0c96317438a8767185209220e9c6df04320194153897309560ba409f899904c619041458095034a011c0e8859d1002002c14e895707a61554041819b1342186c34584c704de1abc4b88865127e074c1fc83410d0a14dc2e385b9157a202440689e11436150c6178c5d0ce214042818723184a1bfc1ca80b3015a251c15786b71421074e10c84ab05d2135c03282a7027e266436f8641051602540d284c304c6011c0e8859d0a9220044ab83d30886155404181a913421a2c4b9897110ca24fc4c1845d08620fc41fe81d30a6e0c6c013833f16420fac4a387bd158a029c2d78a1b0fb604944f78c5d09ce22ac2458c2483a7110c4b88865127e171c6ff8d2f1359011e0238800812b268413789730dd60a0472781770a120b8c5e881511882098c0e9884b03921de404a8acb05a60b3c4d688e90c06085a375c9731002062453a851f84c62fda145c9730356141426c858513f23a9c2a688011c0a18ec6d985b50a7104fe153897110ca24fc09f835307a615b414586eb0a7606ac288891d0a3e23a412b88d28a3f17640b584c7098a15b41e9844304de0b3c4f98a450c8a193430f82451b0e30943cb879f063e29bc27f851e948b205440589ff14de0a3428e8525016613fc73f49f38d5e176430c84fd18e207643a587e48f3f17640b5856d0f3e1e5c4ff8a6f051a31c429280b31cfd234e1a983d30ada1bac0d5897311a620047278ac317a2249e04d830691a706ac2b683d3088625cc0c0828703922f4404080370042007400d82a10d021a0c5228553069210b41b384210f3e260c38b80c5152e39da375c51312e619044d085a71d5e3a9c474825701be06944938800851704fc14582a7088621243ef8d99025a22ac4b98d708577033c400428b827e15b41e98443054e25cc14588e904ae234c48e86af04de31d44d081ab0dd60b8c5e8829b0dd2185414388010a1a05cc561855302a200dc04a809b0692074c1b387950f322fbc3ed8acb0576138416880e708ee045445546eb91a624743578c75134206ac12b856d07a6110c4b982a11c9e1a0434188010302072401b80470042007400d86eb0cce02044f98553148b08c41064a119a6226b24f9c349085a0d9c21087971306274c42dc0c50f9b0c8420546eb8d5e31d44d083d3088625c4432893f0dc631ac30a8553069210b41b384210f2e1e644c189d30fb603143e68c6f1d263662145c13f0ada0f4c1538eaf134206ac145891d0a230bac3aa428b8bb205ac2b683d308861abc13782cf0516366406e8511051a0b8c3b786e713ae2eca145c2cf04de17640b5856d054e1f8c3ec87db13fe29bc4f2828b051a14945468983015e02f418d89ad171222aa288c26f024a0374146876f0f6e0bf411c864c867b11dc270428783022fda09fc2a712ae0a1c19e89a10d16186c2ab885b0fca278c47489a10d16144c4b9813f034a1bac3fa88450dc61ba435086af05c6247413f8af917d22edc2888a4501f1216e4f08a1b0dd61b8c37486af05c624743aac27f05410cf64b984d8850f255c4b9897110ca131c3aa8287027e23a419e89a109b32f244bf433d8c36155c4f18eaf0fca293c1eb89e1101a369c4a989f2850f144c4b9819b035606944d0868b0c36155c70b87f313c229bc4f288091c42278c322828711d2136436889ad10020cf42f98607128e144435b83fd053a1a123aac95712e6171c2ec88e9027e0694400833d8352095c42d413f84ae25cc09f880100962faa09fce4f1c862b0a06fce53039605cc4004065843212ac174890511ee23c447c84450d0e019447a833d027e171c06f88fb142223fc2b585d90bae172434988d1103e208412b89e11436274c56f8ad51b4e1d524bfc1ab0b2225fc52f4adf91f21b8c37486a10cda1abc1718c4511de0bf4449873f13dd2b562628cf0942324142e3833d0d0e11142ce8bab1202157c50882610336069440f89e10a8613e45d387fe827f23d419e89050d0e111442a88f111ee04fc47f8bab1202157c130881f104e278450d87b714221914323819b07a20f5c2a1866b0a021b8c372821b184928463c8859d11f21ffc4fcce4f02ee382c5e847918b3a2bba09fc8f5067a1a1c47c856b0d26209c3db8647047204fc3aac901035616447228e5305021ffa09fc56b0d0e1a4c41387b70c8e2084537881f13c213ec70b8541153a377c09f819f0eaa1e441a5497f8d0206ac2c88e44867b23e430d897f12021a040d585910679)))) (q (q (q (ReplayFast.packedGroup 6 0x2d7c4af8b2b0d2e252c4b1887d0872259c2aa83d3038a0b8c5c688dd155e3abc47c41c5838a24441e188bf0a7a35d44b5861b078a0f1c6a68b5f12be258c19083d31c81071629e851105d61a5c0e282fe8e5b18643964ba587ae3292592c02d06892abe5d2853c800302cc06080009397095c0a049798baa15ac611491987a61584242891892df25bc4b548bf8a7a0f0c73889788a7b14f445f496f8a7a22fc0d5858f164914f629e89ca9257177436541d383a60b1a3dcc17d03220c5a397c1450a2114f629e8d048ca70c842ea84070a7f2b1c364453d989623e41e183c5078e1a646a6845312be252c29e8967186623743dc8a408a7b1cbc64c43c989fe050a1e1c92b1a0a25bc49583c90786194c32b85a1117e35844b3865d04be23740b1858712d613ec2cf894b047215541e283c710fa110c01f8d4d12be0c84151852111f21f943f787ed14361d6c3ce81bf06ca066c29f853d155e09e428889790542244417186af0dc93586495865312de0f0c1e485930cad2fae0c08bea98e70604011821697e705fc14c4bab81a23262557c3c707922fca329c653125725cc4958aae8e5f29046fb8baa8ca725bc3298afb12cd194e55785c712de1a5c32985870b3e25ac4a5872f18e5348621486848e5f1a6421983c5078e0c1c43e8125007e353409f895f0e5e29bc5054d0596be258a50cca1914151ee60c581790f7131ce47c8c4b854621f25f9c2f30ded2abe55788be97a7165c0c38dd2955f2abc4b74bab80521ee2557c3c30792291c2d08973155e23e45d2c27914d60a440c287b8955f0a9c43e49cb92e624ae154887c8c7b08d431e48778bb2278c2ab8c4a90830bdc0404637966e15b4527880d07a61912127c58d17f1036e06d824e896f23245f989a685db2e4c323424f83c6210468282ed049e0e2431b84b68f431e8471045ff92fa0314441424f849e17fc10944b785d6078c6828b55041a05e40a282ed106621dc001823713de31ca176c003155e0bac49541af815e2f720b9c76f1396275c41b8afc81b721dc68281e300062abc5aa820d02f205cc175892b01b620cc08b419782e6000c55781e316aa3414106817910ee2e943638c73106612da0b9c003155e078c5aa81731a0a08340bc81971a4221dc0d78283106a2e9409b89ef05da08dc5e9892b0c2a1a841ca8d871756383c47e4bab9756233c668c04710d92eae10681530426171c5d5884d1106223443f88750ade121471f86c9106220dc50d8a4f18e2358411f86650dc52eae151806580ca24225d2c003155e334467c81e31a0a2d541068179120e2e945d549cd93c2286c6d38c7506922732115c22b0c7533460f18d0519a1361e48188c91b070a8c4434d6b854622025abc0c5111105ce0d3817290ef2d540018aaf05d624ac0f182c317a619ec5ab88769ac3084c10685c702a614725abc10716ad34be4cc89a70baa26b2690c17b19ee0852686c641198615b44624cf78be233da682c003155e01bc03380070d822b0267cc6070be6001a0cbc2130bfe065a67bc605000d33c6360868499ab240c617890099a32d541094cc3998615bc2bd89509987265c2ba8954997b17542924933865e12c420e41af828a05340d78933010132ee19b80cf08413226016831298f31acc632c6d707621b62621c27b05252abe07a86c311722aba15cc0c3057130de05a8c1e847f091c11f8aee986b0bb416147a18c36312a100c7a1040130ce1908a729853197c1d48658984b15643494c23890a10dc5f2482d83d220b2610c57118170c8421d8dee980312142074bf784de39aa3b1c5e302c61d8a5f5c06d042d089637382250dc5079e17681e705892f764e989e51be127ae16e85e302d627aa416c6c110592ef62f4853293d71aa45ce89eb0d9d2ece0ef820c80c304d40308116974717ac36b4229860e08a41804165992a0e3c1c686c482af05940ab870082e70a0c286817317452ec620f8e611cb92eae5c488cc974f28cc4c24b898546222a5c2c79d06c1249607a892496cf127436a4a7382c629ca56ac43516cd26de35e89b694530c3456a461387f228a2305c60b0712184a51bcc97146d2dde21e8c3494e715ec5394b678ada39da5a2c3bf186526de1c889b6960f0f046dc4b038776302a50fc68b143d2bbe1df8c2495ab0efc56a4adf8cfe35aa511c43d14452b4e2b18ad28f0b0c2c3c24a97836e2d1249bc851126d24ae141892a8f231e445834a758b0a381252fc2d91709291611f8dbc944b1a9c67c4a1184ea308a143c259050d282e2ad8b6693f3167471e49f38a0a282a4a3c6ad191124f62828c64898317dc2604939806a24f2255c7f518410ba625582e8923b16246ea48d38bea376a425c0d119ed1fd62f98cbc8f7b17bc65d479f8a1624e23bcc8dd18011d9e4b989468e2b137c48e46eb9936045a10cc979000a08621f5c3f307ea00041f54549829a06d21f5c7930f560d2c668404f813e013a1dbc33508410e4e2f986d6855f1fac367428b864a05bc290421992f2001c3f0420987f2260a0f5c4fb0ab61472031c063005a007c1028209058e029c1db810b01f1074e17682cb028e07aa09fc279052602bc07240ad85a602b4175891c815b0b7417e825711d1011e32086df043212ac1748065054e25cc09f8999008e2474175827f0516393c1508bb705ee2684040819b1156) (ReplayFast.packedGroup 6 0x38ae0d8854e9c53235c19d4e1f8cce0c8421a84068f2316143c84c398cca15d461c4e1d911a1a2c4424e1784c60c12056c0ad156a26b2417cab5135d0f1e41782a7050a0ba41e389af05e637165e482fe812b06ac7278095124d363e0d584d9124d33ae0d582f309761bd2624c43f19d52ad63598d8e9463128425a8766922317bc29b40ad85be02b451888ab035227ba377c1ab05e62f24150867d1c9e1bbc1fc8a2d171a371437a83050276134c215809b18920724257800503311e7e34081ab0a9e394c70846ef83560fe4225834f0b222ad4218854f0f3e134c37786810a1a325448880049c0b16142828ae51c0927664ec85229c2712bc6ea4e0f9c1e265c2b889549c1f15dc2b589509c0b1a143bdc1ab1c221dea700c4a10db124ce1fc844b126537ce06784b100c1371635d8dc49bb70b444564dd5800a001c4084dd18afa15cc4a84dcf800a064a6e4c3db09c10cee1a0833b1b8f001c1894dc58c622a026e0c33b0c0a14e26dec337062536e636c8c65093a1d9a6d9c62b0b12195a6c5c0070f7535c614088009adb15f42bc89548a7f121429f4d01954a1bcc3178080905f366c1e3882f054628cc34b86991b1634044d888cf16b235c2680cd01078e35b2680c3c7083220bc34c8a3308a6256c68081b71d3a35c26cdc2f3190a0bfc0508d8f0cfa0a8411380809b1f373c5404bd197a22b5a6b8c3c70cce233c5958d709b17361c5e384531175361e4ad85a5119d35c64d2899d130e282c53d885a905f1a5c2c78587144e1634519882f078e1a5c2c78b391adb1a6420c8dc4905f0a8c41788c893172624505898a9ac325ec25688a08c9f190436b86d90c9e17ac25584650de1356e25085f30e15350e2e38d309a0b0a8c4604d01878e2ce267cc62b0a99216e21e885a99ef1f542654ccf800e0c5a2e1c5c302a121061fc8d6c838b071442040db838a036a0cbc1c5032d08a60e2822889b3071426c4ca5838a33e262fc1c519ed30360e28e7895db07145764273838a09ca604c1c51be52ede0e28bb697b307146b84bd1838a366a5d8c1c51b8d27be0e289ee811f07140474a7f838a29fa129c1c504a52b8e0e28cce95af071462f4005838a0012560c1c51811001e0e28006955b07145e84aa5838a2a9253ac1c515ad28060e28ac092ff0714556495f838a2802040c1c50101244602583331c5123e647682dd136111ae088811708d603ea334c06f041a20cc01481168a7b0b3c14643c78d0e0f1c34589a10546232c0d586670cca19a429e89ad12be24444ab8927133223e4062843d10b60c843e387c313fe275c73588e904ae037c2aa858b1a5e146a47cc687078e1a2c4d082a3119606ac29e89ad1462257c488892713320a14332866913060824224897f11f220f441b89ff149e0a34735815311d2095c06f81c90aaa162c6978e5f0a36007418d80d5094e1072518c2d317b125fe05780bd146222aa4afc687078e14f44d686670cc6263c652871505a6257c062848508722d824afc1c50d0e0f1c29e89ad131e329438a82d30d16268415188cb03560a144c1820911f220f44ff895f015e02f44558047134e162c6e8826512fe249c6828bb092bf0a145ce804702a6269c2c58dd291f31a1c10489830d1626840d589ad07162b3c23b88f9133234bc546858b04ca037c47448f99ada249a29ec687078e1a2c4d082a3119606ac33386690a7a031447c891112ae10f4493899910b61f1c4ff85110e2a29d4146816b12bd29d6167895f92be23a2493c58514e924460d58591089e0d3c571854f0a1614343b38911100123e60e2853d018a1a1c1e3868b13420a8c46581ab0cce19a44c784391a02269c2c58ca50e2a09944bf80df0396255c53a88e902a626641678c0c8a7b1b1c34383c70d16268436f8983041214f41a989270892129420e802b10020a0428686850d6a1adc3b3833b11f134360108bc9039134160d5858b04ca29d40e580df1ca606642868d949a031a1c1e38aaf131d329634383c70d16268415188cb03561442493c3c70d0e263c34383c70d16268415188cb0356260c36f86c70a7a0d4c55789a70b1609944dd8e53124e0142015c41d0056107a5e4c1c51791312e24e84af0ecd312620e841f152a350a5b8c5c716e129c64eb851a878f1a2c538869908a2262c15188c70d0e0a1434b8047078d29c634c845114e12f66288871494e335d45384a758a0a29d43c881cc94e30a8c4618aaf14e128fe2828c61147d14fe29f8d0096ab10e421e894e95bf027c05281ce905f19043338665118222ec46688c5087a3434417885b06422dc2557c285008d29c660388c892e7163c2c088c48c27163c2c688ba8a7b26b41ff82091342255c225853d094a184c20e496f8d6a1adc3b3496b805220024b1c66512c5259e2b7851c92c717642b78c4c92bf2f6425484990ece1ad41c9494b838a2d52488c33307ba0db247cce01075a1b72309c61300560d3c197880115c61d9c140850d1ab514f64d082091306255c1a7853d13fa312423784650d0a107420f88dd8056350245fc983115612cc4d6487d89661274257889e8a7b143433f834f089627f4624846515bd0f1e4d085a1133d07160e283c712e622fc345896e838b07144b983c790fa0a9c55788f8878b09e458f43c3941629c432241c5917e14f41e183c5078e35d44b58d4d1686)) (q (ReplayFast.packedGroup 6 0x3cf633f850d1e4937d6351873495931abc07484c7159237d279dce3514d624ba165c5bb05953ce615188fc9e3719ec35a86b71e353cde24e8c1a9e6b034c4004b6188fe0fcc5b04f3382d62dca798c5f70a613cbe06988109e5b15842b188ba9e57066c4114f29819e045a793c03500620d9a6b2c4e51aca0d9a792c41d00560c4a791c27b168d3c8606980089d2b11341fc8e949e3f00ac06a4bbd85320a4413e884a96e7178c5b94aa38a0e2ef2129c5a304a62a8a78ec61b0ac21502294c41d0a521a1278dc33b08393c6606788049e2f1b6478ac5fb174100ce01a80330a893c4e2f0851a9e2300140038c949dd7175421e8653091e3baa6b3cd670531018e1c38062803302ec00c4c598486316261cc4351871193e359864e8b6717342d945e784f6179a6e4c6b31459305e66e8dc887d7199c1f546778aea305a192c1970ced006619280188f43155c3d043c38ac20f0a679c31119e51bae06d86ea8b671ac42d94eaf8aae3aba725c2d31c9532a60db8ca89dcb09e47724b9b87622e6a763c4d71d8d384e2528e129e1f123c2f086c88c0b18142f88c1a9e1b17f42a44eeb887a0c842b68def0a3602d40618cf29b1700146c5489f8d6a1adc44f430b86160c4428d4c97990e287464b4ed59dbe0a4414c827d1da931662b18eea8073197c33085eb0c7d006602c816d0072006462c4f0b803a0722784c25315b2072a783c5a304a638540d481ca9c2b168c1298e1501013c1656c82989e0706a40404f01834a072a77fce4f100107366da81cc9deb15b477a4efd8baa0c843658837158a293c6f74efb8c5a020277cc14b06313bde0c5817910013bd619085d51a6632f22decc2f0b7a0982779c43b0d253bc60be819100110c3618683110a813bbe0258804942b285457a8c4300520c5a719c61b0aae38ca776c5dd1b3d3bae0b185d90f412b6656c88ca9dd3223c0c287fa99af061c66b455d89f615746264043808606fa76fcedf1dcf05fc0ba81850f913b7e458818b1dbd2ae60be8ab89dcb290464c82a1005205144084d7b9af622b2771c9dd11990d0e01383429dc330544554edf82f21f4a76ec5f90cc135ee066880e97c70c846bd86c8906720cc1d98be30462279a76dca6b1c6a2042767c4b51d9d3b6600e80d694470f4c5114ea191923a844474ed7819a002276ac0cd0fa53ade2ba8c389d633ac475b4ed38bf61b72768c191100937263848aef0f6a3722767c6010db509c613883f7102d27ce65f89f311a5040602b81009d9b0c9c2074dd7896a12847284d899bae1b6436b84a11b113b2e28385329b1317ac72847299b1228d458384fd0e513b2625a8b218c0e1b6a1d0c6ad098a1b9a187c30f061624b45908874873b0e741d085249d8f11145ea887e9d8b1ee42104ec38f3a0d9a760c6810529244628389109aff0fec6bf4a73852a061c5394a998b162a626bdc837149e2b146bd840699ff2d0c44d4a998a0a2a625a6c559169902e605c8cfe8dd30f041df86e89d7f1edc32548778c3621da6ecc5d50ade1b243f58dd89d7b0eb43064ebb893a0cea75cc6e90dce1ab45834c1f8172307a60bc435182d3ac67588c1c9d6f375c36c86d7094217ac60d4a9f82f22a7a1bac375005a0dca74dc1691d35384e24e8e129d6b164c53f4eb388ee34a2758c4b519613ab629586d6942b09ec50a4ea18db2319436b84a10bd61c2a538c7c30cd629c274dc3290a413a5e471832111b1335e0c88cd69cbb397401684209d271e6c4134e919b1e1a4a506ca0d0d253a1600283429cff13ec2ae8d2a9cf30cd42ca836c83b704f40ed4e778796139a64ec4c5193939c654886cc9cc306a40e44e4d82ea3a12715c559152137ce0ba8185125d363e3ef882890370c5c40d45498d721b5a116c27f058a0a84116854899f317ec60d43d58ae61a4a097c12f07a927ce1d589f2982f0c8453789d302ce148461c8c2b09fa13fc60b4c39864229bc4e98bdb165927ce46985f5068600b44f9492587f6249256cc175030a2002539c295030a39724b5c49f0962306a3c8ca6b052625ac14846ef8d6a36022c3c50d1c55007e00f802d06e10f1e0698c94832f0f1c2c38689110a30e40cb8cf909a233aa0cbc6ef1872161c1e3866319f206ac17982a11b1e1364340867d1102222c44188790f222b640cb88870baa0f4c698861514e533e672683c710d91e462aa8cf91c1d1dee34081ab0f221dea377cc390d6639341e38285110221b41798ad91502221c30a8b8d1b1e136443788830dde21e42ec816b0c6e21fa500c4af1ca1065e17982d305be0b74439886b10de1afc44c819717d21cfc7288805140227bc4a581411be621fa728c005000e2012726c2a50b0d391e1a683649c8b1aec35e80069c3f18040034e1d813e196a61cc5870d0e0f1c4464587878e161c4444adb8d762b6a5d4c2690cc129ce2a9842f0df1161e1e385871b3638722c3c3c7144e28cc34c845108a62204441887f10f2161c44584851c3e1f0c4eb8d7510da2f9c61c4587878e289c34c8883146621fc22988790642114444084330cce1a5c6ba858710da2f9c4438c3914e61fb443789e9080e11dc5d44d5d8baa3572633c6bd18cd390e51888aa9c8306240bb88009ab7001400387f69737223c6ad88b0956312145cd4259850e096455888009c7f0cdc2104d019a02195c71ec0a50cb1) (ReplayFast.packedGroup 6 0xb2a2c3c5870595184e30982ca849f093c165497392e60b2a51fca3f059535d670182ca9a3b36541654927924e0b2a26cc4d90595335629d8cd4941328241654cef9bc20b2a4dbc53b136d2fe65fc82ca85930b24165491d923a0b2a34ac6950595234e46982ca982335d4165408f811e0b2a49ec93d05952f3667782ca961330441654aff8a762f32573cae7059529c657f82ca944f2c2416541b383660b2a0d3c1a7059506c60d882ca869f0d3c165462d8c5a0b2a31ac635059518c631882ca8c4f189c16546338c660b2a286c50d059506ae0d582ca8b5314ec2d445818b020b2a2c5c58b059516162c282ca8b1f163c16545918b220b2a2c6c58d0595160e2c182ca8b13162416541b58a7606d231cc53b0c71154e2a982ca8aa31544165454d8a9a0b2a2a7c54f0595152e2a582ca8c5718ac165450b8a160b2a282c505059518fe29d863e8b4f14ec2d343518a760d424ddc9bb059515fe2bf82ca8b5714ec2d54a11944e0b2a4d0c321086a12143298a71080d24ae13285970cc1240623f8a10826304c427341ef800e07ba442c6a912551ff611a863e8597221416587fd12020a9c68e89a085971ff4480888505963d5231ec6b305e61bd22e2c3911c121a042e2863d15ee0b0a6eec2eb04fe0b12123c3d7048e1932545c485151536fe6ee87a496c3121c7d94107820e30d2353c6a716c126962ee8dbe933f1424463c2810d090b2e44282cb133e1ff4480804705463e9c4d247a785060bac3d3425584d204d44f7897f04a909a61808269060d0b2e1658fbd118d09a6134897e9f7b1ff448082a311090b2e44287fd12020a9c1654f55854e268270dc3e700fe168c32f8e1b1ea93d960d28f64842727bc61a81df0212084a138c19704e13eee2ca8abe88f71a9c23d86c89d1717744a0492b85ae24aa41ac27b10690b2e4ee89a0857b3a2c74741d384f6310c57a82bd0596074a7dcc27b163d095612a82fe9f6f29bc4b14fb581a60a627d9c12909c53ec62438a88914f2f2418347fd9932290445380290ff9345e0698e2e914f221445389a114d6345a4edc16313b5345e15488c6914f28cc13c8291052600a465386990d2e09e41498291114e345c5ec8f6b1bee2ab409a845315c616a2564c2e715913ebe22c86989f5b293c7d24f2980da3ca27d5cc3502293ea6630834115d200127d3cbc7118d317e62f8cca95fb2794537816315f93e962ea856d0a353e8e13e817513ed2c2e53789e5161527164e286d09f43369428e4b238a0a2c8a396c6af03b21cb274cc1891d311e7e2c5879f11c93b062468f9a9b730d040c88ec10a6d0abe1578e7e8e0731a46dc86b5189503a635782b5159603a40758702855f178c1574ddb8d661b626e3c3371b8d2f7e3c58bdf1bb51e2e48382d911251d8619581dd0ec21e2a75bc007000a0c4c18b841c873f1794101839f0a490d1633d86b70d6a108c42b8005068930ae24886c9107602fc4f4840e97d7171c5f542b98aea0ae453789d31d6e30ac05a84049f3f02741b849458186251253eca7d05193e763f58e7e963b2c743644f9b8bba0b8436846a58d4a173c36447898f121ec2602c9d313ca30127ccc6bf058a08c43794f97909622827cac3e70cbd3bee1fc868504fa3c924afc1ab0b22257c2a88b1b1df53e4e50086d89f2337dc734412185ce0ad409086e6972b0dc41b983cb08662e527c7cb930d253e36219843b1e3621fa0fbc1f70c953e2e3008ba0940312745004be38bc62f8a61ac9ef03be30d20f4c1e90589088617282b304421b92652c6dd0db21adc6524f8988321b627c3c02901a93e161c383910c193e0e35c86d89f0311346c649db825a12344ed4f7f807e03924edc2d50bc61aa4367883d0e821d9412089db0477075411d81fe9efb17643d04f7b894a10727bcc44507a933d64f08a1b1046369c6178c7503360d2417184c319e93dde2468e709eeb06945614edd8b2e3b7264fc6b9193d3dce76f8a409723162c5c84afd8bc62bf27b8c3f910ad3be60168ef89e9f15546c08f11000a001c6ad8679062a15ac5c88f4e9edf2b9c0be81910629360635d8d809edb061c2cb81d0897f12fc1304f6b828a05241504b97887e2e5a7b4c1ab11ca1a042a74ecb8be23b2a7b3c5d51cb53cc619d8f309ecb05dc0e54db9974636e27b1c3b10c1d3d862aa8a029ebf11344bd4f5d9466237a0f5c16b03d53d6e0b58e549eb309ec5de8b471be537760b78ddc9e93128460d47f5819a1f22202c48308f210147a447a98f520cb2255c7f5095617ac4734f579b961472512c5d514492b1e1e58644944b10f4190856d144a146c33586710e6a2b1c7754f5587ce2c5a213c4270d091e4613c87909ea723844a789891d9b05ac59b4a9b89063b323dec7bd196e17ac4cb4a95887e10e44c749e7952a180454d49c793ce019c04045c18de61b644e38c650dae16d478842318b8208c431c4a1187e610220aac155033a28427a8c48702053d3e35d86bd000a391400447a3819a1f8239dc7a30e753b6e76d88c29e9b23b44748bc711613d2e64386a312e93d2667985209e8f09d40eb8aca9e8b17d436b4ced845e0202165c6c1059505666768cf30a42056428d4343875e0d0a7a1c6b51ab533b623f8cec9e2b3c5436e45238ce6148a7a0c3350b3a061c29a8d3f0cf214241e34f3f805610746e3c32f1b8d))) (q (q (ReplayFast.packedGroup 6 0x23f42cb8ab914e123ce48a8cef11e6391c13285971ec92f0e7e2898e91e733bc47081ef05c224544408b5511fa0bbc4c789891786264c4798d291b7b05d40d3858b1ba523ce0f78b5511fa0bbc4c78acf106e284c5278687122a23842ac8e7f153a1a4c46181531e0e23ca5e1ccef16aa23f472381751b7a069448a82650392374c2d18b8b178536f613e8175052929c648a8b5511fa061c2cb8a710d022b946904cef96aa23f47978dbd19de26244408b5511fa0bbc4c782a91aae230a677c8e103de0b845aa88fd11020bbc4c782a9118633bc41b8a4f1ad22d5447e8e65122a07bc177898f153a3b6c18d842308ee37547d04edb96aa23f4177898f153a24542928dd58ae22bb44a74dbd96aa23f479782ef131e10cc47983f91b7a1082195c39706561e241ec4915922a2d5447e8e4d1c8d270e331866b13861a4a48acdd503de2d5447e82ef131e263447085dd11023b6c1708ee50552230c78789150d1229c44bd8a9509221f143368e7094e33cbc14a49159dca2d5447e82ef131e07bc0d588e50a220bcc55689151792264c70586a914e21a1c2c8898911e62bca787c5550abe06ac4728e0b15593b965aa827911f93b6e6ea8b5511fa33a45aa829911f937565aa88fd05de263c4408dd51c9a34a2723c8c316aa23f41778fc3131d38365ec88a29bab2d5453388fc9a530aa44614d198b3a1db2677c1ef0d961aa4621891498a70f5457e8820975b0b742ac84fb1e652d564708bad16aa263c6298cef1a4a253a677c88119de26242cd8e0c99df07bc4c685dd110233bc0f58f0e99df07bc2ee82dd149e20dc5678eda98a72eb434b898e96ab263c4408b5513ba230a5aac2851e712bb60d5826516362ab43cf48359bf20cea208c3351a7e1044211481185a627223cdc70d05190bbe17788808a2f3224210436581da040a177c2ef131237dc64c8fc714810bbe52082ef11c2062c607881085df28cc4bd879b06ca07bc17786a30d1a39fc52788370a2e12444518a8d03de0b5c62c871504aa263228bc1ef1cfe293c41b85e30d910bbe4c982f31dc9051e57a82ef106a1afc0a342058d1a1a84354871515ea0bbc41a814785fe1bcc0a382050a2d0d9634681ef06ca1a8435186a913261c5467782ef05fe2bb41804365946625ec0f78d290baa2d547a981530f3615bc34c8697086616344a78321007e2cdc3f6879d06ca0d2477a8d19052609ec6908c5309bd34a6603898c96ab28cc4bd879b03de1244364883716122b14527894f16aa34a23cdc8c30f362cac4c4479b9186391c5198b431326144c4bd81ef129e27743cd898c98a707bc16b8c5311c1348613e88109323058c60941ef83de23f479f898f132226fe5198c8e932307bc47e89911a421b6436e86b70d6a37541da8ee505e2327c4df4d21932212d42508dd51e7e263c0f788fd0d6a1b5c2db869904f234827e4c57f14fd3f1e01488109e7f3cfc7e2c8c31f870aa44404fc18d02154a7dfc62b0de13cfe0f788fd1c9a2902128ce2505d60c041288aec9c27384c79f4f1f9e3e107a73acc891ce93ef62f789349f33162c13285eb0c4e19627a3cf4701d13cae300817719953bae4728f2b0541231e28688c69a0318ac2c58d0083df07bc6aecbad131d0b1e4bf82c693172ab4182453d83f607d432341ef932235744bd8eeb110207bc59d894e83df03144c48321087a383460884fb0ab614f423b840f0f86275c4c585210b8e054c0b5854911c2095c5c686d7042e083c35b86b5076608bc0f7453d9f06137c13786dd0b8e282c7cc87ef11c227fc0b5853c9f670b441464fa7866216642984eeb9dd622027cccca5158220426aec3ff1ab93c3e1518c1111853bae5958e0c9db7264c44082a31c8f2f1c4614d5d9ebe1a62692c88105462d0c4614c2b83622f343f4c7e905412fd605c80cb19e51e6e190856d0baa217c49889610d460d4c5aa8bf50a361e6c33888370ca62b1423f8eea97eb0d4c5aa86a30baa0c8461588a310be25844988a250d1a2fd447e8e0d05a62edc38a4bf58fda1e74451835316aa15b476d803f17ea0d246ae8c591a4935767a988a31db6326468cca4f101a33a4286814502f2154c68c86151c351e6e1a98b550baa1b2424888a308fe3c3c190885f126225842b68a0b166e146c66381530ce21e1c775878d0f861e6c6ae8e469ea70a64148827d19d135761a98037007e230c76d858f11fa074412b8f52944b35745124b5f96be23f27bdc2df17053dbe180822715d926fe4f78114858312bc24e8cb8857f0a9c4d3410b854e221a074c2d501d1018e1d383b100da042c4a58669042e26fc0ef82c1057e018c0404f69898e046c2714f55889610c270dc2430c8d2c762c581ab0a9d24a64028313062e10cc21f89291ef624ba17ac62f05ea1bda4d0cb690d9d1ff6242856d064217544d0866d0ce22c7229dc53b0ff9171629d85c4972314ec70d42318a7608c2165cb9105953d3e7a782ca96472c8c1654f3d8a763e623cfc79f05953a267b782ca92bf257c1654d819b020b2a702cf690595279e4f382ca9c073cf416540398a7600e25ffcbff0595378674482ca91cb239416549f393e60b2a54cca99059508b629d822c980f301c16546ef8dde0b2a507ca0f05951dee3bd82ca812b0254165498b8a76262a56dcadb059533ae67582ca9b6736cc1654d959c0a) (ReplayFast.packedGroup 6 0x1b643ef833c9373023c3448845142629fa3cac8bd19ce198c1de8971137225b459d887b12922c143ca8799143620346b0c08f077e0f041dd8c750c8a25dc6aec5c7145526e64b8808f165e25241de83bb15f61a6451989650866257427d8321126226e434585c71a4b106436b4ce7811e159c2b4856312e22524597896c8cc719ac331808f0a82278440f8ce712e22c7c53f4ce7811e19ac33185410ff21e741de83bb16761a644a4887b0866339a53fc08f04c21a4c4b6808f06fe0df41bc807b00f201d42aa855914fe2cf2687c3e30cc1023e0478cd9956a25da659c43d10f509ce21d83bd077615c419083611d263bca047c90f011e25241df83bd077609cc4b88c110d321a5c60388bd086615544b6845110f600fc6878d65193f08e40928306992f2b8c09c8a75190f2ab417f4273811e2524139868702a6327c45e8c970ae21a1c40f8821143629bc54a8c870cd63a7428e4c9f910223dc0c281750f65325e4d083d495331a1c40f8c9f1436171c54a86d684e70dfc03a807b06f20df403c82731679243e4408a4111ed09ce48782731179243e0478949110223dc0c38a99164625b42e3890f14e330444b8490f910223dc1df83c107761a1c2bb8d3b0d5e2bd448742738a0a023c4a4888111ee0efc1e083bb1f9237dc4b68a150af6243c3578a1112e21a1c3718d3b192e21142e382431426236c779818d12ba09cc3d947dd910223da374ce031df5023e0478b0912e117be35b8a6109523b4a047c37f06fa0de403d807900ea023c65986e912da3f2459e408f9a4a17bc53886d9077e0eec23b84e10fba1edc3ed8a130dae171c66c869312da1a1c04789768dd30efc2f783bb1a4a29c436c847709c21f5c50d856b0ae625b445e808f04ca25dc17f82e30dd129c61df83c107761a8435a86b7083229843438a71152a290c4b2884508ee284c36e86930bf615ac4b645ef87820eec2f78d290d6e10645308687069e113c1ee84a9152a1b7442385c7075a17ec3db836d12da15543224d298db2319424c8a608bdf349444088f70d6a1b5c2e385eb0bde25b44b28cb319b2202c4068a6f142631f45df4d25963e23ce67788f29a4313443784cef944a33a625286d89967220447b837f06fa0de403d807900ea15e42b588bd167a061c53585051a321eca64fc68706fe0df41bc807b00f201d41df83c1103e209c50d87b70dc6336435785790ad6243c45e8fb916792f7e16a8f4697af15b477e42218d5e0882090c6af024119de440867697ab0e1c7984bc385ba3cca5d9c4551c252dd62ec8ecc96ab1a2c78e4a2588aa2892492c49f12490ab61568bde89eb165c5eb44d7894a358222ec4d708b904ee26b813a897b135c25e44b989ae12e21f6c4d707d90fbe26b83ee89ab135c26a41a389ea068a277c4ef034513ce27981a289e313c40d144ed89da068a27bc4f7034504e609c81a2899b13340d144998932068a24bc497034513ae27581a2889311240d1444f889e068a1f4c3e903450f961f281a287c70f8c0d144e989d2068a267c4cf0345134626881a287c30f840d144a38946068a254c4a903450f761ee81a2894f129c0d144ad895a068a252c4a50345115e22b81a2826f04dc0d1445588aa068a58fc44510f52a561df83c10d421acc371897694e3180449e4a61800e00143d94a258cf61ad435b8e1293ab0d3c2a749a1888e21ea4c9c6931d260d824c7c4410aee3e3c66c488192f622044b8498d890a337222dc45b034525ee4bd88bd054621ea4c4c3bf07820eec3518d3a92f7253c608445188a2068a4a7c97b12ca22044b88197050a21ec15188bd13ba2f1c5a1896d12ee252402381a313aa253c4ae497b910225c443d82a3165622f24b0c93112c91fc62ea84fb0fe1253e21e893187820ef41dd84fb0ab60c846c94915889a3c6a47ecdaf103d23ce4ae843f10f5230e220826091030a9c43d4541877a0f042a0485f879a1224273479b993e02040508114823f36fc08f466d800603522c7c1e50d8237721accd631d950bbe4f7894b1765068e0d188c306b20bbc6b588fc881b2dd43cd43599786068e0d18e0c83df163c50141a3910210344c78b4313ba2f1c608894f06a226344c981a312f63a547af869e834707bc351861b0ac2068c177825711fa02f416f819706b22584498885f092228947188c05131219c43f98cb31b6110360d18881054e35dc47e4359836e068c1ac88f311f90d666ae840d12f610cc6ba8d2506a22f1c1ac8e94881b10cc5ea898f019207bc248869f1312245434e866b0cda16942d0894f131a0c842068a7b1f4924560f7869d0b1e16942cd85a1129e26244c6832109f617547d287eb14c123ce0f88f7291c309fc17c8f3c91471af434241a391022d5447e82ef131e34a45aa88fd034624542c58a710356068e47980af11022d5447e82ef114625ec54a891503de263c4708e47163e26242f1855909f633bc41089d314de2684605851d19d2253c0a985a3053a374c0d1808099df2c7c5aa88fd05de263c4c485590d122204451897b152a1a4a58fcb5511fa391c48a826511e63db458f801d1a4126864f289d305c212444d04ab982a63c1a538ce4d1ba523ce5aa88fd05de263c4408d2916aa23f4726829891472d5447e88f31756228a479cb5511fa0bbc4c7888111e634a40f788e10bc626242e3891516aa)) (q (ReplayFast.packedGroup 6 0xa24057829911ed05fe3cc8965029e25c4071895d011e25d41df83c102a609cc4a481c312da05fc2c4802d068e38b41d583a51b66195c33089770c5a1a8c34386e3109221143ef8a13059226341ea834f089e22f40e383748593053c4b880e312ba10cc21b84f70d1e13b20e1c14f12e2023c4ba80e312ba11b42ea856b1016203453789e5142632f428e8bbf0806372a0bfc79912ca054c1398949029e25c4071895d011e25d43d982c90fba15cc45e81c307be0f8c4c687d71102286c47b8f4b02fe0d3c48e89770596184433c8d008387053c4b8879912ca054c13989490f660b243ee8573117a16241a7837110f6070c153862b12be23da164c589029e25c434389770c560d3c48e8c670592298455283df1f3e30a23d9c589029e25c4071895d086e1eca3eec7f107c61f723f8c14f12e2023c4ba80e312ba3a444c647dd8b120d3c227836c8f670d3c22783e306d909ce0a7897101c625741de83bb087615c419083610f2e29bc290866504e51e6644088f70d3f053c4b883c5160919fe0a789710aee25a22dcc14f157e25c20a7cb3b1292038c4ae8cb30b721a5c2aa8b3b1292038c4ae808f12ea0ef41dd814f117a198c2428cdd0fb61e641b3803f10f516e63318667167625244bd88f7011e25d4071895d090a10d466e87d913a62db4197c0af1931053e071895d18222cac4b040e391e6038c0cb86870d1223dc4bb827905e621ec47282a91179038e0a783bd0776038c4b2832f12922204220857111ee1a4c2dc882906362e12197c32f0d0219fc33c80e312ca112c34f8421110223dc3d985b9078e1564286469f865e038c4b2814f10f611144d0896d0d3e156450685408d3f112c3ee8e02865f038c4b2808f12ea053c41a832f12da17542b5898f110226243f8894911ee25dc19b869f1bf20fe46c08dc6865f053c58f832e8fbb0d3c48e8add1b8d0cbe3ee883501c625940478975029e0efc1e089930aaa15cc2b88559117a252419783370d3e28bc44e8cdd0fae286c73e897711463d3a44ec14f011e25d423b848d113a03445bf4a2f866e0fec18b8dc70c4e37824c9c8350636038c4b2808f12ea0efc1e083bd07761a4c40f882913c2286c3ce85411cfa0d844bb8993129120d60718965029e20d44a48881088215c4517483590f6038c4b2814f088a26844b68835129e1564517c5b911ed26862b58f8f08d920d641a8977132716243158bf8906b023c4ba814f077e0f0473e88490fbe21ec153844513e223dc5d5889c8a8315642a040e38fba038c3d985b90aaa20d4340869f032214d241ac835129215544c980d30322112c69f4993906a25244c98567117a112c7a0499394fe2b9a41ac5550aca15f42828d4f11791ece58f814e8b73023c4ba814f077e0eec34988290fbe138423b848d113a03445c340e3829e0ef41dd831b066a0d044a4844101c625dc34f8993066a25242b285b881c7053c19a894908820c6c0478975077e0f041de83bb1cfa21243ce87df06c6324c071887a8d3f09f43d945b987f23604282883488db023c4ba83c1077617542b58644829f053c4b8825388ae1a620e6c5891341053e0a78965039a155434f85730ae215644b688bd12920f8c1298627148d094e1f18a4707c611542dc862d145e0ddc6e3846508da094c7924a2f809a02020e1c65f038615424d0c3e308aa13341a7891d1b8e0db20e6c1cd192e25b22a0c4fb0a8107362dc8a99011e25d40a789650baa26240e6414f8b72053c4b6869f145e2a644d0894908aa0cd4652888111ee023c4ba83f91082134421084a312ee034c53089890f66141c2e3817d0a6d28be33189709343220447b8a99160a061c4d0896987820ef41dd8693103e20a441389e10f3a1edc4b4836116c619120a7c5b914a225240a7897108ae28ba528c455066a16545708ca514c2128c52884c0994b1194236841c829f053c582c8bd157f0aa443d4a998d0e07362688976829f11242cb888111ee061c1a983c1077a0eec6a880d3039a21ec3d9819b029e069c22385350d1215942a3831b1b220d8253fc17d0f6528be517897094e30fe46a245b9992e16e2027c583009d1a7e34f89650ad615b42ab89710d2a252234fca710abe158c4b888bd08ae1a7a538c555110223dc02789490af615dc53888bc809f1154744833515ce0dcc1b681870322013a46dc5830a0a2afa2dcc96d11e6220447b844907f20dfc1be837900f601e403a89fd14fe236c1a886890fe22cf442083350946125c2108a6101a6141c3d9827d02fa235c2dc85368fe3023c4ba83c1077a0eec3f848db92da23cc53f888111ee236c4bb88f310f60aa467588bc91b7023c4ba837f06fa0de403d807900ea0efc1e083bb0d461a1c69d85c70bba175446d8b3d0a0a063429b8341181e1eca54ac34f1ea929fe2af8577069e25224dcc4f1014613b2479ca3312e117be5d98a250bd61b5219ec6d90dba329435a8f1b1d79023e19e866312e2023c4d088f31291023e047894f11ee0cf42f7896d19b2198c4b88a990d1629fa331c4510d3117be19e86630d6a17ba3cac4a90db9198e19e8ba31a510cf6047894f11ee0cf453587b3011e253c47b833d030a290219ec33d12da023c3ca8b1f0d1222f44dc8a950db23d1423b896519ba363c1ea433d811e1e5458f8689117a339c33183bf077626e46b08a951026) (q (ReplayFast.packedGroup 6 0x1b7475a8541023e1c2c46484a9155e21b20c7c3750326070c33c859905d9047e2a0811f0386063c0bd82a3100915061ba8eb503261b7420c8cb1120612a4144c04710e1047e1ba84190326070c35b86b50512047c2a088d111663a94449869711ea15542c985811206090c438861b16ee2d7a2a0c375083215a457d854091032abc22845698ad21dbe151886e8ad3070c35a86b70512047c2d5819306ea106475286b909be0b3c0e1826f02a60a8c5088afb0d3215a4443886b0486186c064828d08a21dbc1e98ebe823f0dd40c986791f4d01d603a811e90fb01d45ef487b80ea2fd2424c075179d211603a89da81d301d407442b980ea0ae2249c0750925101603a840482b301d40ac483580ea273a394c0750e511fe603a8cf28efb01d43be474380ea1d0a1f5c07507d51fc603a89c080bb01d402e47dd80ea31ea3dfc07518611ece03a8a348f5701d455d438180ea0e0237ec0750df91c1603a87048f0f01d43c347a580ea1eaa384c0750e111c9e03a87268e4701d4391407d80ea01f23ccc0750f491c4603a87108d3f01d4554467f96ae260a295c2a5077d0dd61ba867f120a0efc295467f86ea14ac308c1b7054a0b022dccc4916d514ae29585b88c0706ac50745b984e6064c0e184190d6e1ad4350867d0cf22b34003800512de1c2c6448531132a16142cb81c10f7632e421d8b290b7914ae0e1852b031205dc1c2452b86ea22cc5e588ca875715dc45d437d82722ab21bac1c31832070c66b81c302fa064419fc2a910090bb664485308327070c0a984190d661adc35a86a10a26171c30085f5196e14ac30186d30a5e001c0028779062a28fc345861b05da1eec19f8dff0abe064c6278cd7048631443238b9505c6205401b875b037e066c62b433f838614ac34b42ed8d6a1adc2898cb70832070c29586b30da617d43008005000e0c5451f861b0d1609cc56686030ef2171c2b08193189e335c12182ed0d2e3062176c2ed1de5064e0e186b70d6a180400280070c060a140c98b2b06e9070e35b86b506fa0cfc0e186010e160a8c5d041c384e6070c35b86b50cf214dc29986dd0b320eac74245ab854621e22a0c8c910da2abc33143c1854621aa0e1c1c3067e232c1be83bf8546222219fc1c30d6e19e45958dff067e25ba1beca410d6e1ad433c8c4f18360cfe29b83ab0db90b06174887083872c540e186b70cf2313c29982c10b0a0dc2160cb1503861adc35a8c1b0cf2313c29b833111ea09cc47d84190d0e14cc2aa8ef3103e0cfc35082c10b2e0dc629c88b28583286c3468cd5058216aa0e1c1c30cf2180429b83ab054e0cc443c8f8d067e10643508bcb1aa62c8c44385bd05830b8c727838484e71adc35a867906760b041b8853704e62904627437185821ad435b833b06e20df41df846d0782150413988b28a831ad435b833b06e20df423682c104e614e6154887088db05f41c243c1858209cc48243bf86fa12bc48a437d8d6a1adc1be852b058219f4385827318362e8436e82a918960a4c1bfc4170d310df616086b50d6e0cec33c85310c021c2c34b8ba1055237fa1b8c6b70d6a19ec0148005095e108a160c6b50d6e0cec33d8679058214c429a8ae50da6061c1b8842285831ad435b833b0cf619e416085370c021b4c0028423164e0dc61b88c4e8583165c0c48177030e106435a837d094a0b040238a0086fb1ad435b833b0cf6108c3ff837186fe0b2607e80d484e70dfc35a86b706760a14164827306fa0dc21bfc6b50d6e0cec142837f059209cc1decbcb07770ba4444437f8d6a1adc19d867b10fa108c33c8bd9113e1804795853700521fea1bac1c31bfd0dc635a86b706760a14164837101fa0dd435a86b706760a1416485550d7219ec33c819706fe232c45a870b088209bc1688601095e1a4c29b84231056054c0578ab686ff0a94444437d850a0ba21bac6b50d6e0cec33d84a50846302430086dc84e71ad435b833b0b3609cc151870b095e3e021b8ca330d6a1adc19d867b06e2108c2578c4b000e00143dd859d17950dc633c86b50d6e0cec142837101fa0dd47c3853686eb1ad435b833b0cf61804369800501aa108a1b8c37106ea255c1bcc2a710f10dd635a887d10810dc635a86b7067619ec43e84230b32226c06787bb1c3e1b721a3cd0510fe09ce35a8a0104e50b2e5d08a0116210b2635b86b50cf214c429a86010c060a260038dce84e73e2c36e41c3854e2e820bfc3e506dd053e03a88e30ade214c74b88d9007e0f4c15c879706d1038e2688fbe811f0a7443c407b8c3a08f43254079886e12143df869280eb0eec1df807500f201ec1bc837d06fe023c4ba80e312ba053c4b8817f129e1a2447b8273090a10dc3f884e10aaa15642b387d9167a22f44e989e5030e070c18d85350a721a042e38295015e37c2139c14f12e205fc344808f04e613444bb8f4b108e1eb40bf894f11ee0dfc03a807b06f20df403c814f12e21a242a0869f167909ce0a7897104e62524582837f00ea01ec1bc837d00f2038c4ae814f12e205fc344843b12622cf42b2894f11ee0f041de83bb030e19fc4b68bd304ca066c7b68547006e3b0c3fc4273889e05fc4a788f70b7222f40d18081155a06a462b41a387ca04e40d141c782ea06947278aad179201340e4417f82fe243a0e1c08f12ea038c4ae8485131a1f644e98bbb081e) (ReplayFast.packedGroup 6 0x200422189990296161c5e68d1d069218540ea828d015e39720eac6af0ed61dc45f78a1b0f3a2b2c37681d503b22bbc5a2831f06c504664828197134e162c0d5888910ca260c33f810915da099438a8957039e072c729879f059e09bc21e803702a6014417182f3051a020c4d7876b0ee21abc5f78a1b161a0ad415980e5023207540ec8709100e1894372466f8d020a2c6b8440587ca1f4215bc15315390ac6158866f056d02e605c84048fc30fa4053424b849639823bbc2310df21ddc35d8b0e8fa30fa42d3466b84de19aa3bfc4850efd1bae1378fb28d871244602466b859e395a334c9050e2a26b469788188bdb11241fc896c88231674208458f88aa0f8c27b44d78d72135c36c43b990fe21cc791886a875322d44478f2311810bbe0698fa8858f32d436b428b83123462048c09109c5097608f8cbe81230244270422f81a60e1210cc98d1b89084e132898d05fd083638287d0840f097c2f6820d045e0bfa088c4410d2501061458040821306ac28840638d8e0b4c16f88f91242018c45741079bee1e8c3f08191053103d63528cad0d9219ac28d8e9b064e20d206dc25d0771018e2c780631296042408380db04321b0c07a8fab00ce01b445c82c681b7036c03787e1005219a400e821703be0ea405380808213018c06d86eb186a042444682ef0fc2062c0c08b391211018e03183b111320862031c06312962172031c2eb00c60b0c103811080c703d403182188223252c109811080c7036c03187e08223036c08880290fc1217606d8c9b042d212e6c386968fcf2d3c4844755888215c4738472d834e14344ea46e18b3a2a12240c4810dc2323a394c663135d1bbe5568b0101011b8653587e71f6a1f82321cd0b12b5152653789d30ad617546f7448194d61f9c3d1829888c70f2c3218da0880335a47d043a58bca17441d240c793a629bc203840f07e60fd40638401074b057441a439193a629bc693427b85fe25dc180405780ae346c64c8df7109509ae29883a50cad099e14288f28457099c5c8420385ae27220e9c49908ba2b7202bc0571306290443f82a91be62302050ca751781017625486d480af1c644ae8729130601744c28057014209e41488293005206540a2814b0d32035c0e98ab5155a10b421481350aa61bbc115830683a7015c39489830d2e03a659d85a881430bfc4ae805706020284135822718ad015e02e805703a6244a02bc2030e52260c4c0897d01d2015a101c05d130a1ca44c18f3b130e25d434c8ddb176213ac18340579822155c4ae88df0bb2015c11c82ff05c6198c10183d30d2e16944a64203957a287462040578d5e304430d895d11be3cec45082d50aae176442e892d04f6192440488151016286c3b28a6f03fe080c1cf81d903aa015c1c8427b9822186c2ab895d11be176413d88150c8d0e5e2d2845b0d3909ee3578c1112ba237c79d88a105aa176442e892d0eca07fc10181d903aa0e6c045827b14360e463318aef18e909ee2ec87e51c4103a602e89850e52260c79d895d02a60a4433e86d90dae319430683910972198a02ec729130625f44ae88df1302176442e892d0a92261c351827b12260b5c4428831107a20dc41c89e114361d9452780111182304427d85570c361cf46cf8da718ea146c3968d3102da09141aa839714520caa008ca1b17de0b5c35185d902c6090c2b78d231a6a1d8c4b18cfb195a0e7c2928d390ce619c40458c5d00220484583805d01d2262424086e108c509ee4c08549130e1ca44c1897d15ea054c13d895d11be30447ac8e370e7909ee4ae8af504f60a4c014872f032915262a481471225152639489830d2e08144c0897d12ba237c16b85490b4a163446081631ca915264ae88df05ae1ca44c186970aaa08144be89810bb225342a483d316ba08e443f8f67181a22822a4c7290cc6260a0e9c95d130a1ae42a481d30db11ca6394891312ba0bac712830101422f2413582270ea91ca63948ca112f623044c6caad0272229a43ecbef10f9262607580ed106925ee6e2895e92eb261c4ae897513091ca643f872911422f644a747299d8e21fc07e812d0e521a1c4c38c8505e60bfc4bbc0a102751ca607e898112fa15ac4ae88df10ba24b4349881f104220a44138a1b13ca1f7c3db8885130a1ca44c389758832376c5158c650c1a0e4425c4729936a17646358c5d1bda1efc122872903b21eca4b8c25b162d25b6268843092d30c1c4b2c217041e025c6764961929601ae1c482ff05e201ac556495f99422302176c2ed0a392576607892f031629024a7c2a9118125261a785ac92630d3c56e491585d6252c17f490f827202023e5c41914ad0dd61ba8cbe892b125437e87ca8e331c6447948f794ea0bfa479c8fb14ea0bfc18388bd85e2290464c89ef1681228e53a8e24913b23ec3bcc2a310fd1c6643f89dd1a09164e2d18d0e8ad3134437a4541823e27ca1a3c3fb092e26ca0e6c3f9069e07347aa42ed89f2064a139c0eb0162040a0e1c2a9135d064e13c8684831f130c0c6c3f91529011638c8044801b00341cd805e823f0dd459581c30d6e1ad408f819102fa06341c2870a831b070c08f817d031e06340c88375032609cc20c86b70d6a1a8433e829314222bec36e838519721de43dd824301ae186c256810f187a35ca08fc273023e0d1c47d411f86ea064c20c86b70d6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23642218287015e034406688df0f9209f41488153029e239c6038e830fda27a459684770db21b7435b84aa850f21bc0f5807511a209c4458826d11b2110c12c8293053219f40a98a2d0dae380446f814f095509c65358e350f9109b659d88e880eb01d43b788b080eb23a443781b700e909664748b2b116223a4437869703aa084608f8ead148107ae474869908a223a20edc8d111221fd464c41d585462342090c2f30dea1bdc33e86bb0c7208cc15040759e9a277434c888111cd004616b8df5106220f441b8765149e0042000c5b700ea0002078c375007212bc1f640df88960dda056c8cb134e26bc10c8095808e222203ece191be901d614f82fe804303c40404001919602542db8259120a00044c1867f00420a84444807500fa0d8c4d3407d85d61c541378aad01be2c6c4cc8bd912ae13ec2ad83211156074c16888e914fa2b5c2fe815312c901d648282eb0e2a09bc1798aad05c626b4169807d12ae10f40568121133213ec2ad832114fa054c0e581db08ee01d2090c59703d6072c0a98e4a815b26b44d786af134e08dc6208bd711d2210c4cc89e50d86060c36588ab0b8e27d203ec2eb0e2a24144d682d3155a020c1798669163601342aa859d134e0724697815303a9008612c8001120a19fc4c188cb0b6e0254444868104da09fc1408d710e2a394c73a85550042255c21e8121155a01f40ed8e410b2e072429b89a7006e0ad42e38715120a26b4056881083b7255c2aa89990b4e13ec19081d311d2309c4d68075090a084a0e9c2cf02d629f2090c27f0e2a35c41368121050e147c4cc88e902a613ec19082cf14f901f623b8889130619fc0108957087a0a046b88e751ca609fc38a826d0d0201f44d686a905a601d472081c90a6e00dc2e386cf015b20f438b873080eb0b4c35489570aaa219449f89990b4e13ec4f583210c820c947368a7d07e60fd42e785e100e901f633f802106a2255c6b88e530aaa1a0c1368983060a086422e81d3086213540568bd90276048428f899902a62a82016c32114f900866b88e5304fe1c54337804b0b4626640e489a7030219ac474400184b2232c2db8095111200044d68021005a0a841408d711cea1bb418284b302761292016c88900422414016804d03920a8434182811ae232240148d54805b26b404183ff1112219449f895703b6266427d855b0a220a8438a826d0d0635c4143851f005200b447481531cba1bb4167842b08ee0c1462588bf0c7a04942d780bd135e0a3453e807d0ee20c7c17282e70e260d943d941db854204866b88e410a3d03c609c8304804326b410c87030041037e2cb85f515be198203ec0bd04de13ec0b5855b051a006443e876a80430bcc4d78047134d000612c8905119616dc04a800111d200841718aad05e60bac06f807d027203c422484f681e32b7c04f8a55080901f6474807d091a118203ec8e9050e020c03e40df85d60bcc4748aad050e020c171847700fb1c54169826f135e1a8c6b886c7032e21945bd883117de286c09082b304421b942d8807d0ebe076c0b24021800223a448288890a221c5435482d3054219f43418d7101be06041438555039200dc00e80210036012c376842112ae10cc0788081085609c44d786f905ea185411889a704220f4c6a1427184e211865e888aa84e302f430540f189d60c12000c00101e2266211bcaa7110907ae2cb83e90cbe19842da853a81e307c4363890507f214447208715039607242cb89a70bba20444188a1b01e23bfc150801d0682147c34080810a6e108c7b185bb0b6a08da078c2e305e631044d74001920a0b741ff81971112219449f84fb0bc6144438a826f0d5207ac3f287ef149e2fbc40b89ff106e2fdc36780bd018202cc23082710e4a1ce400081d701e107ae482816b09f6144c0f881eb0a3a255c2aa81cb1ca619a47b5819884b32b6413c88cb0b6e0724533829504b2305476c450f8a1e170c342460b825a1ccc5c145b79792232a12ccf351a2108a622486e8812b046432088cb0356222411484d912ae025431289990c1609645e483f90b6e312c30683ad10ae1bb420e82a10dde10b417982f10c76154c28683190052147a2dbc6b50b6e064c15ac2b5105d1bb66b8881d00523c2a334caad17922e7a312c8cb023202544cc82590c4a290411488e9012a266408487150c8206ac444890504de05ac1b188e50d0635c438689ad0dda343421180af0cd11c361b188e50cfa1b5415a8c4b15b626ba312c8cb012a266412c8119045223a40848715035622240a9862518ae2394727890504da1a0c6b88c890052108c15a89af0dda26b456d8c4a8ddb11dc167856d0bb21c347358b0b01ba02f43ec88ab137a129a312c8cb0232222456c836385e626bc15ac047043107564cc89050e2a09bc0cb89af0c82219449f89ad03aa2b3c33484ff106203040598bef14361c0411081210e2102560d580950b0a2ab47208e0a84b3232c08c822911d2042438a82590f22241212cc98304de05ac167867f16962dd2114c229155a2e32114c1ab04b2026c11441d5933219044d68d2f0a3a1fac4084119919606ac4d3858b0232096c06f41199196269c2c581ab1e1223a446589a70b1606ac4448865127e24140cb811902122bb4132871512ae073c0e58e530f3e09bc01b805105c60bcc04189af059e054c1fc82131c82) (ReplayFast.packedGroup 6 0x241c44986b307263b2460d42ad82423a7c05089030ffa1ccc48387ed0d660ab44f480751d1e090c449870d11650486050857b1166048460847338ffa282c6ae89068af71ce439988ff007e0284481857b07a610cc3b589070d663a7422688fb06420da43cb86d913a629bc759476b8baa2eba39cc73311fe00fc05089030af60f4c2198ea88e672844050812188560482398c25f00e91cb62f58cf88e4b2cec47a47139d061fb44f48e8f1d62224a284c4af171d11ee616889285cf02441128c16855b0e4c63c86d9136e306a07ac48513a629bc4f28c3708f603d211bc6a3086a12140b18be280fb175435486c7036e13ec2ab807d046e0ab439a88311072278450d87b70a12186c34586e518ba00cc17382708a131aa43638237055a39542ab85d509f61cd441b8a4f0a36005c185883113c2144c05688691212065c137815f102e0fac4c3825310d217542ab8735106e293c18584fb0a3620c44f08e55002e0fac4c38dbb12b6396c446423781fa144c376407d8aae13ec2ea86a905ae1c4c30d8bc3046e2dcc719807d1a62215411182e702ba024c284819e8e270b5c3548f5b12111c365d88c0c8ddb2f6405646cf9aee01d2056c0ad1156198c05686cf0dda22b44558a330e191a960db8a6b0d491c3645288a10ffa33fa376c8ab114a06dc5358c110d4a015c3768a2b0dba1b5c457867d0d2e227c30d8d7905221694254807502a6226c2ec86368ddb198c2e38c11114a19043768ddb0db222bc33e86970c360a442d281530c6e226a376c1b714d61a941d884b91aee3e12367c0ad11561b3c331804710d50fae27d8321064e0faa370c25311411b3e5e388ae8d4b3ba47da87fa815b06dc601889314d63ba452040a3836e01d4138825717d500e655a81b70902223448480ad04ca229c17f82f1155a028c01c85a10d4902b655a8481121222340db80ad16561a92056cab5090224245ec88af1356223410c81b7133a13ec2ab82a7015a212c5198b430832261c5b786d706422dc2352c2a700011a7e22489fc88bf117c273466f898a35f222fc45f09c907e63848cf683eb07e40fa8a9c89af11e420343b9877221c222cc5e50ba2274c2b8832119b6031a177ce3d07d9079e22c82ef03ce135c337467f86f223d2337c379175623d226bc45905de12cc26b8a2d04da1b7435a86b70c4a183400380d1183a0a9c78c4669848a2b4222bc56b08ad189633d86b50d6e371c21142b5854e2f2c78c817782ee0ad226bc93305dd116617784b30c4a11644828b47177a34240688e8088b31a6422c84d68c4b0bbc0f38625036e28cc141462580023ebc5ec88ba85df079c4a682ef1306015c47d887f16863412177cca105de2302133c2670e3214be47d8983068b0a9c43f41e783ce0d121dec10912250d165ec88c100ae2272177c87f054e3cec47d41e783ce28cc5ec8283850a0ef20f3c1e71b9212cc1a9834505de0a0c484828912050bbe1a984d7096614bc1778b868a5f034416042ef86a6135c1778b4705810bbe1a984d70cfa28147b882c105de2c945de44d7868a12cc13686dd145a1ad426b860c85df047c50284b31d9e034417786250a5e27dc13e881a8a2f110c22088888507145c14143458966307406883448c4b12cc7d48c6115d2333c2114345896609b436e83451459135e1d68f8088af05ac292428381a2108c40e8e6313ed079e25980fd026e33a426b86b50d6e079c0038eb7000a115c400881b01a239441538c2c83cf12cc36e8b3f076a2ff4279406198de20d2013c6c1094e04dc067811700c2009c040881d03cd07a6360828303d1142e33c850b0dae319430645c3889e13442b4c56903462a922ddc48d151116de25286b50db116c656e8b808b5f0cdc06984208b4f0fe4224841e868f11541a3458f8d4a1b242f087a48a2f03447d18c89053114263a98710852f108c42b8b25052d056633883f51e2605621b2c571022230e441042718c8e0d94322426d823e1b6203ac07510de09c413688d105523b7a138ca4104e113de7b782fe89d70fe428b44ab8e6a2734418449b979a25242a944618356164433441db8896076a202c137094e163a1b2c0930fe10d8e35d8a9286ab066c3e081aa864b13ec30d8da70a360d5432242f588923632172c5910e590ad628486e0856713143568c9d044a02447b4874284e32344136c49b00e907ae2598f2483b70d3c26a89fc83ab142c678407591d201d447381d513ba22c20eac1d504da22c403a88e711d221bc13881eb08722cbc57d88d911c600fc0ed812d017e3a3c62a87c683b709c403a88e704f20a141ff81db05220a365718287917a3daa136c8e900ea2774473407580ea09b446c407580ea23ac0f588e9050e238c3fe8f5c850f23a41438b2b11610a1e47481d5050e0d4c1388e9714220c74191828d0af621bc0f583d30886347c6fb82b31f621fd444842b383d601d4475848510de235442987d70fb227844e98bdd186e31bc20485cb0d3e199c41a819d0a86186c6cd88ec851b0a1c0ea835304e202bc68f8e96850f07542bd886f007e07ac1e9844300ea23ac1b4879713a609c43fe8c0111c602bc68f41d583aa21ba138c8df146623a212cce8f0f86275c7418a0b02a6171c5258290829f121c05f8ad480eb053c03a88d1137e23a20a7c07511a223a412c88e303d621bc13888b104da)) (q (ReplayFast.packedGroup 6 0x176403a8f75100a060406d42ab8c3615ac54e864502a613740e486e3142e0d52115c56b0e661a4c2de881f05c627847758683089627320f3c22b15d901061288873156a223426988830e6611042b88693103e20844148a1b14de1e740f3888704ca2f641b3808300823e64500873e8083134c63586af036e213443a84fb05fe0b8c1d086e70dca188c3108b450e221ecc38d8775063e0aac020836886cf0994556813b0609079e3998ab5111a134c1288873110615c42208693103e286c63588270f6e20a43ef879d13c20ffc426887518ba079c03a83670b8e175c2e4872701061db2393c3d30e4e2bbc3d987471b32378c099476d84ae2ab477582fd0cfa281409d436787a606dc69e82710c9a06ac30a87f10106023455683671dd60d247e041e789a60f4c426887503e217640f38d3d0c8a19344358619048a378c49c87091b0a1e92359ce4f086613641fc866b100a02bc71f45c18d6609e42e044d38bee106444686d70db2134c2da8d208bef1db433185f70ede290464c82190052126c56b81391296321a24dc86d1112220c443856b0d0e01d40ca85d9048631641b581b118ae144417188730d5e318c30a849a8edb1db443841cd88c207323b6c6630eda222215bc577056d1dbe136886109a51db610c8bca8bef17dc39fcf150db11ce634b8afb0b3e220c74188788bef134c2f584a917421b5a269c4990e710d8e31e836318f2134c72841d384de074a135c5f704d51ce62548e508e671a1c446819710e21c96179871389ee315a386c5c70bba337c29b46c1887621fa329c1910b061db2319ce6919311816282819285971ad41654603984e01d22fcc3f91b2917be2fc80748b8b242444685b3854e26ba2c9c2e115f915a657a8872843b193410e86448ab71a245a6454391fa1a4a281c8d306ea3aec2a0450198861c52255c7191301122635a8ba282f705ec03a4473800e001418a44058d7a133c2b4436b8a1a0c621acc2431dd9060e0c1807485870b0c4ee888685872d0c43c87fd1656220a15ccb4310f10ade26c8878841b15e47cd8a2103d107ae17087c483d3177432341e5960619120efc5010b6507363bd88e48373180c0d5877b0fd1044e3438e2b151903562bb8110812723fc2b888f480df12246724027920208346454017886601944828445087e23ec22388f5002e01bc51284a50daa171c0138909108223fc0dc8d8d06360fe41a48ab306d613ec276851b099a1f942f789e11b4e240a037c4a51b1a2e0451283f90862133478f88dd176628ec0f54027894a363426889fd06d613b200bc065120a111c47a843f11f6111400b89090b861aec35e8c1b09462c4200bc065120a10fc47d83f9088e23d42228433002e23fc19a83471366108425384a31836141c15488b30516035200bc01700ca2414483843f11f60fe422388f5088a10cc013806f120629d404985c70b2603ee15488b281272b3c17488371e0e293c15b406f8d4612aa013c065120a111c47a84d905d1005e0328905120e1a8c21f88fb07f2111c47a84450866009c477878b1c92129c20281371082240c47f85d5002e0d3c21884cd01f60454089806700de30b40408c1b0a1a06c43198552802f23ec1fc8065120a186c4e684fb0ad61f944048016804f1b7c4838065120a10fc47d83f9088e23d42228433004e23fc1a389b3094e128c4498c1b05c21b0403a83590c0a07942ca85c50b05009e0328905120e1a8c21f88fb088e23d422284330372073448185d501260b84449802709b2077a013c137094e019448286870c360ae43718c2f09860b8c49284ef07ba306c0f480270ffd0ae6421884714de1edc0fa86468127241c48185d500ca2414222843f11f6111c47a81b903be136427d861b0572210c4238a6f0f6e005e54e851b0c8e191400b809306550ae6481807504ae241c3518225977230ba0efc06505d10736202889314ea0b8403a82eb0606243c0ef873f058611cc07c41b980ca24142ac81cd0ad6240a0cec22501221c8a090c503033a37a2032c0651206301c5af887100ca240c34b85a11166194c47f84fb0e4a156c09089090d16215451988fb05721fcc38980750e1a18542a18bd111263a3c0dc87c313ae3a0a389c87100ca240c34b85a11166194c47f87250242242411b81630e26241a386c7250ca623fc2ad8065120628cc47d83210d2e16844598871007e110c42a812112120ae43cb83690796097c32e85c70bfa282c4838a4f0d462ac215cc44314de0ae4505815302c6171c03a825f12d20bfa329c06515f6240a304cbe100e90196331806510e115ee0d58926855b171c2ee8dad00e9019609080648187121436440b5818602d43fc414f86421a8c2ea86530d9219c47d68836824321c434c84510242114c47a41218142240c090814f11fe2cac459824300ea0ab45e88892855b0284481814f11fe048459588b3048601d46fd890707a610cc34685bb0fb22794508844d11f627ec4708714829f048411c80a112060f4c1a984330a2615b41568c11116600fc12180750af6185431a8631029e23ec30488930e1a241c35986d918f23cda386c5d50b76311c32246099b9225ac4f783031e52242c5528053138e019c5f68608829f01d43fe814f120e224c3598ec91e921b622bdc0a1120604841568c111166090c03a803f089a319c47d87fd029e) (ReplayFast.packedGroup 6 0xbdc288886b0102393c2468bc9100a27e444180ff1c2a221c2ea86d11072275c3d689e3034903fe19b804d04fe002c44581810052070403a8425104a0ddc1b98bad15ee0b341f3842f0eee2232047c4450016222c22088790d1a0a0c26c843710fe02a434882a50866065c35480ff10d6123452f8831107a20dc4f089ff149e023c441819f00ea03bc0d281811009069643c807501de3bbc12b84d909f6092c0e481d103360d542d18545110e0d241a585d50c3a118c3c98b5b01021da40418248811f21ac1fc8879050a0edc2ce80af0cda1bac777815314ee023c04040ff8016222c354868d050613641fc80ff00ea067c44182b5076d067e2f1816b1a662a7207fc3f901de3c6465d8313084103be14081a50dde013456140a9888a02a406ac01b111502a616f82d3088a1a344398283176e21aa048c78f0ea60d2c0cf8546802b0fcc26286ad06f61a1c2a186930c3e207c41088291436251c4e987df1ed2067463784d701aa024427187110f061cdc00a80ff01521c043d480ee81e31a1c30d855f0a8503562208dea802f005c43840c79a5a01d205cc05711f5028e62f807481370cf4792406b8e121ed202ac6d918ca12e201bc5711de60c8441080c714de1164663402d8c0e097c4198c268037134c0058889003621b401686990d2e301c50884330b1a221c44180d510f2015435c8ba1146621fc619803700ea171c4b04055801622240168c07110e1a6434b858d10f2006c50880d5110610cc4368e9d006e399a020c3931f2500de26983d3166e30cc3f680750fbe2f4456b886b024a3a32016c01b0016222401b86990d2e2bec2aa859f1106035443c84fb00821ae45d088730bf63a94435806b10e209bc168805510fe381c016406b974217ec7528c990e7e105c6474041806e002c44486970b3e21e400d8afb01aa220c2698a3310fe1ce43f689e91b1221ac4df8b3510e100de01b8041110501560058a331111010600588890d2e047c269826d10c2319436b8dd71ca2149c2338685053609ea01bc00b11121a6434b801b0a26114c2d4401b8016222400d8bc71119006e005888913ba221c26986990d2e2cac1288c110b4a220c30d887907a6113443f83c30b8e176474e80751742095c035400b89a6213443a8733008221fc763809b110e03c412888730036015415b8693103e208450d8a6f006e22343578c5d18d606e4441800b05c62ab41d080830f561c8a005c7330d26207c50d81b91106208453789d3035621347278c5709b221c443c880506420d9400580b9166100de39984d300823b1c43f809b110e03c402a82b70d2620ac4ff801b04a221cc17985c117b200da02ac0f100aa00e201bc03710e1015604d888709a60104763887f04c2209c3db882b13fe207c50d8a130abe006c078825110e61ccc42688750d5e3174635861b188231d433782e31c9e201402a81df1606079432585df048a2bba02ac25110e6213403a8d7710e2028c01bc86b01921baa00dc0f104a221cc0db84d30136221c020887f1d8e1ccc426887502a6290443880370abe098440f882b1042209c5098a1b0e82274c3db822b18ba31ac30d8c410cde0b8c727880503ee01d413882570b8e028c17e8c73042e21ac092801b090e0324168805483ef157c0ef8b0303ee0792115c4d31d8e21fc01c803782a62904438825110e6134c01b8ab5111900de15b86af0356054c3998693103e20a450d879d0372220c0b5807504ae072c0e48591006e21e41908b6481e303c45e58871148237dc76841e7848632aa021c1a1008503c604d868d179621c45208c9900522ad4446849b181e201204dc04101362f2c4388c9915c61cfc0878c8e81ab054c5f38a4110e1026e06a8883008221fc269873304ca2f644358487114e2ad417f8aad03ce026c43c836502a62f1206ac11f1e89010602080f11105010611580410db60b2c06a412f854a21c2020c22b00823c5c44340418b8e08ac289812f00ea0354020886d0e661a343208f8505560f541418433156a21c416586e918b22232155c12f00ea0104436824309a615cc06a8821104e29bc3db855d0c8e18540ed8a831119076e36f81da845704bc03a804110da058c06a84d31402127435a822b0bd616d44438a81048622347be81da8457280435a86d681ab010443680d5110e0a94438827919321cfc7348415147a280206ac87901e2220c020886d0afa1ccc26983d301aa209c3db812f00ea073e2ec8940825f04bc4388c99181e39a2097c041179503c60208cc11f223262020c68d09a6010408f822b0af604bc44382650b2e0dd41b18ea701e2073c5008e990826350446b412f89a6010411588790e66035441387b710521f7c40f89e1142615dc220811f04a221cc097888d0d5e186c2de8d3d07f20b8c2e3899f100a0d040c4853709f21a04751412f89a60f4c08f884d10ea2a0431e8dc91bf61854261886b00ea19146cc812f09c201ec0ef85df025211f43d9422b9f7a280442041cf86ea2b84500404184a221cc4418ab5111a010443c81cf1e061abc55684d91c9e315c15088710d06201402583370556221c11584330d66108404080750052092a155c2650b46394a0e7c04110f2098c02682ab035616440e742ab956a010443c81e7110e0134131825110e6223435784d311061ccc115843319ea1f9440482ab0b8e))) (q (q (ReplayFast.packedGroup 6 0xd9c0118c07151a20dc5278e7f117638d453587ba80d701ac17082df05d901ae035848d025a1a8c366883d106e20ec5198741158a1f7c2558439017e2a6c61b8d591f6232747a88105098e022c1ed873b01e501ae246812d10b20d9c52f8831107a20dc41d8bef14361d0456287df146612ac21c8c45017e2a6c7d886750cce049c082808b07b60884035402d8d3211440168afb03a60a1e4ee88c483a700b40e98afb110619040fb8409114907de0fb87bd0dae3a947a141d3805a2bec4cd402d875a0a1c77189dd0c820a1c1d7802d00ca0ffc66981d3078e3a820e9c67d0d6a1adc369829305221c2c0148ea501ad00b60e9854308fa0e4c4ee86b7005a1c2a0e9c0c5180e13ec0b58b2f0d2e27742aa88bb06423a0c0e987ed09be27a412a8e8f111d0ebe14389dd10d90a1e06a83af14662cbc20482a3113601945208c9915c60a1c68a440981fa0a8c4df8064878f03f44df43af88860a8c032802302c6301c01f8a3311e63a0c3f78717075d0a361468a40875f2b8c092813e875b28cc38c436785a60b5c176c02300c902ae0558720844b0a9c4ee8000840f0024464419f8b2e2a8a05bc27907f2231c17683c71ad100c61fa80b70811008e27a8031100a326427a8031033e28cc02b86630316008c57a8207110e006c44587fd0b91067e13c880300632cec018414f9c421e843f2823914360892018ca33193213d40188d15191d00c634b852709ea28cc02b8c99015e198c01882910cfa067c596814f0f86301c39880c713ae282c17f85c709ed067e23b84850db20eb20a7c031052219f434b85270a2611643318a3300ae10e427a8c99015e053c0cf86d70db22b54511803f0dda2e6a0a7c3ad029e0aaa018c5271466015c19086970aaa116427a8c99015e198c34681530aba0d9c5968c390f861f6442189d70a42149427c8665062213f401883af075900c621c8a15033e1c5456a8deb18ba175c018803d15dd0d9e3318a330d2e13d402b8c9908ee12141d6854506cd15762938a3300ae0c8434b8663087213d464c80af180e3a0c3f689e9165a300423b86030759149e51985e70d1a157429387148abb28cc02b8ce312a2198c64c84f51cf6121c21c80af132e04b422c89bd0fc61c5c3eb8a1b0d2e15747bf89728abb16a462082e30829116627a8a3300ae3264331868d0d2e17c46cd87a3133a22bc57d855d08b216644d583ad0c861c522f8c663193228cc02b84f50d2e17cc36785f08be711dc2428f890759015620c80548be32cec2f88d9b12b517c634685270e2a1a5c3318a3300ae10e427a8c99064217c476a888f119e288c67e88c90c9e0eb22f8cc99015e28cc02b8663007e2b546cd8a331356179e5718731117a0bfa2e4cb3b10f10fae19483ea82cb034c0b243af8baa0aaa1d6c88b134635ea1c9c6b507250d9e1b380d683c7078c70442158cf610747928eb70d8a0eb41d781e3042917061d683b1083902a612489a7015226a20cfc249134e02a60cf88a9015209e464c869914823b5c7b5814b155a0bc409a8429060e1a1404c86d30f35067e1ff8c9080eb067c03a40ef81de01d2016c02d00e90106020807483e307c47c2450b83e2142a125c24b00e916960f88e488b3f2c8403a455d8f9601d22a3c97100e915165e8807481b7036c03a45439e1a01d2293c91500e9081e103807489ef259403a44f5981e01d21c9c39300e913760f88f6289373b7403a447d94ca01d2233c4f500e9118e77b807488b3179c03a442f9b8201d220bcbf300e910565c68074880335e403a43a195ae01d21bacd6300e90d9e560807486c7252c03a4141828201d21aacbe900e90d2641f8074867b2a1c03a433794b601d2033c06700e907860f08074849b093403a407383e201ca189c1f10c1d0b462f98074859b17c403a42cb83e21832036c06d00e9078e0f1807484af095c03a419583e20652038c1f100e107b60f881ec842b085403a42bf8c0e01d20ccc1f10331083e1078074842f085c03a42b58bfa01d20bcc17900e9062e0c5807484b7096c03a42ab849226044d4829b0e4a26ac15a82aa856f00fc30542b59de22902155c9a7132e0adc15582b4856f1a6c62d8009119208dc15acd0300e90aae4cb86a3090a00244648237176a25543648f9d0b190a6e1248663134d09ee17584f70a2106be53781af080109c624289d314de2f6c600425f93a629bc204867118990926124888684b31cac2a9424980120aa446441b9853a1bba0d2ca9f00e9002600481a50372240a115c1871aa1074611a863880ab1b644db8054801303fc4d38009110e0a9c6478902801306940048902834b221c07f82be8303272c03a40ff910e03fc595899681ff198c07f89a90a26060448181e5001222a46088b3b12aa3a3c3e189d71d06282c0a985c7176a074207fc1811206079400488a91822198c12c80fe83030794346822b1656265c10c81a5030108ae5ec88a883ef1adc70041e5946612aa0dcca6b1e42396414c400994d638d400441a58372265c4d387c313ae1f1c4ff80bd0d2e06941288c110b4a1c544aa86eb1416054c0b585c703a301d452c8969171906e64d38b2b034b0a8c464419f823e295a0c0ce8f01ff2cec4aa40a99d4a1b5c35a86b71971023e0548691054a111422084370866065c346887910fe0a0c26c800b1116023c4398bb705d6) (ReplayFast.packedGroup 6 0xa141bd847588ea018a1bdc6c70dbe11f464c4091802e04f42af8689088e11141548bab00aa186c3518f730bba0b846cf8d310d96091411e883113c2286c0488c75185e1ec43e7812307b20dec264447d84f209ec0b24475802e10fc222843301720fe42f683510b8616bc20286bb1b8e0bd42518e4506290ff62688062826f00b4444802d01ef0a8c00040f3814212641fe86b7099a11d407981d301ed03ce0508499026e1b7407983e90caa262a13bc67304ee09d400c870083b3075c0ec8834874b05b41d243e1805a0002050c489005a02846fe87950ecd089601682a3044a0a0a06bc4fd0ba21472050c0d70142018c15485f681af11f41f086d70dba1e5433e84ad094a001406b829287c311f405084ab09520f8426588b304ca198432e858b0a7618fc11982a10cfa1b52265c0a100c60a9c2fb44ab98360a9c269447d8142018c2fb85fb0552084c385446d80ca2412235c43309dd11664f282070e6a0b8416f840b9ee622ca1d6c8cb032300b4103414f81a201520a3c2d7151500960128063028e2ad446641478d1a009403181470e2a008c51988c10d2e15541d6802d040e080c41c883b0f6e1f7c3318485167621b445d89bd193e2eba012ca33118200946fb88c504fa0a4c0578291028a052c0a9868d08b21c543578023075a00b41038851116e053c34c8697086615543098c1306421f943f68a4f14361e744f4880d0cc62a6c2058c6f0c6e0f4c333861f0c32289c63582450f6500965208cd7005a081c4368191119a290433181530d1a116438a86af1466230401183ad118a06540a78029004a0a4c34b867d0c261b645118c1308ee01543f6846b0fbe0f0e09289bc83232904016820700461a3422c871505ae1abc51988c102a61f4c0c888c50e7a3bd41e1445998862bd401487d30e5e2bd21e1cb0911750ede6fb8cd71f6a1f4a1d6c02d040e171c2ee85d9119a231408f86d6855b156438741ef910a15dc54841bf8bda018a0b4c3f908960eda095c44710d9028e19a83470145041e1198c5680fb186c1e1406b82a606fa031c07d08b205a4467888d00d6081c27b895b07a6110c236847d1362041c484806310d2261c24280c50ffa3014353899d0fb2202c2dd8a391a0e13842bd80550256158415684cb043a0eb203ec46d02d2233c0f7846d140613dc4ad846d08fa26c422c8169119e22340358207020e2424031859b16b2267472d807d095513de23681691686233a255c92109032edc02a447d82d211f400088cf0072304223ec68d08db041c2e2445982d2041c484888d054e198c0004409894e01520b0c2430bba0582203c3d3134909c616f8491019210320b4c1070fcd056653789d3090a09c4203816902b10f1e09b8054820f041c24089d0820f223439489af078e26bc0118481119e00b44d58055020e26740b185d9193203444c38439015e00b44d5869708b226c43fe877f081111660578f89167611dc6a5895a881316344ad408d837e02341ec41c1842e070432d4401805206520e9c1d311ed0f067628d10840b15cc62940e98ae20442056c6890bc61564548820280ab02b445080e91126015445586a504090ebe28e851b02da05743c243ad8e121f521b4c3d308820da2176c19108d90a362b58a6f13a62cdc48d8c0a850f27945378d2b0bc6372a0e6c1cd0af509a6282811f14821ee40c9420590d60aa444740ad815a224c074c055180622aa056c3ff191d015601680ad050e1a5c0748205115a1a5c01688a900aa22bc331886b0422011a02ac69908a209a40168205115a0a1c36f83ff00a90a1e50888a51466228434b858d113602b4447802d11520a1c03280231866198a102c28d114a081450842b7815e1402102c02d115202b4447828700ca008c12185dd0cc6158c14688a5056e1a5c2cc889b175e202c4f288af040a28cc06188a0856f0a34452802d11520a1c03280230bba02b444782430d46287c2618c3f11360d4448c8d4d11410a3601688a9015a223c143806500460a3462c88af02c6388c5278837110a051c44a428d815a223c14380650046058c01688a90ade090c44b884f0d2e163444d886b007e0a340df819b04f6331426f8011115d0a36056888f005a22a42b7828700ca008c12187570eb229bc40689910ed61b82143c0ad0782223a056cb2b005a02b445442699466228212ac51d12ce070e2b688ba82f705ec2a28c8e82f70ad436b86b50d6e19f4301802d095e1c0c00d82a908021c2a051c17b014503ce26684f280d701ac4848481119e00b40e1406b8b6600b633182690c822bec4418a33095621d4426802d01e61a8c03589dd10da1f7411b83670046137c032825505be21aa134c3ad180e00b414380f30cc61a8c035848504d2019401185e3143109a619084850d4603141348b2d1a261cc43e185c713ae3a0c0a9830709ee0bfa143c06b0cc603cc01686410d1a2bec1438a3309560a8c03288a30e2a0d9c15b8c99051a39ea15bc443017e0ada143cafb050d09a62f18321018a05ac134885b0cea19c44ec8e6a84d305ac2f187c70f8627fc4eb85231cd5074e4bf813904d103ce3318697005a190451984ab090a366c57d899d111a01ac2d088cf0546019401185e302c60cbc6a5406b965e01ac57d895080d701ac43c89dd16a101ae016868d0c8221e46cd895b0cc601ac44d82550e2a)) (q (ReplayFast.packedGroup 6 0xb4320811884b70754016800104b603cc12f80b9086a00dc2a0868708ea024c47f869307c620841bc89d314de171c610447581e61a1c12d80b903aa097c01b86b70a821b640bc83e3118a09942e043e39666294c074425b817200dc35b85c3015e02fc64c887083ab097c01b86b70a8203cc363822b08ea02e42e2848707c602fc12d80b90d8e19040ea80f30d0e0d940b1817b10e1171635b85c382f21b622d4c32117e10f8e07980b9086a1b1c320848707c61a1c349882113a62cb40eac1d511fd0f8e079802d08da26640bd816307c6352a26dc4db18710de60bc86dc84bf00dc35b854101e619042538951129a1a1c21b85a906f222ec11583d51042097c15288f484bf05ec36c86d708ee171c12f437984ca0de447a85c1860e32645c589ba86f319041bc45a9929a02bc64c88f5018a21e201bc4890a8203cc016803700ae16a46ad87671b160c842b88687088203a441089d314de17042e38def123614922e0c0e91042274c26d836512362cb22d9c58b163116a6632867d0bf60e5409bc293052200a465340378a82190401b813706f30de425341378a8200dc09b85a7805a260c2d0c2a7001504de0168541026e06ec4cc4137832e03cc016813708e61d9c003800506d61e0418480e9104219dc1d9cb1d0e1504de01685fb026e1cc459f86610b160a0a09bc0f30bf6136c0cb816b06ca04da1cac4b50db900de236885511e223ec60d88f511fe1cb4343839501e61b7423b83b3096a0d9401b81530e62085a2cfc5891f29166e132879e8b3311b461288fe8b0b130c34f457b8d0e31ac2b985d90486317400a87be8a67033c18b43e58b8e17740c18532858b0bd42a1423185ea0f9411882c486e70dcc1b6804d07dd12f667a883087cb0e1c17a806286ef0fe42e08a7086670fe450441d187ba0ccc1bb40a787ca029a09dc55d03a2151207ec0fd027512e607e84b8822b03f425e407381fa01ca038c0fd00e103e607e80f881b303f406c4055822a0152256c4ad00a9019e033805480db01b402a410d821a0152067c0cf00a903360668054821f043c02a4135826a0152259c4b300a912c62588054896b12d402a44d58dbe13522bbc6df0c7d15d636f863a80c71be4031455d8de2018a2a2c6f500c5150e37980628a771bdc03145358c62018a17dc2fb00c5149e31a806285e70bcc03145238c5e018a290c62900c5140e31580628a031af403144f78d76018a1c3c6bf00c5009e6468026833b3da40ce4037887600da140c2811855096e01683868383096c0e043598ac60d62106c243041913c62bc8e1a820b121c08243fb8d620fea1b4c57706d1073e2b781ce83cf15bc0f341218d16048226bc02d0a05115e1f984d6808b176422b400f801e0112277c4391f6113b63438b9689d30a8c10344d1805a31a2267c5050ca5132e0698db8893710f44a2449984b6126a231c02d0e05106e24c841a8127024c23640858046118a006c0850019132613c88e4896f002425b44c1805a37f2115cdd10455026e223809a81ff00b407f44ab845e215a254c64b0c8e0f4c2ee8958894f255c016895489432194016886283af075c02a449f899e018a24bc889005a221a23ec93f005a24ea23cc4af0b3d11d6016852a88371adc36c43e38b8e178c36b89ac820b02fc096810487130e245ea42f990fe0a9c47d42f585f2018a13ac34708aa0cd41f1859507f239e4570840508e509be0cb86a904de31fa071c0e300c5075e25382f483770a9c441401588f200520a1c16309fe075c13a8cad028606ec0ff42ef85de195a08bc11700a90e1e2368c8f070e26b21fdc5d11d0d0e1e2448a3118d10dee441856f110d0aee60c8d10855b0f9c5d4428f975601520a4c14905760a3c7c342958a5611b213ec1390fc108ae661802d12ae15d44cc42298552221a0f1c57d03c5034657383350a0a13045708e5107f621c40be81931cd203420a0c36302810856152853883ef14d414a831b015e30020f1c2a910f107564cd81f7191d069e154888282f3128402a416587f61adc0c940d188d2108a063c49f00a90286340836b052600a4148409b88ea026c2228c4901a2125c6c580c70a0e02844ac8433055222ec0c3822b033e106c4aa853501221612063c17906f6111462480d10136125c6c580a107f210cc06381d5054e0aa400b88bb14e605940ba81a6818f2544050895906f6018c343844518920344253805506a21a7c26184e9054e005c048895504f6031c53a890d05aa2a34182883105c636da0bcc67d0d0231241fc82a70326005a068c0d10136312421982a7002e37dc53840d198920fe4219802b0f75028604d8c4907f2111421984a514e200ac08f899f1251026e2198c4907f21114202895109460e241c3837b00c6026c4ac82a7002e3c942d3841d01a20c6c05081790bc62a3441b8a4f055222ec0ba8af50d8a0ab41144179989210cc22282a7002e128c1fc84f51e49028602a827d12b20b8416c8179121a08540f1409b886631241fc844509460e1c050809b083911d61538016880b128c57541a7834e143a1bdc447088a10cc268837b189217b41a8840508ea125c2518d8a88eb26e42788aa5121e18d437b44058d7618c4690437b888a134421f84330b86101433d86bb08620dec23984a3054e02e21bdc4ed07ba3adc5664091850a0dec048847486f7) (ReplayFast.packedGroup 6 0x18606282150b8100c624380bf006201822e0c0c50b4200e445940c581fe11b406285c10a56170c2ec89e3149e20dc151888b1022171616287148b8700b46c145c1818a11b42d9c2a30035031607f846d018a0eb42ec89e3149e20dc2d988cd05ba204439a87150d420bd411645b3818a232c016859f883212e401b40c581fe00e42368001032217644f18a4f106e0b1438a88110cd6222c0628ba6858b0e1c17a87730589130636b84d102f21302012c025119515b62f1836887d7178c170848d1b4639fa0fec4b30db107ee16e8d9c816313ec74783210f8e1f0c3a089d71d06146c0fe81fb0209003e27d856b0bb21114096826106d2207c41588211052209c0ae89e10e2e274c53787df0f6e146c4da866907d60ebc00780b101c90fae1f58c448a93023c1b443918bc60b842468314835f10dc0d743698ab21a24555434d8d26270c57841bb93a610dc190845714de0e4424181ba807b10dc2b5832107a6115c1b48361007a0d3449c878f1092087215fc327072108ae15f822a8a8711e436b8b7d045514d63db81ce89d7149c2a14055895a015225cc6d718ca16d416544b78d1a03fc2b584b6882b0dfc20a44b59bce23ba20fc2a91199105625a84150d1a107a010c523004112d620a83631981128e27b85350a85127e688844909d511462518766883f0d8c17444158cc60d8c1dd427182ce15bc2ea8270870b0e1c1c243f18b1a1a721e1c409029e107a1bec56b0baa0c5217dc2e1087e07ac24886670629094e0d482fa816b29bc21f856b0baa152405a851a84570b4438541c389a6222a0ddc43b064215c461085250a36331c00984ff10f61bf43a68170821b03fc11581c3040d03fe086825306fa15b41be849f13360f0c129810d11fe0b7c0dd8999005a03fc4418b4312a2396c1798bb508290f362c4859f18520f32129c1bb06fa094c1cb899884a712e41e1810d11fe0df444180bd12a2127c4cd84b50d460b7c07f8253182225f41a8843d1c621b0c1f884510862210c63b44b58b660dfe1bf82f3121e06a425d84b48b67043447f88c50cc60a944cc456d83762664441804701fd0f0e2b6837d0602127c4cd810d11fe06ec4cc8883168600b407f8a3312a22ed44be85ff088612145ee88a70fb20f0a2b6c37d021a23fc24f899b06020b742d986a303760f1c4cc8b43005a03fc4a88c11176a15b42b088311b3e286c11c8b49185d16ce2d3837d821a0df447f45a9810204d470b45a7878e0dfa2b6c10d11fe127c4cd82dd176a2b3a2aec25705f90e3625983f91702076c06786b7118e0e322a8c2f3083200dc0ea88a70072149c2a7c68f05fd152e34c842b03a90786398820f042e0784033808089e712b436e44b587fa075224fc49f096a12e60dd8998896b198c0168997021a011c441449f883207540dd8e6f13310df646282a31105093635b8b66837704340dd88fe834f127c0ea4069895a0f1c034417587420df4126410d82ea04344cc81a7118911d62af861b04c22e4c0f4442988c21322213c14f18850dfe5e4847486c70bcc3894301874204d41b18c86856f04d4040424d85fe0c04126890e83e300a464c410d8cc60dfc147810d133600b44cb802302ea23145da897d0d321a5c219855503e21214011868d02c20f4c40589a517ba0d9c15b437f821a266c0168997004605d44628ec110721edc0b081f1967625420bac175148104360868663004600b41bf81f1146604dc33e842686ff1b5c36e867d05260dfc09b44278db2319425c410d84f200b44cb802305260a4473d81750296231412184f302f212d4086810f1ab60c0435a882d0dae245c2e385b5084e3aac21444278aba109c34c442985c61abc62886990852231a279c291052605d4462814f0d8e3e0c54b813501020bc4389405589e62fec02a4175830a05d43fb42fb85f60a822a0c4f70a890b9e40f8a1b10521f7c7b482e68827104c1a08d411c510f3628183790232122a02dc3cd00b514361fe854489af383c25b89990ada255a245c5030a8511d6179830487c7241c1efc2a711150dde2248376852f19f433d8296877f112c374893103b50e3e0a7838e8767203c1d1c1751e010e3e2048b80870b0bd42a24007800a11cc00383190aa50de617d8080868b1a8c5f24315938a1a4a177c58b0356072a14fc565050f1a1c3518e70835f06bc547425f8ae60a1c41083d483ab0bcc2a241198cf2140427b84730a9503ce00f84190a0600de1798542803f00dc1a7801f053e23da00fc03715da03cc35b80370b121b5c2a886510a9e1434016801b071a007c52082e881e703cc01b85890b0e0d3c01b40f381e600dc0168589123a0d3c00283df0bf6007c2d98a4105d2006a079c02d071e0dac18a8801070a2c7472882a90e1500de01b8b7d006e046412d846301e617ec2f58473000a001c1b581d5103639a415483b283ab0dac18b86d3032503ce01b80f308c61a1c0ea802d0dae1b7435a8477095e12cc6c58d5b0a2e006c074812d055220a438587df1cee16ca12dcc1d095e1274658872d0dad016e2f2848b00b60c7c1d141198b4200b432083bf02310756079811f09ae17d42bf89e70c4e0bba01bc54104be075412d8475006e171c15a834501e6065c0dd857101d205ac2d4403781e6097c01b81d504b611d40cb854106f217042d383e303751706703837888eb)))) (q (q (q (ReplayFast.packedGroup 6 0x1a1c22285590d2620845378e8312b2071c20f406381623264058806101fe035463e844506d2171c36e810f15c50186058800d01fe11f425084970182269c103806100c61a8c170848d01760abc38a8b091886129c057803f0886182a031c0c100c602c2030c0b101820184363828f055501861428061015202e40fe814f0cfa0a4a060c497094211f400680b101fe00b406086a301c20b8424683e1055e039c4c180bb0e2a144462181b11e6902ee07f800d05c22a3441e87650bc6058c1208837149e1d044188a1b17de12340968143159209cc42280bb0dfe08ec39140e781fe00341708a8d106e293c2f18439017e07ac3388d2b037a182a070c02d01620384147898281c30f84058800d01821a8c07f85e3005a030c11b883712ae293c73f8589069e161c07040c1816201842318c9109a200b426086b51c8502c60588103192e240a058c15d001a0304343868d01fe039c48180b10d460b84246875511ea21c400b82e902262bb2058c0e7120623c442a80c1001a057434380ff0d1a241c07984fb0ab221c400b812d05d21a4c128881f105620a441384b514361d043ef8c6b1bda049c058805b01f202ae16a800d0d5e286c5f780ff0f321c1413b881704420fdc05587b301d60402093c0f304ca23d42d18ab9001a1a1c07f85590d2620a43ef882114de207c4f0836901ae171c2f286610cb20f2c30a812709c903e631083fa81cf03040ae80e7054a081c07f800d05b61a1c351848d0eaa0a941538bad01f1057e153800b07bd024e07f855915da024a0aec10301821a3416081031206099409dc2ff060e04d4556412f8906179415f41279452156a081c00d01821a1c07f80e70d460b745d68a8d1062286c1528207179609942c581ab05020bbc729819881f321b4576887881cf030415280e681db0a9c0e140e78182081c2d08225111503962958000818302f4236802d09d2125a05ec295025d00361b1800c80330c840ac400d8182003423682a9001a00644594089870e09fc0848af9046211c407c40198032095c17982fe807327c447784c307090036060815d0072105407f8019054602f415382df025a123409d85d51ece1b4441e87410206000407382f30112003438a838714f10036153848d05be1754368883d13fe000405e812d0e82298c0818831032e09bc5ce8273024e03b40b7815f1d560032044c85116862162006c48d0baa1b4441c87b7107a1c5c41889e11ece04b437d871d0112184c34e84331b560034072408989f628dc6ef80890fe104ee153812f83220002060c0c1025e04ea062c7310189080e4f28a6f1ead04ee06080ff007200642368889092e0c041388e66818300e400c841501fe0304246813b10e221b416f82570562081c10186a9096a0bd417f420385be065c246875510f2080c2ac82548563065c047837c84ab023c738413b80721054060848d01fe006423682df027621fc426886d1112125c6dd85d50da21a6434b8879107220ec219855507a61edc3ef8ba509c208745ad84e7023a1fc209dc039082a03fc4368889092e1ff415c40dd8a461962060c019018a095c4364041851e261201cc363018200e402083e2818300e406e804180321064020841907262df423c8c1b0aa20a8c2a1403982ba00e4483888b054e03044c24039827600e2115c2a9003504ee346801b0aa20ba201cc01908da16cc01c841905e60e840ea84eb0a9d00e601c8419119600b469282d104561b64232813a8407140c39883cc83e732bc1ca8c1a83cb168447d41c9979622ca0aec019060103867708c9881bb28cc4d640c1935a222c4d1869680c7269c05481e480c326b401689a880330d8c00c80c10a72018c060885501fe006403084151166037448385e305c21234368883d106e1d04527801710e236ac09682f30212166c25a8903096e09cc72d83d11b4a0bec1d740dd80c60304030841501fe106407989030bb221c417981ab11ca393c0ea84eb0d061ffc040851f085613640a980291cba23d415e80b880c7030400c8539082a006406080e1120e03fc2f180611166037448184b7002e0bcc0d585a911ca393c25d88ef0d061ffc2d286a904062bcc41b8665149e147426c815311ea2f240e4851f0ffa007404088fb1cbe149c215806281bb018406e40e18182006429c855111650376179859a8183030407f816b032e00640308415054e023c5e5888b05e6178c16e859b096e0d32060c5a1003102ce28180c08033171407f841500c211b405980190a560b3c2e185d9048615bc5c486a916ba0a8c1e98b0910f1030653a83cc8167006407f846d02d6018420a815d10a2232c1d688cd0bb20b1438a8811103220dc41d8a4f0fbe21b472580b301ba030407088c10d2a22ec12a83d310be117c3fc415d80c23044000401980c203cc2cf400f8bb2156427d88671116250c222812d001e09841b483d30032207c414882702a605745f787df0f6e016c57a8d9908be19a4322864d043a29a448f861703e626243d98123056106be43681af10fe053c71d41af890a06ba2e0c5d911162334222826106d220840a98299029e35ec4c2828d038e25622b6c0571a2e203a062c2ff018a0c1a030c36300c1031609a837880c3105407f80c50ab21a2403085c1002e241c2b68391015a058c47788b30b530bd417b85a88b830f7c0b5808f0ad9) (ReplayFast.packedGroup 6 0x17640b585490b42018a01fc03f0cc602b400686a3008203fc02d856f00aa0f4c69182d70e2a0b840648c59036e09e41498a41019a035c28840558192003402d804101fe02b462c81b700aa216449180110e2a2bd42888c430052035e0d881948193010400680ad0d4603fc02d856f00aa11b416e80471a460f4c43c40ad807e198c01f8a33007e02b4006804100b6090c07f8163036e01542ec864100ae1e8461989590d32290464c850b0e2600a40758195036210b42a940c1808e222a03ec0470035016e01f8663007e28cc02d802500aa015c03e8a6b148206143dd407d8082016c012803f07a6304407f80410bb201f40064099808e21e202dc03f1466016c331803e80b711b401f8055001a010407f805b01320f4c7578c1111822dd453d8b34813322ec4a68c1101920944335871480b700fc006804100aa11b404c80ff0bb2016c1e98eaf182223045ba8a4f101a193411c813a80b7010402a803f013222ec02d8c108133190407f85571822043201fc00d008203fc49f8865013200fc00080110e2a03942368c99148214440a28f34807f026402a89ad007e02a625283770db900fe02080010486026402a89570c82135c07f85d907a6193440a871701ca11b464c814f1112145c01f812d027d026602a895700821904432893f001a03fc2ec898301521a8c3fe80c108da00040db8c5902c6264400885ad1dea293c38a82e1106e20341e386c903ce11dc30a851105d62f340d982fd1dc2020404c8116818305ac16e8ef4815301540208641135a030400081b70b5a02a42368a4119321c4c01480eb179a2002054c05512ae010407f8983000230cc05440c181fe01544ab89830642010432084d7127e00342ec861b09f6282c3f287ed149e27844f4880d16aa208c69e819b0002090c32483cf06b6144438a83fb052a326413c80af0f9a103c09b83f3092502a615181c280ab015400680410182015407080d700ab01541a980ff00821764006893f10ca02a435182e10e6a20f441b88390eca293c3db80e707fe00040b182430ade004465681e70ec607fc67d8525073e187c02c876082030034351804101fe1cd441b8a4f0bb2186c27d85571caa38cc69880f98a3605b4122832a81e71a8c5cc86e5098618545ff40a9801a26b405880e719de02a4050816503b503ae0208641001a12e411a86b50ae9039e02a8c9101630a540004055801a010407f80550d4602c4073839708b603ac62c83f081d70094236816b05ba39541f840e790ca24fc0068055008203fc000801104f61c5205dc0ff0082155c006861b0bb21f94404883101cd02c60588041001a03fc05d80b101af035c5a1802481cf388c29e8ace81af01040068b4319a102c605880010a560a3c23640b1808201540068865127e1a8c07f85d9130612140618831106e20e441d8a1b149e1edc3ef800102c615bc74589631a5632b412381e701ae0f44338861f15de222421c853f1a92067202ac0b100aa038622d869880ab02c41e389ad095a13cc36c8f8312de0f741da80548163003402080ad01622d0c01280c181fe02ee62c8b08816303fc020800d015a02ec2ec80b118b2090c5208c991dc202840d88f6b069e14442a982e30e2a185435781e718c63edc40540bb8ade155c0128c11016300945358ee11e0902b6020800d008e0352054c0ff001a010462c800080c71364466405b81fe11b40b58197001a01042ec8eaf0c3613ec710887707ae0f443f2823d13c2286c6d38033061a19bc1a5878d0f261e1c38486ab098e31d2020c04100b60a6a030c32117e23bca02dcc9700830184124800d00c21a1c07f80b1008202a402d86a305c212345c18755106e20ec50987df00c602b42228f79022627c4460818f117502b603180ff05c200345c188311436123434386a30eaa21fc056886d0ae6081469a843309f221e42c48332815b0fac436406381fe0b84006848d0d0e1a8c3aa8063088a044c6de80ad15da345c3dd40ad95da2532031c0ff05c2003424686870d461d5443f80631b7a39a4055c00d10f2112c0ed834f0b61018e13280ff05c200345c18837149e123434386a30eaa178c27d855902262a7428d843302a60c6c5bc88791cd2168c1d1405b8152018405880d500b6015c15488cd19a612742448cd3095e1c2a02dc0d5016202a40208061001a016c00f8dbd0ad9016e222800d025a1a1c07f85590d2620a43ef8ded09f6207c4f08033104229bc41587411436209c1428a6b00c6326452080b91146345c52681530f760c2463580d700b602aa031c5a304ca018c18383e701f902a602083ff192202c2031c265148e198417f85b5046a15da020c0b100c602a40208c9900c202c40a7894e808302c464c80b100c202a42228063008203fc0a780cd125e36f405687a7122502a605880631932053c43f4063801a010435180ff0bc6018434380b1086e121461180c304be15542ac85711062286c64c8687019a0a043e98aed0f750106058806300820a1405c814f096607f436e8625052d018e0318c990161018e0068063003e018406a80b11af636f420f40638152018c03080d501620a64739841e8153018c4a1806101fe1564006868709f603542228693103e2784019882114de274c05880af1af631bc0548163119a071c4ac8a0b0f9a0fd41d240a9816235ec07f8061001a)) (q (ReplayFast.packedGroup 6 0x1a4c4108851064211fc24780b510d900a6022800d000e1a8c0208641007e12dc34380ff0bb200a4015834515e611dc1708a6b029e38bc40d402b808a00a4007800d000e1a8c01f804101fe10cc2208447013a0b8439a805b1c720fe457a82790992345c0d582f1100a0dac0a8850f03d900a6022800f001a001c020803f0c8212dc34380ff0bb200ac0f78693104200a414683bc805700fc015800e80b720dc527883113c2001c020800d01fe13ec6d383571f49011601f81c9001e003400386a3008200fc32084b70d0e03fc02d8069001a001c3518041007e190425b80ff0bb210cc00b816b17860b741fc81730ce61cd47358837015e293c022831b084101a6007800d000e1a8c020803f0c8212dc34380ff0056016e0f7869315e600a416e80ac8057111c360400f801a001c3518041007e1a1c07f800f0056016c57982e1051d016e02d886d001e22ec015800d000e1a8c020803f0c821a1c07f8433088a02441fc838f031a16bc22c84c304f2210c5cc829105c63dac0ca405b801e00ac00680070d4600fc343804101fe016c57982e10141016e007802b00d2016c01f80a90852026a054c00f005601a402d842910f102760a78e650785016e1ff8285000e00fc020810100b60b8416b8091077101a6007802b001a001c35180410c8200fc25b868701fe01a404e839115e602860a782d7084e359a04ec44510f202ac1728e6880d3003c00680070d46010401f8641096e1a1c07f85d90c3613ec05d89e11436369c411803318ea30bc1a58223098e1e4c384824508ea34e422282e1035d00ae007800d0082190407f85d9007e12dc003806300d2230443688510d0e10fc1a2848f09da208423f80b5063629bc01586a315e60b5c45a82fb078e22ec227834f0a220bac0d982fd010202740bf406980d225342148069001a010432080ff0bb200fc25b800700c61a8c05d805b086633d2034c00d0082190407f85d9007e12dc00380630d461a1c03488790b720bec57983c705ae0284084890c80d3001c03482e1078e10a4050c00d000e1a8c020803f0c8212dc07f85d90c3613ec05d8a1b185e0b8c17e823908ea07a46a3880b0806082a034c429007e003400386a30d0e03fc0208af3086612f439a400f807e01a40e483ff007e19fc050800f015101a601f8069039102a6003845501520b7416b80ad821223ba054c591001a001c3518041007e1a1c07f873515e620c441b8017035611844f08a4f1dd6381402286831c220c6c6da84208143001c020800d01420b7414440a1801a001c3518041007e1a1c07f8af3011e005a034c00d000e1a8c01f8687008203fc0508af300d216e44a640a1808200fc00686870c8212dc00382dd05ae005c4778693104229bc015810880d3003400386a3008200fc34380ff15e6005c5d684d880c71a8c3438c2300ad00ae00680070d4600fc34380ff00822bcc0fa8474801f001c01f800d01fe2eb400b805a800f0104006803f0d0e03fc00780070552070c07483d30a6a209a003c02b000e23347398a40800f003c1a9802b0082003401f8641096e1a1c07f85d9000e070c22386931042274c537806300d202a4460406980c2246c61040638056003c01f80ff008217643208a6b051a015c2db84a519d21b7433d84ab0595001e007835300560104006803f0c8212dc34380ff0d1a176407483d3104e00a43db86450c2a001c2d68a4119322f342004007807e03fc02085d9001e003434380e9104200ac5358641096e0f4c41387b70c8a1854537802900c602840b28c99035602dc11786b5000d018e01f80ff00821764007800d0d0e03a4410802b051a37cc52040558082003401f8641096e015407f4029904e1edc4108a6f103e2784020800d007e190425b80ff0bb20c92007c03f001e00a415481c28053003c0158029117623346778c9104f601a2014c219001f00ac020800d01fe003c62c802910ce250c4ac8063069e015c22589fd03b611bc1df4029845600fa007c02b007e010407f8029119a2564214800f0b8100a60158041001a00fc32084b70d0e03fc2ec80ad1176290464c815300521f4c0a5814510da111434983691386207c50d8f6b069e0b8c12c40ad808200fc07f85d9148206140a98a6b003611141b484d90f75015630f8952805700fc015805506e200ac02a821911e22154020800d007e190425b868701fe176422080e907a6207c414882714361e743ef87b71a7a19a40e7821d0c9a191445982390c3204244778c6b015a0c7c49c8360815b2bbc75c84e505c629b202ac03f01da03fc020800d007e1a1c0b58641096e176422080e907a6270c40f88211052209c50d8a6f0fbe1edc185804518e219a410e831f054e0f4c4268aef1b32046c3a18de30f6500ae01f80550a7200aa02dc00d007e1a1c07f80410c8212dc34988270f6e208453785d90c3613ec1b4864701f21912015c055116600ac10c4055805603b401f402b8082003407f805518b2016c42a88f1120e23d403188fb071a0fe40ed844b093a35fc01582c880c7010412180ff02c6003401f8641096e1a1c2ec8437002a0f5440f882b104220a44138a1b0eca29bc09787df0f6e15ec6568cfb0a4a0e042788669039e0ca43af861f160e2bbc0ee8b610401016e152803e80ab00fc02a88f50b42256202ac041001a0a24020803f01fe) (ReplayFast.packedGroup 6 0xb7c20680af001d00f600c8889006b0064003804508da0a8c018c0191466000200cc031054e006434682830092023c142800d0d0e019c07f86a3091a0b7c7bb87550ab212dc576867e8063002c05c8049000e0034021803105523dcc023825b040d00c6024800700861114033800d0d0e00c424682a91ee622cc023890301260d1414386930b8e0b6441484b50fbe0bac08485110b7615741aa82f7079615dc0408097038100c60038c81120d007e0a7847a802b033c40240138962031c728400f889a0fe45a9842108ee0c6c6ec400b801e01241ff8013002a007c01882a90016003a018c00f00920ffc00980151992007a00ac049001e10dc006868707fe03fc003856b0d2620844e9805f002a22dc18786cf11e1005602f805b001a003c34380ff009210dc2b58693104e1edc414879d1042274c40f89e1002a00d403b88511b4e136401e8858802b016c006800f0d0e03fc02484370ad61a4c41387b710521f7c41089d3103e286c00a8067090e04b405f8c4514ba2e945b489b50cea0ca47b48061160e1b943be82230436087c6368647006214641e44061801a003c34380ff009210dc2b58693103e286c6358c5d002a017c41387b7000e1fc463687b280bf016c154800e8033002c445400f8092004c00780070032008c03282a300b7006c009888a8033001c02d80491112004c151800e8027001c00980190046019415180ff0026001c00c802300ca059c016868d0092121400686a3092e0dec3fe85d51bb221e40618203063620dc4058a4f15a6259c2c684f908a6093c1a78615158e0db200cc01300be0aa4024800d0d4612143438437002603fc2b98e7100320b6416f800700c21cc41a285c710e221cc0d282eb05fa03f4402818b01b5006600982a90092003434380ff002610dc1ea881f14361a8c24288290fbe3da441089d319b627944f08573068a17842e78979109a0acc00c81590b1e1e1c17385150e921ebc51482a510e201a40418aad0102315c58981b280d30f6c65140618092003434386a301fe25e4124405f80260124242800d0d4603fc003893f10ca222421c8067017e0184034864100da1f7436686c3107a20dc3ec8741158a13bc082840f01160f6c3da871f0652017a036c00700ce0b7c02dc05b08d901a64448049001a019c05f848501fe018421c8865127e004c35186c7134e34bc151856f0a7e03d4236866707e61f644218f69174a1c4c5838c8280cf001c1804063955a02040d68c5680c3012400686a301fe17841938d128027003435183ff009203fc01480130d0e25e202dc085148101563518c2f0b2203ca024c00702e901160118c9909ea3cd2021c871193213d47344041819e203a019cd5f11ba3632009c029000e004c43682a70815004e10380070e62007c2428029086e0034351868701fe01040198571064203a41b28c231042054c2e389d313ca085c66d8b2d08ae02bc009858f082e1d3c43881711d1e04f403687fe806700a400f8041040e001c01986cf11e900ce00387310b46010c5768485086e0034351868701fe13ec2ac8c230d26171c2e785e1103e208441489e113a61f7c0198cdb05ce28a42ad86150c46196c57783cb0261010e4388ee71e0d01060038485086e0034351868701fe060415380410eaa0a1c43c855909b1010616f82d3026a0714439401f840e007c133403f95ba00ae26a8430803f081c0148007007e007c466817b1165007e103800d0d0e001c07f8a59003e0d4c074882113a60104433888b120e00ac74784171dce171c6bd80cd042e083c0a6806700a20cda020c00d0d0e03fc074882113a60c842b88437000e0ad430184db08ee05ec0a9840f10e202fc0bc81e103e5007e0038a59086e081c00f8959120e168c20b833d003a0eca00fc00d0d0e001c15a8603003e11dc0bd859911ea20a42a387df0796139c09288a6807f057c014402b81fe15c45378007061606ea014c00d00520eb40128cd08053003c00680070002008c0c88029008e21fa014c0070046003402382c2801f001c0008023001a064400780c080230adc2ae400f801a001c011807c800f003407f803f0d0e001c00782a50022081417082d700520ffc01583b8805303fc00781630082003401f8641096e1a1c2ec802b10fe0184014402b807e0aa40074029801a010432080ff0bb200fc25b80070052018c343800f00220f5441387b700aa3a2c12f8163104229bc1ce8cad061620ac3ad8c59048621fc23f87ab0ea21ebc0d0808c8053003c10a803e802300fc0208007001e03fc006802900560aa443a884d002221cc2b482eb1ed618ca015c029001e001c0208641007e12dc00680ff0bb2018c154887f087600ac00680410c8203fc2ec803f096e001c0148063078e010c16b8433001e316443c8873069e144417581b103660bf44028081019a0124052829919120dba021c041001e090c07f8163001a001c351803f0c8212dc2ec87350ec6348c69a8d39055220f41cd808b062213f427f861f109a1d941ec801103fe1ebc3ae81dc805703fc01f8041001a003c62c824302c6001c3518641096e176417085930ec6348c69a8d390eae0e6c045805909fe187c1ec87b10e361d4c0214029807e003c1528016801f003400386a3008200fc32084b70d0e03fc2ec800f008a00a409581ef068a2bcc17083a90256))) (q (q (ReplayFast.packedGroup 6 0x81c2af85dd08ea03c42de8261068a091411e81230efa284c23f848f03be1eca00fc4090032057400f40c7802222ca009c013019a00c2040ca7501ba0202059cc9901ae35ea009c0b107c6003c0098437018e02cc24280eb05ba0234153805b10e61aa425f80f78012099409780d1100903ae0078013090a10dc06380b311de169435484bf011a02a600480a9019d036e06887fe819f0994068812f0ffd031e00883bb011a004602d825702e6072c14e81a9155a0042059c0b3016102e607b846c816712040464013802602cc64c80d71f2d02ce2978013851e004c053c08d0775013e2e385dd027e240a020c6790d0201f47884013836e0574000804f002601040b44013814e057402d805f01660b7415380150032004c35186a90b5221ca009c00f08ee004c25f8143001102ce0ae805b003e006425880c7183601f405687fe814f057402d825702e6034418c80da809f1114027401982ba017c00c404f802a05a200cc14b0846027418b400f827a0064007803181e62902011c0b902c50066058800f814e05dc00c803d014e03ac018801904f2003c0b382f305c2315c0d981b10232013c01180cf121e0a6c02b827b094617742bc849119520bec4f684dd0e66045c2dc8314809f006413c82f318ae06c408c816705c2003c763848d01660aa43998879009e15f424586a11ce104663e981f1148102ce0078ec705e6315c0d8827902ce00640b280b304923b0441b8a130fa615e415487330d2500c600c8031007b107c445403184f2059c00c800f05c200c44af8491023216e41438c970079046613c816705c2003c00c895f09220e2c4188a1b0d461a1c098816505020cfc09886a30502059400c87d2806309e40b382e10d461a1c00c800f026e3b1c7bb8b830aaa20c441b883b14362b143ef828112be060401881e310da22ec05f85bb06ba3002018c165006103ae05380cd84f20a4c14880d7019a00c619f8030811f0f6c3c4808e814f0064046c2e91981017608f808d00b901360a28073009a029a071c11f095a1b62014c0770051033e09580e3026e140c0a781188173054c7214097823e319408f81530db205e460d406b8bba07ea014c0b90686085a007c029001e01ac08f817b050501ae007806b019e11b2035c097001f01ac0074097823e05ec04b40cf823e0fe40c4409782ee0dc2042c083019e2e1a035c0190505011603680088087026c28b8878807b35b41038d6d0755003e0078029824e280a007c029001e26b40808cc90079003e014827902ce010c1798c57036201141798c57036209e40078167051e0b840358889134e255c79a85dd1a22396c0f88023062e128c0758451084501ae1798c57036209e40078101007a0a3c02782a91cd2127a027cd6d04f2059c170848d055221e42038886808b09e4007815902ca0c5c0c484ab09ee0c4a021c0290086013c13c8167026e0fe404b8044809f1a8c13c8167051e0b84080803d026e1a1c0c7804f1ada065444388790bba090c0068d231a7220c441e88370c2a286c3ad8a130d2610cc1af83f900d602147348097812e06c40a8850f00c62bd403f81ec810b3444042817480d7040401e813705021534734819b00d634420cac101055200f20c7c2e1026e12345c182a91072221c3db8161041a21e430a813117f1001e2098006831b0f94003418b999a001a0c4c605000d061e12e8006830b1014003418384ea001a0c0c1f7000d05fe495800682fb067c003417b8bf2001a0bbc269000d05d61e0800682d305a400340a38146001a0b9c183000d05c67de800682df0dd4003407580ea001a0b6c42f000d05ae386800682cf33840034165899e001a0b1c26d000d057e108800682bb05dc003415991b6001a0a9c861000d047e08f8006829f09ac003414d868e001a005c00b058d052e2088006828b0a2c003414395c2001a027c04f000d04fe7dd8006827b2844003413b85da001a09bc505000d04c62c18006825f3d94003412b8afe001a093c581000d046e2988006822f24f400341138996001a087cd57000d04367b680068213126400341039d32001a080c3c5000d03fe665800681f3119c00340f58a52001a079cc19000d03b6488800681d70cec00340e99082001a073cbd3000d039649a800681b72a1400340d79bee001a068c9f9000d03265958006818735bc00340c199c6001a05dc00b196902e63048006816f235c00340b58a6e001a056cae5000d02ae1a480068153002c52440a58bd2001a050c2cd000d02760c48006812f05f400340938b2a001a048c339000d023e005832c811b180400340858a5a001a041c341000d01f6283800680ef17bc003406d8b2e001a034c5f5000d019e0c3800680c30cc4003405f866a001a02dc59d000d01264ef80068087010c003857f04f2338428283ff041201140be81b1179a05442878af50c5a07b2022c0071e6a0aea021c00704f2338414783c5007a325c00386870afe0b845c1883714260aa406888790afa044201ec3b7000d00d6520803199ae001a014c0190581008e28081a680330734003400f800e14142bf850307120464503400d8bba0b84567400b8a26001e003800b003200344c1802300ca01243bc8028801b00c400c8007008a11b42d9800d003200f47b080ff000e0114236803102ce019c0248035092e222c2ea86a3091a) (ReplayFast.packedGroup 6 0x139c6cc8253049611dc261868300a210c4042845c8027003c00480030086098441487df000e0bcc344890711ea21c41e985bb090223bc0f7817304ae0bf40928135056e26f451c824b08ee23ec042805080130024009846d0b660002009c009000e047c0138187003600dc0ea852108ca16840c3806918360e9c0bf80fa8013002405e400b870e08b2004c00f000e000c02180090026009c00a867f0aca0f7c00782db0d1212347bb8693054a0c5435088290016171c0ea87df02fe130c7134013803e042c00382f30025007e00382f31206004e0468003008a09941828ea7056d002600480030086001c009801502160be40468077000601140b98109009205b41f64015801e1a24001890711ea21c42b28693104220a44f287df14be00e2009c00705e6000c0218013054a03141034013801e1a2400188f51206159403b87310d260c0c4148125056e1f7c291865d0a760f2c6cb400b854e21b2003c00b000e0252005c0bd000f001c00585a10511002e00385a1023e002a003c007012a02f4003c00f000e10dc0098261104220a441389e50fbe1edc00a801f00d60f7a00fc00f000e004c21b82611042279441487df104e1edc00a80290601005621b801e8027003c00380030026005433f856507be10dc24282dd050d0056003800987fe00240464013801e001c21b868b0006241c47a8871090a159408882871042279400982e1028e0aa447784811165004e003887107fe0ba4004c0030012099400940078a5e02c400a808d0b42001a008c0030cfd001e4388047023e002402280bb030e00441268006802b029c0db8001005e005417c402f801e000c0db800100861a2c30d855f04c2207c4108829104e278450d89e50f3a1f7c3db830d0cde007c01483010cfe12a41e98d3d047a091479385dd0bbe173457784951bd500a67bd83e2803f003c001890711ea21c41e98d3d0b7617741804015801e000c0db80010d16002402282651d4e04bc00a801f0cfe1594088882113ca0a9c4458f7b05ba0e2c40284770109007e007817301f202ac03b817d010601442bb8e1c802b01140048265025e1ffc08180ad0d021bba009c1730012011401440058bba0b7469840039676000c00980e300ba005400f841b02a600146538c98803f004c00184d30172004c00cc2190119005667780028027004c01880130006028c00d40138162000c00d80130006007c011811f025a07542618019002a009a00cc00f1d8e098441487df09c6121c0f24015800601a400c40138006004c02f811f07f203a40b48c4b01da052405b401380060054009808c804f00240464023812e1684011401f8006006c05c80030036011c001801b011a0a9c054401580be000c0498010802705c402d805f01d2112c24e84af08e60dca008c11f00d2142408d824d0081000e00180e10026003c0178641002a0044001844f07fa068c1bc850d0a7613dc08386388023005400f8011004e00bc060800f05c20d64000402f803e00540018c970555009e0078003002200bc14d804b004e03041708359010221b2013c00f0922157c351868b087e16f40788261068a048c41085cb0bb6274c013404b90fe0aa404088c0804f02fc21f8026805f000c64b4017846615da00ac0b1000600541bf808c802b02c40018011011a016c00a8061012235043778263053a04e40b98ef900990056008801705be0b8400a4017801e016c0088003003e1a8c0278059089e1a2c06c838b097e20c400b8a1b054e01541718e4f100a0344081809d0096074412b8071005d016605e8003192e0922027c01f00221244297401f801e000c22a8183029a017c00883f901d2061423b8079003e16bc0c58035009e186c2b1816b01823e6c1218d36809f060c11489a6803f007c0db8283001e1a2c074847700be11b400b89031836157c1a2807d0b8e013c0b780b4803f03a423b8169040e016400f407988aa0fe40c2814d037e0ff40d1847306f2150202cc001054e21b41538e5100fa0514164401f801e11b400b8c1b11661a242af807d01ca016c0c680a105c20c52001cb3b0006004e4d6888b07c6020420f4003801e00441a9801304f2059c170801f0102000c444887f10da1ccc2b3832f00f1000e007827902ce028c000898300b20bcc62b80f31a22329c00181b500fe089c07e830480b3003c05f843905c212341ac8b830d8620f441b87d90e822b142dd8105081e0e6402c808b011d028e1548034810309e402d80670371007e02f83f901d205a422585af0316064c2348115045e0ec409d80fe8027004c053401981260ab40404013801e004c00881b700b6000434482f900320b7c70382a700f2157c07b4019801e1a2402d8871017e005417080790abe033c481401584ae03bc06d40138022029c0b480e900be016c16480c30096034408183b101be09941f740119676004c00880310166003c01a838f148232640608c9701ae07c41248f97100a090c21f847506c5004605883e30c22004c00f801105ba00541c1808d001e1a241e385a70d46084c103855f0bba186c6988acf079620c441b8a1b14261b8c34984c308d5005600a88c100be075a00ac2a710fe102400c815d002900461e380110146050446040a380be115420480a3084a14cc20e401f801e1a2400988f110aa005c45980c7003e23ec2d386a30426)) (q (ReplayFast.packedGroup 5 0x59c170800900ae002c3458003000e1a4c23b882113ca2b3c2e3811300a60054002827902ce0fe42248f25030a018c012ca7500e609f2008c015192e0042009c831002627f2008c015000a000c018828f0022006c14d4023802a000c43c89570136006c64b89548037003c002827902ce11d41218034802b00141b18005002a006c34b815f1116008c51989a300ad008e05980048037003c00a868d000a0324012827b0e2a0d9c016801b003f003c363800504f2059c1ac82aa802b00540188004803b03cc00240158006010c00a8019002e00f200cc1010009002e002800300ce05f4073826500da0434087800b003a197c04f8050802b003c345800504f2059c00186a3002a0b842468b831eee12fc003883b0aaa2bfc43c89550fbe3a9c033817d04ca16ec2bb8dcc802f001452081f101ae09e408f8c94802b0334002400b802e003a003c29f001d00160038663000e1a5c00a800b1466001408f8dc31115001600380050a950056007800700ca002c16f848d000a03240018699146610cc7038023002a0064426887910fe0f4c36186a70fb2202c5d28a3909c2291409481f88033000c00380c90016019416f8a330d3210cc70380230546005643688bb118230ec36187d88017002c33180068017002c00a800700ca0a8c06a4015800e0324466811f0db2054c63281790e15002e00380650602009c00280c900061a640058a330866137c44288390f6e00540b085aa802b003c2ee8f2d110a20e43db866910761f7c41b8ac50d5221b445d88c107a612147258da900f628e424d8c1f02b6047449b4005800e198c007800700ca009c01483d30ac20054002802b01a90016007861b0d46001200ac00f004e00a42b083d30c36007c0038065032e01d40158875109a222c43f86a3003210d424289190586290c2e5886d098e131411f87870f3235cc3a288091016204c4e989e50fbe307c7bd8a39002a055c099803b0646032c04387068057011c0134029804e000c04c4027800e0194011c02d1b06064200fc00f000e006e00183511a9a0fe42268a03005600fc237803301e9006600786a300de176c41c87b71a790056007861b13c2286c090866f1069001e05880070031004e50d8c768023026c2dc887e801310ec2488286800f02c400380110012000c0218023003604b408f82f30a8a130c00185a1001e23d46cc87db1426230a005c00f05e6002a008c08d001e002432080070006010c130882113ca004c00883e30112297c6f24011801e004c00480030086098441487df000e1a242408011002a0a9c44581ef10e5005600783d305e6000c1a8817304ae0bf40928135056e) (q (ReplayFast.packedGroup 3 0x3c00086a3002a001413c816700060d4400f89a70bba090c2c28a1e8017001c002801503a61c540118001111224fc432801104f2059c00e8d11015e00244c1800f05c21a8c7188cfd13f61a9c33883f506460c7441881d902aa20d431085d30e950026002801d1a2200040db801504f2059c00183f908923cd4069818500c6014c0124007801e001413c816700220b8401186a300060d442b2800900ae001c00d800d0866004a003c249001e00140118565002209e40b382e10012015c00a800306a2001c219809b13fa0fe4266818514ea394405280b7022616fc402865d07d2018a003c00f000a008c2b2801104f2) (ReplayFast.packedGroup 2 0x1002a070c00c8001002a198c00b88cd055226b2000c015000a09e400082f30542000c00783fd0a1a14ec27b82330c71000e00a82f307fa14ec53a802080030054331800504f2059c011801105c2001c4448001001610f400480568003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446697 : (runProg 6 (evenMask 217) (s2446697,get4 s2446697 0) p2446697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h58 h64 h75 h91 h94 h96 h107 h122 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2446697 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3806,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1099,Z2126,Z2796⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R Z3953 u76 76),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,(R u121 (R u91 Z1276 91) 121),Z2339,(R u121 Z2943 121)⟩,⟨⟨Z673,Z4029,Z673,Z673⟩,(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R u57 Z2499 57),Z3321⟩,⟨⟨Z902,Z4136,Z902,Z902⟩,(R u37 (R Z1888 u5 5) 37),Z2675,Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1145 7),(R Z2167 u122 122),Z2817⟩,⟨⟨(R u71 Z368 71),Z3971,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2365,Z3105⟩,⟨⟨(R u7 Z720 7),Z4064,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1726,(R Z2565 u58 58),Z3382⟩,⟨⟨(R Z943 u27 27),Z4159,(R Z943 u27 27),(R Z943 u27 27)⟩,(R u37 Z1913 37),Z2691,Z3661⟩⟩,⟨⟨⟨Z162,Z3881,Z162,Z162⟩,Z1194,Z2240,Z2859⟩,⟨⟨Z454,Z3990,Z454,Z454⟩,Z1493,Z2381,(R u121 Z3149 121)⟩,⟨⟨(R u1 Z817 1),Z4098,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1758,Z2615,Z3458⟩,⟨Z1000,(R u37 (R u7 Z1974 7) 37),(R u101 Z2742 101),Z3710⟩⟩,⟨⟨⟨Z284,Z3927,Z284,Z284⟩,Z1224,(R u37 Z2281 37),(R Z2911 u128 128)⟩,⟨⟨(R u28 Z562 28),Z4010,(R u28 Z562 28),(R u28 Z562 28)⟩,Z1520,(R Z2456 u64 64),Z3231⟩,⟨⟨Z875,Z4118,Z875,Z875⟩,Z1839,Z2653,Z3525⟩,⟨Z1053,Z2051,Z2770,Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z3826,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,Z1109,(R Z2140 u58 58),Z2800⟩,⟨⟨(R u7 Z337 7),(R Z3957 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u28 Z1300 28),Z2343,(R u57 Z3001 57)⟩,⟨⟨Z680,Z4033,Z680,Z680⟩,Z1659,(R u121 Z2523 121),Z3328⟩,⟨⟨Z906,Z4147,Z906,Z906⟩,(R u101 Z1892 101),Z2679,Z3635⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1163 71),(R u107 (R u75 Z2200 75) 107),Z2834⟩,⟨⟨(R u1 Z392 1),Z3976,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u28 Z1414 28),Z2369,(R u57 Z3112 57)⟩,⟨⟨Z762,Z4083,Z762,Z762⟩,Z1732,Z2570,Z3388⟩,⟨⟨(R u91 Z948 91),Z4163,(R u91 Z948 91),(R u91 Z948 91)⟩,(R u101 Z1934 101),Z2696,Z3668⟩⟩,⟨⟨⟨Z180,Z3885,Z180,Z180⟩,(R Z1203 u32 32),(R u107 Z2250 107),Z2882⟩,⟨⟨Z459,Z3995,Z459,Z459⟩,(R Z1497 u94 94),(R Z2404 u43 43),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z845 65),Z4103,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1765,Z2630,Z3475⟩,⟨(R Z1017 u92 92),(R u101 (R u71 Z2000 71) 101),Z2754,Z3733⟩⟩,⟨⟨⟨Z288,Z3937,Z288,Z288⟩,(R u96 Z1228 96),(R u101 Z2310 101),(R u57 Z2922 57)⟩,⟨⟨Z602,Z4014,Z602,Z602⟩,(R (R Z1574 u27 27) u32 32),Z2465,(R Z3235 u64 64)⟩,⟨⟨Z880,Z4122,Z880,Z880⟩,Z1844,Z2657,Z3551⟩,⟨Z1067,Z2057,Z2780,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1125,Z2145,Z2804⟩,⟨⟨(R u7 Z343 7),Z3961,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2348,(R u28 Z3072 28)⟩,⟨⟨(R Z699 u94 94),Z4055,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u37 (R u1 Z1678 1) 37),Z2537,Z3336⟩,⟨⟨Z910,Z4151,Z910,Z910⟩,(R u101 Z1901 101),Z2683,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3873,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1171 71),(R (R u107 Z2217 107) u123 123),Z2843⟩,⟨⟨Z441,Z3980,Z441,Z441⟩,Z1468,Z2373,(R u57 Z3123 57)⟩,⟨⟨Z776,Z4089,Z776,Z776⟩,Z1750,(R Z2588 u122 122),Z3436⟩,⟨⟨(R u91 Z958 91),Z4167,(R u91 Z958 91),(R u91 Z958 91)⟩,(R u101 Z1939 101),(R u37 Z2716 37),Z3691⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3899,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,(R u96 Z1213 96),(R u107 Z2255 107),Z2888⟩,⟨⟨Z485,Z3999,Z485,Z485⟩,Z1506,(R u107 Z2414 107),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z859,Z4108,Z859,Z859⟩,(R Z1814 u67 67),(R Z2645 u123 123),Z3500⟩,⟨(R Z1022 u92 92),Z2025,Z2760,Z3754⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z3942 u76 76),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u57 Z1244 57),(R u101 Z2317 101),(R u57 Z2926 57)⟩,⟨⟨(R Z621 u5 5),Z4020,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u96 (R u91 Z1584 91) 96),(R Z2484 u128 128),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z885,Z4126,Z885,Z885⟩,Z1867,Z2661,Z3569⟩,⟨Z1076,Z2064,Z2786,Z3784⟩⟩⟩,⟨⟨⟨⟨Z61,Z3835,Z61,Z61⟩,(R u7 Z1135 7),Z2158,Z2808⟩,⟨⟨(R u71 Z363 71),Z3967,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2358,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u7 Z707 7),Z4060,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u101 (R u65 Z1704 65) 101),Z2560,Z3352⟩,⟨⟨Z915,Z4155,Z915,Z915⟩,(R u37 Z1907 37),Z2687,Z3654⟩⟩,⟨⟨⟨Z156,Z3877,Z156,Z156⟩,Z1182,Z2236,Z2855⟩,⟨⟨Z450,Z3986,Z450,Z450⟩,Z1472,Z2377,(R u121 Z3138 121)⟩,⟨⟨(R u96 Z804 96),Z4094,(R u96 Z804 96),(R u96 Z804 96)⟩,Z1754,(R Z2593 u122 122),Z3445⟩,⟨(R u28 Z972 28),Z1958,(R u101 Z2734 101),Z3703⟩⟩,⟨⟨⟨Z264,Z3915,Z264,Z264⟩,Z1220,Z2263,(R Z2907 u128 128)⟩,⟨⟨(R (R Z489 u73 73) u76 76),Z4005,(R (R Z489 u73 73) u76 76),(R (R Z489 u73 73) u76 76)⟩,Z1510,Z2437,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨Z868,Z4112,Z868,Z868⟩,Z1822,Z2649,Z3510⟩,⟨Z1032,Z2033,Z2766,Z3759⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z3948 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u121 (R u91 Z1265 91) 121),Z2330,(R u121 Z2939 121)⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z4024,(R (R (R Z647 u69 69) u73 73) u79 79),(R (R (R Z647 u69 69) u73 73) u79 79)⟩,(R u91 Z1592 91),Z2488,(R Z3263 u123 123)⟩,⟨⟨Z895,Z4131,Z895,Z895⟩,(R u37 Z1873 37),Z2665,Z3596⟩,⟨Z1091,(R u121 (R u107 Z2093 107) 121),Z2792,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3816,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1102,Z2128,Z2797⟩,⟨⟨Z334,(R Z3954 u76 76),Z334,Z334⟩,(R u121 Z1279 121),Z2340,(R u121 Z2944 121)⟩,⟨⟨Z675,Z4030,Z675,Z675⟩,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R u57 Z2503 57),Z3322⟩,⟨⟨Z903,Z4137,Z903,Z903⟩,(R u101 Z1889 101),Z2676,Z3620⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1146 7),(R Z2168 u122 122),Z2824⟩,⟨⟨(R u71 Z369 71),Z3973,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u28 Z1408 28),Z2366,(R u57 Z3106 57)⟩,⟨⟨(R u7 Z725 7),Z4079,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1727,(R Z2566 u58 58),Z3384⟩,⟨⟨Z944,Z4160,Z944,Z944⟩,Z1931,Z2692,Z3663⟩⟩,⟨⟨⟨Z163,Z3882,Z163,Z163⟩,Z1195,Z2241,Z2862⟩,⟨⟨Z455,Z3992,Z455,Z455⟩,(R Z1494 u94 94),Z2382,(R u121 Z3150 121)⟩,⟨⟨Z833,Z4099,Z833,Z833⟩,Z1760,Z2616,Z3469⟩,⟨Z1002,(R u101 (R u71 Z1988 71) 101),(R u101 Z2746 101),Z3712⟩⟩,⟨⟨⟨Z285,Z3931,Z285,Z285⟩,(R u96 Z1225 96),Z2299,(R u57 Z2919 57)⟩,⟨⟨(R u28 Z563 28),Z4011,(R u28 Z563 28),(R u28 Z563 28)⟩,Z1553,(R Z2458 u64 64),(R Z3232 u64 64)⟩,⟨⟨Z877,Z4119,Z877,Z877⟩,Z1840,Z2654,Z3531⟩,⟨Z1054,Z2054,Z2771,Z3764⟩⟩⟩,⟨⟨⟨⟨Z35,Z3827,Z35,Z35⟩,Z1115,(R Z2141 u58 58),Z2801⟩,⟨⟨(R u7 Z338 7),(R Z3958 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u28 Z1302 28),Z2344,(R u57 Z3010 57)⟩,⟨⟨Z682,Z4052,Z682,Z682⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2525 121),Z3331⟩,⟨⟨Z907,Z4148,Z907,Z907⟩,(R u101 Z1895 101),Z2680,Z3641⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1165 71),(R u107 (R u75 Z2203 75) 107),Z2837⟩,⟨⟨(R u1 Z396 1),Z3977,(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R u28 (R Z1415 u27 27) 28) u32 32),Z2370,(R u57 Z3116 57)⟩,⟨⟨Z765,Z4084,Z765,Z765⟩,Z1734,Z2580,Z3390⟩,⟨⟨(R u91 Z952 91),Z4164,(R u91 Z952 91),(R u91 Z952 91)⟩,(R u101 Z1936 101),Z2698,Z3670⟩⟩,⟨⟨⟨Z183,Z3886,Z183,Z183⟩,Z1209,(R u107 Z2251 107),(R Z2884 u64 64)⟩,⟨⟨Z460,Z3996,Z460,Z460⟩,(R Z1498 u94 94),(R Z2408 u43 43),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u65 Z847 65),Z4104,(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z1787 u43 43),(R Z2641 u123 123),Z3477⟩,⟨(R Z1018 u92 92),Z2011,Z2755,Z3742⟩⟩,⟨⟨⟨Z289,(R Z3939 u76 76),Z289,Z289⟩,Z1231,(R u101 Z2311 101),(R u57 Z2923 57)⟩,⟨⟨Z605,Z4015,Z605,Z605⟩,(R u96 (R u91 Z1580 91) 96),Z2474,(R Z3236 u64 64)⟩,⟨⟨Z882,Z4123,Z882,Z882⟩,Z1845,Z2658,Z3563⟩,⟨(R Z1072 u69 69),Z2058,Z2781,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3831,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1126 u94 94),Z2148,Z2805⟩,⟨⟨(R u7 Z344 7),Z3962,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2353,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨(R Z701 u94 94),Z4056,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u101 (R u65 Z1692 65) 101),Z2541,Z3337⟩,⟨⟨Z911,Z4152,Z911,Z911⟩,(R u101 (R Z1904 u69 69) 101),Z2684,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3874,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1174 71),Z2223,Z2845⟩,⟨⟨Z443,Z3981,Z443,Z443⟩,Z1469,Z2374,(R u121 Z3132 121)⟩,⟨⟨(R Z779 u32 32),Z4090,(R Z779 u32 32),(R Z779 u32 32)⟩,Z1751,(R Z2589 u122 122),Z3437⟩,⟨(R u91 Z961 91),(R u101 Z1940 101),Z2722,Z3692⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u76 76),Z3901,(R (R Z191 u67 67) u76 76),(R (R Z191 u67 67) u76 76)⟩,Z1215,(R u107 Z2257 107),Z2898⟩,⟨⟨Z486,Z4001,Z486,Z486⟩,Z1507,(R u107 Z2420 107),Z3192⟩,⟨⟨Z864,Z4109,Z864,Z864⟩,Z1818,(R Z2646 u123 123),Z3501⟩,⟨Z1023,Z2028,Z2762,Z3756⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z3944 u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1245 57),(R u101 Z2322 101),(R u57 Z2927 57)⟩,⟨⟨(R Z625 u5 5),Z4021,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u96 (R u91 Z1586 91) 96),(R Z2485 u128 128),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z891,Z4127,Z891,Z891⟩,Z1868,Z2662,Z3570⟩,⟨Z1077,(R u57 Z2070 57),Z2788,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3841,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u7 Z1137 7),Z2161,Z2811⟩,⟨⟨(R u71 Z365 71),Z3968,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u91 (R u75 Z1379 75) 91),Z2359,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u7 Z713 7),Z4061,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1712,(R Z2562 u58 58),Z3353⟩,⟨⟨Z917,Z4156,Z917,Z917⟩,(R u37 Z1909 37),Z2688,Z3656⟩⟩,⟨⟨⟨Z157,Z3878,Z157,Z157⟩,Z1183,Z2237,Z2856⟩,⟨⟨Z451,Z3987,Z451,Z451⟩,Z1473,Z2378,(R u121 Z3142 121)⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z4095,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,Z1755,Z2594,Z3446⟩,⟨Z977,(R u37 (R u7 Z1962 7) 37),(R u101 Z2736 101),Z3706⟩⟩,⟨⟨⟨Z267,Z3918,Z267,Z267⟩,Z1221,Z2266,Z2908⟩,⟨⟨(R (R Z490 u73 73) u76 76),Z4006,(R (R Z490 u73 73) u76 76),(R (R Z490 u73 73) u76 76)⟩,Z1517,Z2439,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z869,Z4113,Z869,Z869⟩,Z1823,Z2650,Z3515⟩,⟨(R Z1046 u5 5),Z2034,Z2767,Z3760⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z3949 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u121 Z1268 121),Z2332,(R u121 Z2940 121)⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z4025,(R (R (R Z651 u69 69) u73 73) u79 79),(R (R (R Z651 u69 69) u73 73) u79 79)⟩,(R u91 Z1597 91),(R u57 Z2490 57),Z3317⟩,⟨⟨Z897,Z4133,Z897,Z897⟩,(R u37 Z1875 37),Z2666,Z3608⟩,⟨Z1094,(R u121 Z2096 121),Z2793,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1103,Z2135,Z2798⟩,⟨⟨(R u7 Z335 7),(R Z3955 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1288,Z2341,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z678,Z4031,Z678,Z678⟩,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R u121 Z2516 121),Z3324⟩,⟨⟨Z904,Z4138,Z904,Z904⟩,(R u101 Z1890 101),Z2677,Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1149 7),(R Z2169 u122 122),Z2829⟩,⟨⟨(R u71 Z370 71),Z3974,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u28 Z1409 28),Z2367,(R u57 Z3110 57)⟩,⟨⟨Z758,Z4080,Z758,Z758⟩,Z1728,(R Z2567 u58 58),Z3385⟩,⟨⟨(R u91 Z945 91),Z4161,(R u91 Z945 91),(R u91 Z945 91)⟩,(R u101 Z1932 101),Z2693,Z3665⟩⟩,⟨⟨⟨Z164,Z3883,Z164,Z164⟩,Z1198,Z2242,(R Z2880 u64 64)⟩,⟨⟨Z456,Z3993,Z456,Z456⟩,(R Z1495 u94 94),Z2385,Z3155⟩,⟨⟨(R u65 Z840 65),Z4100,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1761,Z2618,Z3470⟩,⟨Z1003,(R u101 (R u71 Z1997 71) 101),Z2748,Z3713⟩⟩,⟨⟨⟨Z286,Z3933,Z286,Z286⟩,(R u96 Z1226 96),(R u101 Z2304 101),(R u57 Z2920 57)⟩,⟨⟨(R Z568 u11 11),Z4012,(R Z568 u11 11),(R Z568 u11 11)⟩,Z1568,(R Z2460 u64 64),(R Z3233 u64 64)⟩,⟨⟨Z878,Z4120,Z878,Z878⟩,Z1842,Z2655,Z3534⟩,⟨Z1058,Z2055,Z2772,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3828,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1123 u94 94),(R Z2142 u58 58),Z2802⟩,⟨⟨(R u7 Z340 7),(R Z3959 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1313 u58 58),Z2345,Z3052⟩,⟨⟨Z685,Z4053,Z685,Z685⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2529 121),Z3333⟩,⟨⟨Z908,Z4149,Z908,Z908⟩,(R u101 Z1898 101),Z2681,Z3644⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1167 71),(R u107 (R u75 Z2205 75) 107),Z2839⟩,⟨⟨(R Z410 u11 11),Z3978,(R Z410 u11 11),(R Z410 u11 11)⟩,Z1447,Z2371,(R u57 Z3117 57)⟩,⟨⟨Z771,Z4085,Z771,Z771⟩,Z1735,Z2583,Z3405⟩,⟨⟨(R u91 Z954 91),Z4165,(R u91 Z954 91),(R u91 Z954 91)⟩,(R u101 Z1937 101),Z2699,Z3675⟩⟩,⟨⟨⟨Z186,(R Z3895 u76 76),Z186,Z186⟩,(R u96 Z1210 96),(R u107 Z2252 107),(R Z2885 u64 64)⟩,⟨⟨Z483,Z3997,Z483,Z483⟩,Z1499,(R u107 Z2409 107),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u65 Z849 65),Z4105,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1791 u43 43),(R Z2642 u123 123),Z3488⟩,⟨(R Z1020 u92 92),Z2022,Z2757,Z3746⟩⟩,⟨⟨⟨Z290,(R Z3940 u76 76),Z290,Z290⟩,Z1235,(R u101 Z2313 101),(R u57 Z2924 57)⟩,⟨⟨Z609,Z4016,Z609,Z609⟩,(R u96 Z1581 96),(R Z2482 u128 128),Z3237⟩,⟨⟨Z883,Z4124,Z883,Z883⟩,Z1865,Z2659,Z3566⟩,⟨(R Z1073 u69 69),Z2059,Z2783,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3832,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1127 u94 94),Z2150,Z2806⟩,⟨⟨(R u71 Z361 71),Z3964,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1338 u92 92) u122 122),Z2354,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R Z702 u94 94),Z4058,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u101 (R u65 Z1698 65) 101),Z2547,Z3338⟩,⟨⟨Z913,Z4153,Z913,Z913⟩,Z1905,Z2685,Z3652⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3875,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1175 71),Z2234,Z2850⟩,⟨⟨Z444,Z3983,Z444,Z444⟩,Z1470,Z2375,(R u121 Z3136 121)⟩,⟨⟨(R u96 Z798 96),Z4091,(R u96 Z798 96),(R u96 Z798 96)⟩,Z1752,(R Z2591 u122 122),Z3439⟩,⟨(R Z966 u67 67),(R u101 Z1941 101),(R u101 Z2729 101),Z3696⟩⟩,⟨⟨⟨Z247,Z3903,Z247,Z247⟩,(R u96 Z1217 96),Z2260,Z2901⟩,⟨⟨(R (R Z487 u73 73) u76 76),Z4003,(R (R Z487 u73 73) u76 76),(R (R Z487 u73 73) u76 76)⟩,Z1508,(R Z2432 u79 79),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z865,Z4110,Z865,Z865⟩,Z1819,Z2647,Z3505⟩,⟨Z1025,Z2029,Z2764,Z3757⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z3946 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u57 Z1253 57),Z2325,(R u57 Z2928 57)⟩,⟨⟨Z635,Z4022,Z635,Z635⟩,(R u96 Z1588 96),(R Z2486 u128 128),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z892,Z4128,Z892,Z892⟩,Z1869,Z2663,Z3583⟩,⟨Z1087,(R u57 Z2074 57),Z2790,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1139 7),(R Z2164 u122 122),Z2813⟩,⟨⟨(R u71 Z366 71),Z3969,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u91 (R u75 Z1381 75) 91),Z2361,(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨(R u7 Z714 7),Z4062,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1723,(R Z2563 u58 58),Z3372⟩,⟨⟨Z921,Z4157,Z921,Z921⟩,(R u37 Z1910 37),Z2689,Z3658⟩⟩,⟨⟨⟨Z159,Z3879,Z159,Z159⟩,Z1186,Z2238,Z2857⟩,⟨⟨Z452,Z3988,Z452,Z452⟩,Z1487,Z2379,(R u121 Z3143 121)⟩,⟨⟨Z811,Z4096,Z811,Z811⟩,Z1756,Z2613,Z3447⟩,⟨(R u28 Z990 28),(R u37 (R u7 Z1971 7) 37),(R u101 Z2738 101),Z3707⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3921,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u96 Z1222 96),(R Z2275 u76 76),(R Z2909 u128 128)⟩,⟨⟨(R u28 Z558 28),Z4007,(R u28 Z558 28),(R u28 Z558 28)⟩,Z1518,Z2440,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z871,Z4114,Z871,Z871⟩,Z1830,Z2651,Z3519⟩,⟨(R Z1049 u5 5),Z2048,Z2768,Z3761⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3950 u76 76),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u121 Z1270 121),Z2333,(R u121 Z2941 121)⟩,⟨⟨Z652,Z4027,Z652,Z652⟩,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u57 Z2493 57),Z3318⟩,⟨⟨Z899,Z4134,Z899,Z899⟩,(R u37 Z1879 37),Z2667,Z3610⟩,⟨Z1095,(R u121 (R u107 Z2102 107) 121),Z2794,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z3825,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1108,(R Z2138 u58 58),Z2799⟩,⟨⟨(R u7 Z336 7),(R Z3956 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u28 Z1299 28),Z2342,(R u57 Z3000 57)⟩,⟨⟨Z679,Z4032,Z679,Z679⟩,(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R u121 Z2519 121),Z3327⟩,⟨⟨Z905,Z4139,Z905,Z905⟩,(R u101 Z1891 101),Z2678,Z3633⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1161 71),(R u107 Z2197 107),Z2833⟩,⟨⟨Z386,Z3975,Z386,Z386⟩,(R u28 Z1410 28),Z2368,(R u57 Z3111 57)⟩,⟨⟨Z759,Z4082,Z759,Z759⟩,Z1729,Z2568,Z3386⟩,⟨⟨Z947,Z4162,Z947,Z947⟩,(R u101 Z1933 101),Z2694,Z3666⟩⟩,⟨⟨⟨Z179,Z3884,Z179,Z179⟩,Z1201,Z2243,(R Z2881 u64 64)⟩,⟨⟨Z458,Z3994,Z458,Z458⟩,(R Z1496 u94 94),Z2392,Z3158⟩,⟨⟨(R u65 Z843 65),Z4102,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1763,Z2619,Z3472⟩,⟨Z1008,(R u101 (R u71 Z1999 71) 101),Z2753,Z3715⟩⟩,⟨⟨⟨Z287,Z3935,Z287,Z287⟩,Z1227,(R u101 Z2307 101),(R u57 Z2921 57)⟩,⟨⟨Z599,Z4013,Z599,Z599⟩,Z1569,(R Z2461 u64 64),(R Z3234 u64 64)⟩,⟨⟨Z879,Z4121,Z879,Z879⟩,Z1843,Z2656,Z3545⟩,⟨Z1064,Z2056,Z2776,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3829,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1124 u94 94),(R Z2143 u58 58),Z2803⟩,⟨⟨(R u7 Z341 7),Z3960,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1322,Z2346,(R u28 Z3062 28)⟩,⟨⟨Z691,Z4054,Z691,Z691⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z2532 121),Z3335⟩,⟨⟨Z909,Z4150,Z909,Z909⟩,(R u101 Z1899 101),Z2682,Z3645⟩⟩,⟨⟨⟨Z87,Z3868,Z87,Z87⟩,(R u71 Z1169 71),(R u107 (R u75 Z2214 75) 107),Z2841⟩,⟨⟨Z440,Z3979,Z440,Z440⟩,Z1450,Z2372,(R u57 Z3118 57)⟩,⟨⟨Z773,Z4086,Z773,Z773⟩,Z1749,Z2586,Z3433⟩,⟨⟨Z956,Z4166,Z956,Z956⟩,(R u101 Z1938 101),Z2700,Z3690⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z3897,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,Z1212,(R u107 Z2254 107),Z2886⟩,⟨⟨Z484,Z3998,Z484,Z484⟩,Z1505,Z2411,(R Z3183 u58 58)⟩,⟨⟨(R u65 Z853 65),Z4107,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u107 Z1799 107),(R Z2644 u123 123),Z3496⟩,⟨(R Z1021 u92 92),Z2023,Z2758,Z3753⟩⟩,⟨⟨⟨Z293,(R Z3941 u76 76),Z293,Z293⟩,(R u57 Z1242 57),(R u101 Z2316 101),(R u57 Z2925 57)⟩,⟨⟨(R Z620 u5 5),Z4018,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u96 Z1583 96),Z2483,Z3251⟩,⟨⟨Z884,Z4125,Z884,Z884⟩,Z1866,Z2660,Z3568⟩,⟨(R Z1075 u69 69),Z2061,Z2784,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3833,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1128 u94 94),Z2156,Z2807⟩,⟨⟨(R u71 Z362 71),Z3966,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1339 u94 94) u122 122),Z2356,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R Z704 u94 94),Z4059,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u101 (R u65 Z1703 65) 101),Z2557,Z3339⟩,⟨⟨Z914,Z4154,Z914,Z914⟩,(R u37 Z1906 37),Z2686,Z3653⟩⟩,⟨⟨⟨Z141,Z3876,Z141,Z141⟩,Z1177,Z2235,Z2853⟩,⟨⟨Z447,Z3985,Z447,Z447⟩,Z1471,Z2376,(R u121 Z3137 121)⟩,⟨⟨(R u96 Z800 96),Z4092,(R u96 Z800 96),(R u96 Z800 96)⟩,Z1753,(R Z2592 u122 122),Z3443⟩,⟨Z970,Z1957,(R u101 Z2732 101),Z3701⟩⟩,⟨⟨⟨Z261,Z3912,Z261,Z261⟩,(R u96 Z1219 96),Z2261,(R Z2906 u128 128)⟩,⟨⟨(R (R Z488 u73 73) u76 76),Z4004,(R (R Z488 u73 73) u76 76),(R (R Z488 u73 73) u76 76)⟩,Z1509,Z2435,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨Z866,Z4111,Z866,Z866⟩,Z1820,Z2648,Z3509⟩,⟨Z1028,Z2031,Z2765,Z3758⟩⟩,⟨⟨⟨(R u7 Z311 7),(R Z3947 u76 76),(R u7 Z311 7),(R u7 Z311 7)⟩,(R u57 Z1254 57),Z2329,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u79 79),Z4023,(R (R (R Z646 u69 69) u73 73) u79 79),(R (R (R Z646 u69 69) u73 73) u79 79)⟩,(R u91 Z1590 91),(R Z2487 u128 128),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z894,Z4130,Z894,Z894⟩,Z1870,Z2664,Z3589⟩,⟨Z1089,(R Z2086 u43 43),Z2791,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1143 7),(R Z2166 u122 122),Z2815⟩,⟨⟨(R u71 Z367 71),Z3970,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u91 (R u75 Z1384 75) 91),Z2362,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R u7 Z719 7),Z4063,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1724,Z2564,Z3380⟩,⟨⟨(R Z938 u27 27),Z4158,(R Z938 u27 27),(R Z938 u27 27)⟩,(R u37 Z1912 37),Z2690,Z3660⟩⟩,⟨⟨⟨Z161,Z3880,Z161,Z161⟩,Z1189,Z2239,Z2858⟩,⟨⟨Z453,Z3989,Z453,Z453⟩,Z1490,Z2380,(R u121 Z3144 121)⟩,⟨⟨(R u1 Z814 1),Z4097,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1757,Z2614,Z3456⟩,⟨Z993,(R u37 (R u7 Z1973 7) 37),(R u101 Z2740 101),Z3708⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3925,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u96 Z1223 96),(R u37 Z2278 37),(R Z2910 u128 128)⟩,⟨⟨(R u28 Z560 28),Z4008,(R u28 Z560 28),(R u28 Z560 28)⟩,Z1519,Z2450,Z3211⟩,⟨⟨Z873,Z4115,Z873,Z873⟩,Z1836,Z2652,Z3524⟩,⟨Z1051,Z2049,Z2769,Z3762⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z3951 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 (R u91 Z1274 91) 121),Z2335,(R u121 Z2942 121)⟩,⟨⟨Z653,Z4028,Z653,Z653⟩,(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R u57 Z2497 57),Z3319⟩,⟨⟨Z901,Z4135,Z901,Z901⟩,(R u37 Z1880 37),Z2674,Z3611⟩,⟨Z1098,Z2117,Z2795,Z3805⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446697 ok2446697)
