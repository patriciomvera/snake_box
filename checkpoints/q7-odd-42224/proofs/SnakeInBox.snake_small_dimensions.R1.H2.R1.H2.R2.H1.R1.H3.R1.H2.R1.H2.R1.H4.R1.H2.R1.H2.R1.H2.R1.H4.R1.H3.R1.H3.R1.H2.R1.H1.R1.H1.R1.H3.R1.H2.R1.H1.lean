import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2484831 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 855785096552431766) (lf 6510223393) (lf 139648178307096)) (node (lf 100615985504407) (lf 4362592305) (lf 136904835915945) (lf 139652339056726)) (node (lf 123708011454623) (lf 6107619411) (lf 8523817079) (lf 123708011454623)) (node (lf 10994736874783114616866) (lf 1008925627905638552) (lf 3227907) (lf 10994736874783114616866))) (node (node (lf 24740957888517) (lf 549473243359494186) (lf 15504023779) (lf 123156577386536)) (node (lf 12416393367) (lf 55531042021381) (lf 68726792429645) (lf 2031736)) (node (lf 12013887651) (lf 14832804051) (lf 136905574121688) (lf 12013887651)) (node (lf 16040468655) (lf 68725718605853) (lf 3293463) (lf 16040468655))) (node (node (lf 11879456905) (lf 16979959965) (lf 9003074085041039229124) (lf 123157516910646)) (node (lf 981886983818403986) (lf 468422745127436356) (lf 140203773485287) (lf 981886983818403986)) (node (lf 56628540137507) (lf 972895731106496662) (lf 17114816747) (lf 56628540137507)) (node (lf 106114751783081) (lf 123709890928797) (lf 3195211) (lf 106114751783081))) (node (node (lf 14295474323) (lf 96114251527134608856825886) (lf 1044962122311188646) (lf 138551351017536)) (node (lf 14966841503) (lf 14027432133) (lf 2007267) (lf 14966841503)) (node (lf 57177826205734) (lf 8120901717) (lf 140204511707326) (lf 57177826205734)) (node (lf 1499191) (lf 12913288357932669026334) (lf 3219847) (lf 1499191)))) (node (node (node (lf 4630585349) (lf 136902151184567) (lf 123710025212065) (lf 117658213859356)) (node (lf 118209782145171) (lf 12953575609) (lf 136355080093864) (lf 136354475212896)) (node (lf 123708011454621) (lf 14295916691) (lf 8523800679) (lf 123708011454621)) (node (lf 1417261) (lf 6376087579) (lf 3350935) (lf 1417261))) (node (node (lf 148437157003280) (lf 12819325099) (lf 15504007331) (lf 136350717116456)) (node (lf 14564139161) (lf 15302557893) (lf 139104127639781) (lf 139654620758136)) (node (lf 15369347241) (lf 52232641470487) (lf 136904768684216) (lf 15369347241)) (node (lf 16040452263) (lf 68725718556749) (lf 3178785) (lf 16040452263))) (node (node (lf 7674638256168252833928) (lf 1564735) (lf 4353927054535982596166) (lf 136351656640566)) (node (lf 50579682598924) (lf 468422745127436296) (lf 139654017663150) (lf 50579682598924)) (node (lf 100616656707747) (lf 53332287348821) (lf 2072701) (lf 100616656707747)) (node (lf 797232803100295312) (lf 139103053717709) (lf 3342667) (lf 797232803100295312))) (node (node (lf 1237015) (lf 106115691372703) (lf 66527500755045) (lf 125358553464916)) (node (lf 35736342749209) (lf 15906480325) (lf 2056403) (lf 35736342749209)) (node (lf 11879653543) (lf 6510288921) (lf 8523849825) (lf 11879653543)) (node (lf 531458844581576742) (lf 140202833862871) (lf 3309953) (lf 531458844581576742)))) (node (node (node (lf 1677795333) (lf 106115288604825) (lf 1013431976446263456) (lf 1277980)) (node (lf 963870386419851410) (lf 869299194036617376) (lf 16040943843) (lf 1867876)) (node (lf 123708011454609) (lf 981902380739747986) (lf 7986798647) (lf 123708011454609)) (node (lf 1450157) (lf 16846135515) (lf 3211535) (lf 1450157))) (node (node (lf 11678236816) (lf 12953542813) (lf 59930430971973) (lf 117659287601196)) (node (lf 32437539397651) (lf 1753287) (lf 139104127393965) (lf 32437539397651)) (node (lf 15302230184) (lf 4353854988144777674774) (lf 8389615675) (lf 15302230184)) (node (lf 35737416622125) (lf 105181121531399715726917660) (lf 3326247) (lf 35737416622125))) (node (node (lf 1269907) (lf 69823350956091) (lf 131407277777123) (lf 138550948364346)) (node (lf 2214846487) (lf 1925325) (lf 974899) (lf 2214846487)) (node (lf 127005875314855) (lf 6510288983) (lf 16980599005) (lf 127005875314855)) (node (lf 3691405331) (lf 9298167940976811344028) (lf 3293535) (lf 3691405331))) (node (node (lf 30238650343447) (lf 140200551866551) (lf 66527500754985) (lf 138552693194836)) (node (lf 53330676293661) (lf 1513262256791060496) (lf 1728691) (lf 53330676293661)) (node (lf 128104984289447) (lf 136903762043093) (lf 8523620417) (lf 128104984289447)) (node (lf 101717107957927) (lf 140202699612319) (lf 116558433779736) (lf 101717107957927)))) (node (node (node (lf 2751602697) (lf 864792845495894168) (lf 6778806307) (lf 100066832859176)) (node (lf 396334361072549896) (lf 6778691653) (lf 1941613) (lf 1884262)) (node (lf 1368227) (lf 48384216547396) (lf 8121147481) (lf 1368227)) (node (lf 7449485359) (lf 1810525) (lf 3326223) (lf 7449485359))) (node (node (lf 2214731785) (lf 16980074653) (lf 59380608049220) (lf 102266795671606)) (node (lf 10404369013426501148690) (lf 5973270537) (lf 1957999) (lf 10404369013426501148690)) (node (lf 30239724216359) (lf 122610110881943) (lf 17114833147) (lf 30239724216359)) (node (lf 35737416572945) (lf 139103053766869) (lf 3178801) (lf 35737416572945))) (node (node (lf 12013756563) (lf 34638576148527) (lf 128108608413863) (lf 125357211287616)) (node (lf 12819112095) (lf 5436448837) (lf 811059) (lf 12819112095)) (node (lf 1035923583082487970) (lf 66526426882073) (lf 4686022498755334094910) (lf 1035923583082487970)) (node (lf 12282388627) (lf 53332690034775) (lf 3211631) (lf 12282388627))) (node (node (lf 47832447049751) (lf 140200551833759) (lf 7047258153) (lf 126458199326806)) (node (lf 87046201075363972919820304) (lf 1728595) (lf 16712114389) (lf 87046201075363972919820304)) (node (lf 32438747504683) (lf 136904298930389) (lf 8120967233) (lf 32438747504683)) (node (lf 105015642742935) (lf 1144036915530088606) (lf 126454038577176) (lf 105015642742935))))) (node (node (node (node (lf 1335443) (lf 855784546461073558) (lf 3579091739248066953248) (lf 92369446043676)) (node (lf 118208171548823) (lf 4362592289) (lf 136904835899561) (lf 125359358771296)) (node (lf 106113677893785) (lf 5839151123) (lf 8121147495) (lf 106113677893785)) (node (lf 129204227498147) (lf 1794139) (lf 3252619) (lf 129204227498147))) (node (node (lf 42334217805837) (lf 549473243359494170) (lf 15772459235) (lf 125355600674856)) (node (lf 14563877015) (lf 125908377247941) (lf 68726792429613) (lf 2064508)) (node (lf 11611218083) (lf 9003002018649834406084) (lf 136905574121656) (lf 11611218083)) (node (lf 11745452199) (lf 53332555767885) (lf 3195163) (lf 11745452199))) (node (node (lf 14026940553) (lf 105565599924380) (lf 1892455) (lf 125356540198966)) (node (lf 1286173) (lf 396360752371892232) (lf 140203773485231) (lf 1286173)) (node (lf 56628540203047) (lf 999917878962077846) (lf 17114816731) (lf 56628540203047)) (node (lf 106114751766697) (lf 139103322218701) (lf 3244363) (lf 106114751766697))) (node (node (lf 14295474329) (lf 106115691405495) (lf 1071984270166769830) (lf 139650862661696)) (node (lf 8191210140627843104918) (lf 14832771277) (lf 2007251) (lf 8191210140627843104918)) (node (lf 57177356419080) (lf 5973385241) (lf 140204511576254) (lf 57177356419080)) (node (lf 34638307581975) (lf 12913288357382577635358) (lf 3211649) (lf 34638307581975)))) (node (node (node (lf 4630618117) (lf 101717107875993) (lf 1013431976714764496) (lf 123155772080156)) (node (lf 118209782210711) (lf 12953575601) (lf 1925227) (lf 138553498501216)) (node (lf 106113677861009) (lf 14698602707) (lf 8523800663) (lf 106113677861009)) (node (lf 59376849494058) (lf 6107586587) (lf 3178765) (lf 59376849494058))) (node (node (lf 1302673) (lf 12819325083) (lf 15772442787) (lf 138549740404776)) (node (lf 7969822190145161576584) (lf 125358554316997) (lf 139104127639725) (lf 139654889193596)) (node (lf 11544101026) (lf 4353854988144777773126) (lf 1121530463204868280) (lf 11544101026)) (node (lf 16040583343) (lf 51132995575837) (lf 3293473) (lf 16040583343))) (node (node (lf 1812127763) (lf 35738356244535) (lf 4353927054535982596134) (lf 138550679928886)) (node (lf 1286299) (lf 468422745127419912) (lf 1007735) (lf 1286299)) (node (lf 127004935774371) (lf 5973401685) (lf 8389501021) (lf 127004935774371)) (node (lf 450611) (lf 139103053717661) (lf 3178833) (lf 450611))) (node (node (lf 17044108140563) (lf 140200686117047) (lf 7047274597) (lf 126458065109076)) (node (lf 18143888220177) (lf 13758931085) (lf 2056371) (lf 18143888220177)) (node (lf 12416524455) (lf 66526963769369) (lf 8523849793) (lf 12416524455)) (node (lf 531458844581576726) (lf 123710025162911) (lf 92369177608216) (lf 531458844581576726)))) (node (node (node (lf 2751537157) (lf 136902151184553) (lf 1013430876934635680) (lf 136349911810076)) (node (lf 1253401) (lf 1613893) (lf 16846282987) (lf 136354743648356)) (node (lf 7084274890716363292816) (lf 1744981) (lf 7986667575) (lf 7084274890716363292816)) (node (lf 1941677) (lf 14967070931) (lf 3244303) (lf 1941677))) (node (node (lf 1187857) (lf 16980123835) (lf 486445941139456068) (lf 123156845821996)) (node (lf 50029725442067) (lf 1884359) (lf 1135037413930598572) (lf 50029725442067)) (node (lf 1368103) (lf 4353854987594686316566) (lf 8523833403) (lf 1368103)) (node (lf 35737416622121) (lf 123709890978005) (lf 3195179) (lf 35737416622121))) (node (node (lf 1466515) (lf 35738356211759) (lf 128108608643271) (lf 116561118134336)) (node (lf 2080595991) (lf 1925339) (lf 1007715) (lf 2080595991)) (node (lf 127005875298467) (lf 53332287348761) (lf 1139548161054703836) (lf 127005875298467)) (node (lf 3959840803) (lf 9298154428528259072156) (lf 3318163) (lf 3959840803))) (node (node (lf 47830836387863) (lf 140200551866543) (lf 7047274537) (lf 139652204838996)) (node (lf 35736342700049) (lf 123709085556881) (lf 1126034062429536434) (lf 35736342700049)) (node (lf 15637881001) (lf 136904298930391) (lf 8389599329) (lf 15637881001)) (node (lf 105015777091751) (lf 140202699579551) (lf 117657945423896) (lf 105015777091751)))) (node (node (node (lf 2751668233) (lf 1116994424628641944) (lf 7181492323) (lf 105564391079976)) (node (lf 48380659310600) (lf 5704818693) (lf 68726792478821) (lf 136354877866086)) (node (lf 1466531) (lf 50583239802948) (lf 8121032793) (lf 1466531)) (node (lf 3154468903) (lf 53332555817045) (lf 3211543) (lf 3154468903))) (node (node (lf 3288473609) (lf 12953428125) (lf 130307766132963) (lf 105565330604086)) (node (lf 120407060603027) (lf 7047012361) (lf 69826438324327) (lf 120407060603027)) (node (lf 56628003282983) (lf 119311441649815) (lf 16980599019) (lf 56628003282983)) (node (lf 11215841098488869093392) (lf 121510733455517) (lf 3309873) (lf 11215841098488869093392))) (node (node (lf 14161240211) (lf 34638576148511) (lf 131407143526599) (lf 126456722931776)) (node (lf 14966595743) (lf 6241755205) (lf 679987) (lf 14966595743)) (node (lf 1384489) (lf 6510288981) (lf 140204578824415) (lf 1384489)) (node (lf 12550824099) (lf 69825498701911) (lf 3285391) (lf 12550824099))) (node (node (lf 10256777031044749778962) (lf 7084410014100092207262) (lf 8121032745) (lf 1753174)) (node (lf 123705863954589) (lf 5839167571) (lf 16980549861) (lf 123705863954589)) (node (lf 32438613270563) (lf 123709622493337) (lf 1729451534465105984) (lf 32438613270563)) (node (lf 855785096552530086) (lf 1843297) (lf 1245208) (lf 855785096552530086))))) (node (node (node (node (lf 1327250) (lf 106115288719529) (lf 123710025212121) (lf 100066027552796)) (node (lf 118209782161559) (lf 4362477601) (lf 136355080093924) (lf 126458870415456)) (node (lf 123705863938201) (lf 14430150867) (lf 8121147479) (lf 123705863938201)) (node (lf 837765199746654370) (lf 6376104027) (lf 3285391) (lf 837765199746654370))) (node (node (lf 9887797112474236461060) (lf 549471593488007194) (lf 15369789603) (lf 126455112319016)) (node (lf 119307817394327) (lf 14228750533) (lf 59930162339885) (lf 2080894)) (node (lf 15369314467) (lf 1761367) (lf 136905573990584) (lf 15369314467)) (node (lf 12819226795) (lf 68725987057749) (lf 3277083) (lf 12819226795))) (node (node (lf 14027071633) (lf 138550948757660) (lf 57731273482311) (lf 126456051843126)) (node (lf 51129505521677) (lf 468418346409820168) (lf 140203773452463) (lf 51129505521677)) (node (lf 10847144907794660253730) (lf 999917328870719638) (lf 17114816699) (lf 10847144907794660253730)) (node (lf 106114751766673) (lf 123709890863261) (lf 3260747) (lf 106114751766673))) (node (node (lf 10470228114) (lf 140200686117051) (lf 1071983720075411622) (lf 117661971955796)) (node (lf 1318945) (lf 15906513101) (lf 2007219) (lf 1318945)) (node (lf 468400752277372936) (lf 66526426865689) (lf 140203706269886) (lf 468400752277372936)) (node (lf 65425170161687) (lf 123710025195735) (lf 3244417) (lf 65425170161687)))) (node (node (node (lf 37384200716293) (lf 136901614297257) (lf 1013431976714764448) (lf 125354795368476)) (node (lf 819742003801809042) (lf 12953575585) (lf 7181459499) (lf 139653010145376)) (node (lf 123705863905425) (lf 14430134419) (lf 8523800631) (lf 123705863905425)) (node (lf 59376648142860) (lf 4501428942933745877018) (lf 3244301) (lf 59376648142860))) (node (node (lf 1433745) (lf 9224227823600260169882) (lf 1876069) (lf 139649252048936)) (node (lf 1269787) (lf 1630279) (lf 139104127590605) (lf 1269787)) (node (lf 15302197410) (lf 4353854988144777773078) (lf 2056315) (lf 15302197410)) (node (lf 1450033) (lf 68725718556701) (lf 3227943) (lf 1450033))) (node (node (lf 369322658980085779) (lf 35738356244527) (lf 4353900032388126785574) (lf 139650191573046)) (node (lf 1319069) (lf 181426532859980) (lf 974947) (lf 1319069)) (node (lf 100617059377319) (lf 66526426882133) (lf 68727664902236) (lf 100617059377319)) (node (lf 483379) (lf 139103053652125) (lf 3277149) (lf 483379))) (node (node (lf 30238247673875) (lf 140200686117039) (lf 57731273498665) (lf 1736788)) (node (lf 35736342732825) (lf 1712209) (lf 1859795) (lf 35736342732825)) (node (lf 11342766217) (lf 8120901657) (lf 8523817057) (lf 11342766217)) (node (lf 531454995955236886) (lf 140202833862815) (lf 100065759117336) (lf 531454995955236886)))) (node (node (node (lf 22541666230281) (lf 136902151184537) (lf 6913040483) (lf 139648446742556)) (node (lf 48380659310614) (lf 5704884293) (lf 16040943787) (lf 138553766936676)) (node (lf 1335331) (lf 414379549934633028) (lf 2039929) (lf 1335331)) (node (lf 3288719403) (lf 14698569883) (lf 3260687) (lf 3288719403))) (node (node (lf 1140957193) (lf 12550774941) (lf 59380608049250) (lf 125355869110316)) (node (lf 50031738724379) (lf 5973270597) (lf 1067481769849749676) (lf 50031738724379)) (node (lf 30239321546787) (lf 119311441748167) (lf 8255266875) (lf 30239321546787)) (node (lf 35737416605737) (lf 139103322218715) (lf 3244331) (lf 35737416605737))) (node (node (lf 1728659) (lf 35738356211743) (lf 131407277777095) (lf 117660629778496)) (node (lf 6375596055) (lf 15705260236) (lf 1007699) (lf 6375596055)) (node (lf 127005875364007) (lf 8120901719) (lf 2089087) (lf 127005875364007)) (node (lf 12550856883) (lf 9298167940976408625308) (lf 3342687) (lf 12550856883))) (node (node (lf 47832447000599) (lf 140200551866527) (lf 8121032805) (lf 123159664394326)) (node (lf 53330676293657) (lf 15034097868) (lf 16980582645) (lf 53330676293657)) (node (lf 128104984289417) (lf 123709622509721) (lf 8389599297) (lf 128104984289417)) (node (lf 105015777091735) (lf 1008928926708973726) (lf 123155503644696) (lf 105015777091735)))) (node (node (node (lf 92919001391241) (lf 1116998273120665752) (lf 6913024035) (lf 116559507521576)) (node (lf 10805780631) (lf 6778560517) (lf 59930565189677) (lf 138553901154406)) (node (lf 11476983971) (lf 50583441154116) (lf 66528373178456) (lf 11476983971)) (node (lf 4228243495) (lf 68725718605909) (lf 3227927) (lf 4228243495))) (node (node (lf 5435957257) (lf 16980123821) (lf 15906676963) (lf 116560447045686)) (node (lf 837756402579759250) (lf 5436383241) (lf 69826438291503) (lf 837756402579759250)) (node (lf 56628540153895) (lf 999917878962176198) (lf 16980599003) (lf 56628540153895)) (node (lf 11215908654132681342992) (lf 123709890928845) (lf 3277119) (lf 11215908654132681342992))) (node (node (lf 10537345171) (lf 69823216705591) (lf 1071984270166999238) (lf 1572928)) (node (lf 12819095703) (lf 7315497029) (lf 549504032302579762) (lf 12819095703)) (node (lf 26940786663433) (lf 66526963769429) (lf 140204578693311) (lf 26940786663433)) (node (lf 12550824083) (lf 53332690001951) (lf 3252619) (lf 12550824083))) (node (node (lf 10256777044239291965458) (lf 9371810785588751483038) (lf 136904835916005) (lf 136353804124246)) (node (lf 106113677910169) (lf 6107603027) (lf 16980549845) (lf 106113677910169)) (node (lf 58827831877675) (lf 136903762026649) (lf 1729451534196670528) (lf 58827831877675)) (node (lf 855785096552530070) (lf 53332690051105) (lf 136349643374616) (lf 855785096552530070))))) (node (node (node (node (lf 872488965) (lf 106115288719513) (lf 123710025212113) (lf 105563585773596)) (node (lf 100615985488019) (lf 35738289045536) (lf 128108541542568) (lf 1835104)) (node (lf 123705863938193) (lf 14698586323) (lf 8121147447) (lf 123705863938193)) (node (lf 1053937981860438178) (lf 6241869851) (lf 3318163) (lf 1053937981860438178))) (node (node (lf 112161730035853) (lf 12819325107) (lf 15772475619) (lf 1376296)) (node (lf 12416458905) (lf 15302492357) (lf 68726792233005) (lf 138555109113976)) (node (lf 15369347235) (lf 48934106488855) (lf 1121530463204868280) (lf 15369347235)) (node (lf 12819226791) (lf 53332555767837) (lf 3326235) (lf 12819226791))) (node (node (lf 14027202705) (lf 138551351410844) (lf 61029942616103) (lf 1490998)) (node (lf 50579682598938) (lf 468422744456331272) (lf 131407344877742) (lf 50579682598938)) (node (lf 10847144912193109418018) (lf 1777753) (lf 16846119099) (lf 10847144912193109418018)) (node (lf 106114751733905) (lf 139103322218653) (lf 3293515) (lf 106114751733905))) (node (node (lf 14228357266) (lf 106115691372719) (lf 1908841) (lf 123159530176596)) (node (lf 18144022470681) (lf 14832738501) (lf 2056419) (lf 18144022470681)) (node (lf 57177826205704) (lf 8120967257) (lf 8523849849) (lf 57177826205704)) (node (lf 65424633159703) (lf 140202833862875) (lf 3277185) (lf 65424633159703)))) (node (node (node (lf 1122313) (lf 136901614297241) (lf 1013431976714698912) (lf 126454307012636)) (node (lf 963857191877664914) (lf 12953526433) (lf 16040960235) (lf 126459138850916)) (node (lf 123708011454617) (lf 14698569875) (lf 7986798679) (lf 123708011454617)) (node (lf 59376849494028) (lf 14967087323) (lf 3162383) (lf 59376849494028))) (node (node (lf 1433759) (lf 12953542829) (lf 57731139264581) (lf 105564659515436)) (node (lf 32437673631771) (lf 6912925767) (lf 139104127590573) (lf 32437673631771)) (node (lf 15302230178) (lf 4353827965996922093590) (lf 8523849851) (lf 15302230178)) (node (lf 26941189365801) (lf 68725718491165) (lf 3309863) (lf 26941189365801))) (node (node (lf 1237139) (lf 35738356244511) (lf 4353927054535982366758) (lf 1523770)) (node (lf 1810589) (lf 1794253) (lf 974931) (lf 1810589)) (node (lf 127005338443943) (lf 48934106603545) (lf 16980599021) (lf 127005338443943)) (node (lf 3959873587) (lf 8265136760400524181660) (lf 3277151) (lf 3959873587))) (node (node (lf 47830433718291) (lf 140200686117023) (lf 8121032807) (lf 136353669906516)) (node (lf 53328528777241) (lf 6510223377) (lf 1859763) (lf 53328528777241)) (node (lf 15637749927) (lf 123709622509781) (lf 8523817025) (lf 15637749927)) (node (lf 105015777091763) (lf 140202699612375) (lf 105563317338136) (lf 105015777091763)))) (node (node (node (lf 1677860873) (lf 136901614182553) (lf 7181475939) (lf 94569274638376)) (node (lf 48380189523976) (lf 6778626117) (lf 9224444023324234498218) (lf 139653278580836)) (node (lf 2886000675) (lf 50583441154130) (lf 8121147497) (lf 2886000675)) (node (lf 3288719399) (lf 9224371956933029675162) (lf 3293455) (lf 3288719399))) (node (node (lf 3288473613) (lf 16980074669) (lf 57181383442500) (lf 1409068)) (node (lf 10404368998033204142098) (lf 4765294601) (lf 1135037413527748780) (lf 10404368998033204142098)) (node (lf 56627600613411) (lf 122610110881991) (lf 8255135803) (lf 56627600613411)) (node (lf 26941055115281) (lf 123709890977949) (lf 3309867) (lf 26941055115281))) (node (node (lf 12013723795) (lf 69823350956087) (lf 131407277777063) (lf 123158187999296)) (node (lf 10805829787) (lf 1679437) (lf 811091) (lf 10805829787)) (node (lf 819750800968704162) (lf 5973401625) (lf 8523800639) (lf 819750800968704162)) (node (lf 12282388643) (lf 1826911) (lf 3228003) (lf 12282388643))) (node (node (lf 47832446984211) (lf 140200551833775) (lf 66527500738601) (lf 125358687682646)) (node (lf 87046200935750735069642768) (lf 14027423888) (lf 16712114405) (lf 87046200935750735069642768)) (node (lf 8560118009301034123400) (lf 136903762043033) (lf 8389402689) (lf 8560118009301034123400)) (node (lf 105015642841255) (lf 1144037465621479582) (lf 125354526933016) (lf 105015642841255)))) (node (node (node (lf 24740957921293) (lf 1531963) (lf 13060772241828668530722) (lf 117659019165736)) (node (lf 10268893321) (lf 46734412128261) (lf 68726792478765) (lf 139653412798566)) (node (lf 12013854883) (lf 119311307530437) (lf 136904835801273) (lf 12013854883)) (node (lf 7449468967) (lf 51133398294557) (lf 3277079) (lf 7449468967))) (node (node (lf 3288604689) (lf 16980123805) (lf 130307766132933) (lf 117659958689846)) (node (lf 981871590655615122) (lf 7046995977) (lf 1648378493627318318) (lf 981871590655615122)) (node (lf 30239724199971) (lf 999917878962176150) (lf 16980598971) (lf 30239724199971)) (node (lf 106114751783085) (lf 139103322218709) (lf 3350935) (lf 106114751783085))) (node (node (lf 14295441555) (lf 69823216705583) (lf 1071984270166999206) (lf 136352327729216)) (node (lf 14966579351) (lf 7315496973) (lf 2056437) (lf 14966579351)) (node (lf 26391030841352) (lf 53332287332377) (lf 140204511707358) (lf 26391030841352)) (node (lf 837769598262853778) (lf 12913153249393756520478) (lf 3187075) (lf 837769598262853778))) (node (node (lf 100615582834835) (lf 1581121) (lf 128108608659625) (lf 138552827412566)) (node (lf 123705863954585) (lf 5704933395) (lf 16443547861) (lf 123705863954585)) (node (lf 58827831894059) (lf 136904298930329) (lf 3195139) (lf 58827831894059)) (node (lf 828762948696850582) (lf 6510321697) (lf 138548666662936) (lf 828762948696850582))))))
set_option maxRecDepth 524288 in
private def p2484831 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1bb618387928d7311a435c46e1839e1c8236fc2050dd91b6627b86e08bb313e436f45c189ee1b622d8c4150895165613582908b130fa420644bf85f601d419644098b2a00a21e9c2cd0b1216c21e8c0b70449064616684bf0b8217842ec40cf835600c2000c0010c6e1f0406781910cb90b8e04581fc832306442a4831307a21ed43e4856705c610241e987cb0aca158c27586cf03520a3c0fd43d3840a0f4c2b184eb03f6053436743d381ca180436783650de20e46034809485c7152418987b50f920f441cc8291040a1f2c1c883d305c61f443dc86268fa30d1c1a6836508220fa42f9439187220e3c2b147cb8ace0e643e547cf8f4e158c0a687cd89d607ea3dac54906261ed410387c905211f2e31683610f711f2613587b08f8300043e086368f8f11d428e47c18f82191a08fc11f09e51f061cc850706c21f04348851d08f604a431345a98052163c2ef85a88bb713042b045bd826607a2130c2610b7a00a22cac5db0b291f160e586ca8f871414283863e8f83141c28e8317063a1354218854c8f7f141c23b851c8f7b04f40b047bb83fa07ec040870a8f7311ec2c0851c8f6f05340fd47b58206043c1e8400180021ec62b386a48f5f0bec18b47ab8462193a3a3c5010e8d10160348200876f0bec1a6831684cf09a4133803080030edc0008647080a189a203c5070f49101628383d586c211ec28e400187aa000432e8313080a06242a487aa880b09ac103810f0522158c2b08407080a06843d780410156033c0278066800300042fd45a1838e16823d3c5650ac613ac24981fb02a2131a2e1c33f09e207fa1e2c27704f200c21dbc001076e17ec32e81890a920f142e18732878b0b8c17b43b7800217ec1ea81890cba043c3d381c703821ebc20281890a921c4c2b287b1078a0edc3da84c70926158a3dac5650f67130416a47b1848a15142b147af88220fb401847a78a92043c3d347ad803a01223d5c5450d660f1412247a988de1dce1b087728f4f084414885c384ca170a2dcc2d10b711e961b0851c8f470bec197472989461a420a7c14f098a117a1eac5490626033c1e8c3d5059e0f422e1c0cf0489000632e80010ae61a1a2c0c4cf062d00061b28399063a0c5c26d84cf09aa0bec17f82fd0a3a15342b384990946129c24f86a50e521a4416685c30bba16042ce846706ca0a4c237829b057e1a64000809b012e1084068844100fa137c2b1824904ca07a4327811704411ca61f4867a89c31384394430186020f6419547a180ea025a3cfc42909e51bc610286f08f3b0d041a1830b07ed193634f85110c991e6e1b9833e8b931724166479985f61e3a3cbc35f01351e560e581ec8f270ee41cb42ef85de0b223c8c2fb06961da220ec41b083a1ada3c7c3a5062d1e36038806d0afd1e2e1b985248f1301d428981ea8f0f0abc2264785838a06fc018478386f214923c0c3690ea116462c880288eff0da43a6477d882a11223bdc2150d8d1de610b86c68eef13a426f8776815313a426f80a906451dde20982e106451dd60a881fa8ee7141428e47718a3a1dbe26684368edb02240ff476b8b860b3213ec02d04f91da614c83188ecf0e9c18b4765810a0d021fec3fd01291d8e1af80f501291d8614c843709ae0c623afc3a70eb30d6c3ac475d86be1d423adc2990dd11d6614c831c8eaf03d43a64755842a1d4e1bb85248ea303bc3a6474f86c61d3600d809a8e97137c3a4c20f06fe14923a3c5030d3d1d1614c84368e87140c1b0874188de147239fc5390d4917160a481fa8b0b0b342c285c48e7b04e412c81e889a7153426984348e7713dc1bb86e08da303fc3684739810a07fa39bc50706ce147239ac13d08e6058a399c10b038e084414845bd8b2a176c2de473189d20c8c29d853d05470a8c16a472f87ca0c2c19e472d810200c2395c30706451ca60a884608e3b09ac38e472789aa0c5a392c53304411c8e26984368e43143412e81ea8e3f1704166471d8a72158a13ac27304ea00c238dc3e90ac516262c485c88e3309c40fe47178a7614f416a47158af21a1a389c26d04de00c2388c415086d1c3e08c81768e1b098c0fe470b829a00c2384c4f50a411c1e24c818e8227108422040db8816104c06d81128e0b09e40fe42e785d20b9c2a9470386fe14aa380c5390aa51bf635186a50a7212bc37e46ff8a721bf627d85528df713dc29346f98a8a08b237bc14903ae07fa37ac41508d210da379c26b0ac114ae27a852a8de30534377c26704011bb60e0814d02ed16860e08030825f05dc08c812e8b0f161c2d046eb869a1ba617d83188dcf0fa419f435d874e0d7418e459b8b36168e2f085a28b6717842d946e5842e084432f46e38a72157a370c47d0a411b7e1b885248dbb00a416685910bc2170236dc1fb03fe037404746d988fa148a36bc30506811b5618384f28da70c1419e46d1821a00c22ccc0290b121662056c0ad01c51b3e080811100611b361a3851c8d97144409e81e88d93083c363c37d09f21492362c30f09e515fe00080290afe17842c845838002160c2c046c386160d12360c3b90d7f0f2416a46bd84d609c412146bb805600b413d46b9882a10d235bc001059a16042ee85c28d6b0efc2a945b985a60f4a0ddc0290376163c2ef85b88d6715042a182d48d63041c07d80308d5f144c03a8353065d1ab634884690d31) (q (ReplayFast.packedGroup 6 0xfa41ba840c81ef16a407b490589d613c42af84550679240e124824b0ac6151432748438a1a210a480c62b0ce223fe3b0869486930e9c17d8349062d207e276881e91fb1cfc27e88498772154a1e8c2fd07a11f4e00b87d2896f0dcc42444b389660b4425b47e189ee1f821e8c4d507a11f4e1b482ee871b14dc1c6479986be1e620e8c1d10fa522ee10688ba90ab13d442a48fb8c6e202e255880a9003200431b45e18a82178237cc4270df123e602780aa91ef0dfc29448f58496174a429c07506a6214a479c13d01b923c604880aa91df0ef416a48ed853a10da475c357012923a617082f691cf19bc182867c88d71054235843491cb07f4044800491c7054442748e184c607540fd40238eda008c0ff484f88fe213a3f0c42108ba1f84168848f0549237e13382e300612376027800491b706c446448d9861a02241a2489f89f2227a3c3c46b082a1e1a46bc54504e2158246ac1d9011d234e22a855e90ff13dc43f48d1829a09dc0fd48cf892213ca2e2c1d70b89207640e832e919b073426e408783b2099c043803091970d7c1a78674810f021c0fe48c98812169436e80b70a6a088a463c0f50efd2316008809a82ff1dac0bf859291870f9c2a1856291830eb441248bf8ec21a0a45ec5770d4504b6001812c917721a4272848102a21384294833b83fe0cec158476d83b21db245cc125000920f61cc8316902b0c141b784fd077e20f2187c543102901461878051072d22de10881c1838e07041338031116b020410048b382660a440d681608ee311dc14c83610ee122c6262826d0ac122be1058081015522b606f83f491570c8c1498436915316b42c946b589fa1ad2225c3e9067906660cc81970895229e14c86ea914b1084451c4fb08812286283851c913f0dc4293489d856e0c6244dc52111331204159478389f21e0a44bc0e5052122561a787a0912701d42e9457f842614a226dc139026a15fa06ec51100ea0d5c157832f09b607b2046c3e9067a0d0c274830d011a03742b14891860a21ea447c30506e221ea446c2af0f451bee24186fa90d711f4435488b88fa1bea444c4f70a4920ce1eb8832910f09ac379845703f522161ab809a910703b404d47058de6159427580df0e091f963f28200910313dc106887f8906148a43ec20d090213844344711853211ac388487b86820cf406f804f01191e761a183410f3a13c407082e290f3108427a82d109520a9615284408b17163c2c5802490ef0bec1954875860a0c8a439c32b09ae1122438c42709e521be03581fe90db072c12b86ca90d710843efc7df08c121a6240852290cf13d4292486580361cd2431c01b012d21861bc852085d310fc17482a690bf0a6442ec31b10b7135c21b485986fe148242bc4f50a45215629c84f290a703bc04a48339066157a428c4a91011213e2108460909b03d43cb484b86e21b4a0d3c1a703521582424c3e90f16138c19e41878346061a423c09b00120c6236ac4f90da9061e08e8186908b082429248438396095c0f5484186e60fa419e834309c613a4186878b0e36083406e808c8e1b0754386483f8886121a41ec2a7064520ee1d983e7081920e610382670e5b07ec0fe81550e5920de0ec8004906b130c2b0483389721122418c2090fe613940fe482f894610d2416c46108ba06a40ab482b86e61482414c0ed0e9d1f7623e87dc904f0dcc2c447dd8842118422e84c50fb91ba61a786e8904b0d3c3d74823815e039c063482186be1e3a40fc4e3088110ce20b84328e7b073c39e4811839e01c4408481d89ae11321e8c4db05fe0f422d9c5b30b2116ee0e786ca837b00a42dd81bc903709ac0fe4819883210d240bc26b0e35205618584f290270fa4207481184b607aa407c8090d2120360db8166901712c416a4809895a0b52403c2490ac1201600a80f30135200e16d87fe900312bc34842dd85ba0c7216dc31705b60c623ffc5850b9a0ec21c6c2fd016a0e7c1c2838c81ab03a406a8094870b0bf41c283168ffb16a407c47fb8ed2188a301c23f0c051fe62d681468fef105c21a439b85fa0e6c18b47f583561322035c1d90047075c0024021803e063c0c58023004207340bd817902fa1dac2e485830b320bfc058806b00991fce10485228ec30d8c3b047f188f2059a3f7c2410c211fb600d81668fc71f8c1a047eb882a11b421a47e980d2025a3f3c48f098d1f96027808e8c1703d4076860a8fc7022c1fb833c8ecf0d7c3b347e188ba11840d484c88fbf11740d487dd8232055a3edc1a1098d1f661cd83a30b911f5e288813d08da1f5a1fec07505f60d7c1fe47d7882a11321fec4bf07fa0c5a3b0c4790ec11f5627d86928fa70bfc036804c803f06dc00f818e8fa316dc0c047c182721f023e5c789097e09241eb85628f9305e42bf47c1826a1e323ddc29b06391ee624c84348f6b00ac0e4471f8a1a07a237cc4c108b91bb62cc85d48bc3130421384968bbf0d541b685f28bbb13fc21184f28baf075413886f88ba7072c0f545d1839607a225fc513097d16fe29e86ec8b4f16fc2d342cd8ba60b32014c5d3005116ae2e985aa8b8f174c2e8441f8bba107a2d6c5dd0b5916762ee859c8b2f178438f458f8bbe163a20fc5d7083d0b362e382cc8053165c014458f8b1e00a22c9c59300511e4e10587ba897f0d3c25f477786ca026a390c3bd0eed) (ReplayFast.packedGroup 6 0x260604b81e702c5256e13f81f110fa024c26786d9056625d4046801b11220d8c18b8399012e01a41a0830b1272250c410895b0a221a124a1c69d0a22192a49cc8510e01224631e85110cd5207e0f882091122194c30d894303e2082432981e110fa1b64159897512821d3c49c83ff103d2246448862692f71384311494187d20cf449dc34309d207d438d48918a4222440f8887d099e19b44bc8363062e006c04d8399109a03944138686912325040f8c09303e2224410682130c761444289865506e224ea448c1f111220dc44b182090cb922460f8889112f6186c31282090a2218624bfc6990cba1444104864692fb1a3c288864292f722440f88975060a21f404982b30dae0cf400d806907d221ec0f881e1103e0da404b497592ba08244b9c95912c9257632a850f0cb52246290846703e221f4049847d0cba1a4431382090036258c3238891129a11540b181e7012e0da434383e9077a0ecc4ae855e92c30efc19d49578cb2082437c481f8cae082432047578c36187c10485130c3107c643e809303e21d5c106857712ad1d5e40f834706f2189c3ab8686903f207c106896092db1824287860e903f07c42bb827f0126086440f852108ce21f434886270d0e006c0b3828501360d5c33d8305129a25b41de83b312bb150416a481f8a4221f424186d90c4e0acc4bc801b060a1b5c19e806907d21a1c07a836901311ee60b5884e83e307c4106896106e2258a37cc6430a2619da0f8c27f10fa024c10c86a30f720d1c0f8831f8c4e244c4b941f186e225e421683710562147c29c86f9084211840f884f30daa0c7c407881e8f7321f435185390a42119c4ba895d10fa14e43dc497592ea1a8a4bcc69912ef143c33d49758a42119c313836912e7006c0b38883036a25c6308896f848218da4b6c3e90e3607d43cd496b8c4a143c30f49698d0a143c33a49678cee143c34749598a2225624b2c6450a2619e24b1c6470a2619ea4b0c5210902257e32385110d311ee626686870d221ee435a495d8db21a1c34c83bf0d6a143c21f88750cf5255e4ab852109020acc4ad85110a2624ea4adc6410c8a02344acc50f0c7d255e1b88379129319d428986409277148424082b3112219e246dc43f0aa50f8e2ea83e283cb08e40f2807100da193c46d82869263022448a86aa92331aac2bb868c90fb022435247fb8c76144432d46058c0a144430747698c76144c32a457f8c96144c33f44e186c61da2044c50101121a8219dc32305ce0a9a044c50d0676138432584f501111386286833b0afe142c31f83731275022619d850d0a121914044861910d2143419d857f0a1618fc1b986410112186410985710c750cee284833b0afe142c0448625068e14042678930867715fc044850b06760dcc492887d0c3d0cee2bf8919041a12040a887fb09ca0cec27049199292022448c494989ea1fee3fd820d10d11fee04486268aff0224285850d0a121fec322863f0c3212044a4857f0c76254c2b5864a92a713d441549498a1a1fec32089490ad2192a4a4c50d0ff6142432280890c32120438447fb8a121a644a9808912921fea4aac043008e05da3fdc61d06c6133c36c87fa92a70834240852892930224286850909f2254c2848699011213e44a4862692a7191430c8951890214824a7c48108fa188a4a4c4810a4d022628080890d41166e04b809b01a200fc0de40898b36022432e850d0c8e142c27c8948929b0dc418284f91297133445549498cf60dc442249438ec219622cdc0890cba1424286859b1285251e1d28580928b19943b08676927715a4320459b8d32191c10485c112790aae02580b70b3601f2044c56b0d4624ec28489430d3213d404485550a1615c415587e110ea1b6449e47e18a1619ea155c27d0cea24941bc86650ec219dc154c47d0fc109f61b98686811315c4267829301120d1c13e837306e20c64333427d868e142c267867506f20c6433240898a1619ec27a857104fe056c28680930112190410c878a811315c4044868706261b6415582e1082603943a7408989ea15c404980890d0e1b64336881505ce1c8406dc0cd00c902262b8827f0aaa024c343830d01120d0419f81d909ea0fac41586d908b2114c15482a7040613cc170853f00c209f406d49438a021a8249dc5710a161404267839912760d1c49f89430d120efc18b866e92870d1c1cc85710a16133c4a1867506e20c5c3334943868e0e64267837906e60c5c332493f8d4e1a2c1b9867e927724dc35183990a120efc49f84f50a4224ec4a0c47d127924fe28089390cdd24f634887610cd924ee335893986c6160249bc5710d0d24d609981609267200435149318d3619e410688810bb21a3c3b4866a925f0d9428e4527841a149a496c21310fd0cae157832a915322a40a34863823205620abc07506ae218a08ec11d02ad24ae119864e925303bc04d492782760592487c1cf121d1c7e0e582570e3d24961b982b0924715dc3434915922a1a9226cc4d9099a07a2490c1a10991247e1078738923b1a64436c86d0c8d246e0e58788923318842b4862a922f189c348846d0d3124562b48686922711e4348491186ee0ac2177c01905dd243e12e871e895f13ec2a984af0485180e310862b074e180a47bc21511ed2436251854c9217128c484c5310a99167e204859f00f9241e10381fc8b53))) (q (q (ReplayFast.packedGroup 6 0x191421084c105aa0ed4185830f072e016405e47b38a0a140c3e1867904d61bcc46187b28a3313ec1e185188fbb14143ee84df09d214e42a085430ce219fc16a82a306de0ef419147dd8a0e14143ee87f98c96205c33f47dd8a0e1f7406d871b04d618f23eec5050cca1f0c38c86b504d612a446182d48f730eb418b478f847e1a8a3abc69d0ae61a123a8c6870cc215cc35186610d0e062c11f836b0ea2184238cc4ff0792146625687008317189c33085190316197234fc1d50e31062e33085750cc21a7c189887d127a10b423d86a30a7213ec00d858103160e6440085528d3f19842ba86610cae21f435180930d3e1b0e282867a8d3f19b406dc3e9060a0dbc1df833f081a013c06d468d809e0192341c7610cdd199e1e183b505a9195e33086670e2a195a333c65d0af2198600586a08c5b15140ea84f28c1b15e432e4607860a181603584f28c0715e431045e98caa15e433a444b86e6112a2cdc37307d2147e159833c8017002c27c84f70a3d07c6270869083cb137c272888682d722f4343403f8cca144c31e400b8112002c292816b03ca166c01f85e90c061e2c32b86850a221904333887f03e1180e0058525011207942cd803f02d625744b985e9004a09ac1a384cf09c2259c43f896b0036025c03481fd040213ac316459b8016148c24085c10c06002c0f2858d8f061a1a0f2c1e50b3605ac0058525068e133c30285d90c0e1834330866710fe19b42c083a50b19199e135863509d607f40fd83390aca06a443146619286251c448460d8cc2251c329460781121aac4a386728c0b166c4bc41e58b360fec00585250112133c39f887d0c0a21fc30389790bb208fc30681e51121183613586f30ac60ce41f786f1098e0b4424783cf0e01181e302800b10fe166c0b584cf12ba19642ec84e10ca51816303887d01121cfc2cd83fb001614941a380930c1a0e0411f8635112218141d385808c6b09ac2b1833903fa0804316c1d7034e0562306c6070b36002c292834706e225ac00d8929047e25b2303c59b02d6002c29283470c3625742ec8653003616041ff87968c0724f4313459b8016148c2cd84810b82133c49e894f09c218722cdc00b0a4614941a3816b090217041b8860707f6119c04986030c1a189c266801b02ce058c0cb862d105e166a316c01b02ce06b4330857f04d6225c3bf460d8cb21be4306826b09d6150c0fe81fb08ae22b42b2460781121cfc233809310fa1834316861f0c36144c30386188c5b133421a84990e020f2c312c7810c21183632c86f90c0f09ac379856308ae08040fd80df11a90c7e316831f0d2d180e1fd893083e3133c301416b801614940b581f10d0e0dcc4bc46038cce138434145e986e21e0c4b4403f8d1a1a7c1b9803e83e305ac0058523099e12042e086870f0607c4270893d0c4507c649e861c82d707c4005816b10fe147e267869109c219b20b5c00b02d614941b88978863f1d8433941f182d603d400589790bb2189c336801b0f2d05ae00585250a4612042e08347063e22f207cc69f007f143c340400b899e002c106881f0a3e002c106881f099e00fc41085e910561a1a01fc81f00160834267851f0016083401f881f03e221f428a84cf0a420d1c18b83990bd20c94415893f0c821c0428884e10d0a1a0c210887902d622e4427830d066e03e22f4c4cf0562256427089650f721be201fc81f00160834267803f0a3f120c24081e589c225f201fc09303e2002c10683fb10fa084c40f84cf06be0c5c1cc803f03ca0acc4a187010ff6133c3b1806909c225f425484ad05aa0fbc36141e5812607c4005820d07f621f4109881f099e1d9c1af8317073200fc0f286610c0e14e438084e10cb221e425682d511720fbc18580bb072d0796290809303e2002c10683fb10fa207c267876706be0c5c1cc803f06320a4c1cd82db0ec603d4426851f03ca1636270869483cb134426787ef09c2005c321863503ca183228fc421088205ac45c884f08be0c3419b84c10d4603e629c84ad10aa0b5402c8396807f0e044ac852109022592005c1f10126133c31283470a3e002c10c827f007e1d5c30e882b062e18841d28602807f18941a384cf01f200fc3c785e8807f03e401f80930016086413f86250a3e16343b089568bd303e4267803f0126002c10c876711fe16ae11f861081f300fc0058625068e07c431e8669003611e44c0403f8126002c10c827f0c4a147c1a381f110fa133c01f889112ea0c5c415839901f2250c1d281e78d0a144432040f98ff20fbc49c403f8126002c10c827f0c4a0d1c43e85150112133c40f8317117e0e941d687dd124a190400d874f012e03440f3815f007e03e42be85ab0bd122fe31284cf103e0d1c18b80930016086443e85150fba0ac419b83250ff224fc1ff874e8ff314e414485628b1b20ac45f400b801607c4267858d12f618722c6c9830017189c005862512fe147c4bc882b118e1a1a0c5c1b502cd0096335850f0cc9002e31382090c4a207c005865d068e133c3c784210a3e006c3a7828502be04cc23089250d0d002e10481e10cba108428f84cf068e0c64149844109320b6c221842d100a24cc0da818b031e002c00d882902be00940cd81170ff2163240fc1f10cd918960f884cf0a42207c4ad861d0c32144431284e1129d256e40f80930432256c4c1c1f11279) (ReplayFast.packedGroup 6 0x3e40b580250cb619ac339c2b3096d19ae1b982b31281196e303837307d2083c349874b11a614a2012c16b0016196c339820f06fe1b242928529004a13dc23386808cb7181c10785c10d921816302862682d7002c0b589790cb61a5c2f7465b92f219ac32d869785661a4e1bb820f0eca138c292466b8cd625e2340c65512cd19ce2f9850f0bf119ae27a86070cc7083c3a9466186ee14a232dc00b0bfe002c32cc5770be9188e031861082d705ac23e84670c0e1b24311465585321dba311c6050c46187414c876f0c45181633680db0d2105ae32e860502d50d461ad83510cc919361e2872c8c0f002c2fd4605801613d4291820f0bf503e607c86018d4a143432345818c9a1424286864489df15c432044d18c0214342f644cf89c613ba265c8990a5103e607c86a08883017400240db899a036a07cc0f9099e1104265837f0a52149427184e50d4a0dfc28584d1011213be159876489a319ec22cc91f08b21d92265c00b0995133e220800b041e132e30085ef0ad617fa220c0f9001613d4220878b10ce0dfc300850b0be5110607c800b099a083c300807d0a1617cc4a9846708fa17dc3d987450be103e626580f90882160426884ef099d16060448377010a0acc3ce44ef89a22464285856b0cfd13461bb84d109ca1492268c377010a247c29484590f39133e331850b0ca9132e27a80f90a4614942208377011217043648467099a1f8434b87450ce503e6005820f01f1110600580f98c0217bc2b885f481b70a6423c8436811303e4284850b0cf101f630085090bf1016603588e48017002c02c860500fa1984281850710fa0224341864507d21102044c6610a0e016403e887d0c0a024c06d83e90112191a06dc0db0f85110613582050ac613ac46888df0d9e071c2ca417f85ca110206dc15104d60814044820103f60fb446a408982a209ac10287cd0ac501f6267807d0cc2140c06d868f01121384335408980fa1814044800b0cae1a0c1f4836f05661b4a06dc07d0cc2140c32d80db0aea1a7206dc07d0cc2140c28386450c0a022400586570d060fa4049853901b613ec371871b0cd609dc1b285810732131c254855280fb01f4349866080fb01f4330865d017715d4351408b8562119203ec059099e02ec29c866109de181c361866d00fa138432c84fb011501f6267807d09f607c203ec3650b020e6402c860507d214e42af84c104ee09c412481e10aa601f435e830d0117108445c806b011501f61b284d1099e0b6c2c085050996090430880ed11060e7c3278095050e00ec110822301a6012c03e859d02fd181e28286050126036c33d44ef8a0a181429c84af8e3619ea186c2410d6212d4172840e8317130421384648177022439f808900161aa402c8151099e02ec0c5867306ca16041cc87510aa6138434b847f084212a43fa845e8317022400586a90a0a1a0430283bf09fa0dbc182851f067502ee044800b0d521414340866300b2054430284cf03160c3433983650b020e643a8855309c21a5c25684a905aa22e41f2830b072e02ec257430d89fa181c277830d0405062e044800b0d521414340805902a207541018069061a19cc1b2809501da062a3a8c4fb09c21a5a186c4fd060a0c3427946578e8e1aa2307c5790cb50aae06982aa8c0b198430285030d0a0dac32b85070c8a21f43ab8059040a09ac2e2823f0c1e03bc04a80690d5720dc0fe406180c20012341c6830a06141433c46838cfa143c34d46058cc2141c323805910fa195c302815104d608142e2876d0009077e02981de8c0b195c43e8059012618143e1815104d6081430ac1fb040213ac0ec808f01be158a302c059001619f4289864902a209ac102806b03f5147e2108604863f11d4348430d885223720c5c2390c29022e18684f280b3189c0c5827f0ea2016418f808b0cc2140c28380010a3e09ac3e186450c7a0fa41d9864391de1504260855e8a3f09fc330800111861b0c38d85410c85022e0c58751063e022c28f826b04da1a0c349c5070c8d1a0e00586930c921b3c289867d0b120dbc341451f8ea2062c18f808b0cc224f446186c307d21c6c2b2854105aa13a41f4836f0d56147c26286ce811701643a8818b04fe0c7c33085070fba15042a1808b0aba09ac137826d0f860b5401886cf0d560bcc31e8001081d022e18f87dd0a86150433080590ea2062c13f808b0002190e477866c8117062c3a8831f0fd21f742a1854109d2137c27586610a0e140c40083650c86022c323464387d2190a045c3e90aca1314367881301160b52400c7f907d21594335863d05aa131404586cf081d1fe61b782a310e91fa636186608fbb1984283818b063e1f7413586468fbb1d4418f86610e361b0a321c2b300361fa41a2431f8112002c35487b100b31d440c58059063e198428185050a0e190c325869d0cfe09ac1f4871b118615942a084c505aa1b3c48086ab86de1c82321c507012614e436180db0e3609ac32187610c790c7e0c5875100b2002c04486a90d561a5c28284770d020c7c3d9c3bf09fa0c141b7894a80b3024c26786610a061414283887d0fba0d9402c84eb09be14e42a085430c961a7433f82d504d60fa42b284c50d9e022c41e881281170bcc17282e10062044c04584570405016628385050ff2141c28184fb047e14643d983e90e36157c135826f04ca)) (q (ReplayFast.packedGroup 6 0x155413f84590d46191c1df853f0472095c0e586b5067618444898499046e0c1431b867b0b3a007c21c8079053a15722f6c5fb0bd21b24436862687ef0fdc17c88aa8bd3002c2f0c0f70cd9176e1bf84588ba70c144a9889910f50c46069804b0b3d016e02d83108b0f0dcc433407b8b5e161c03d438b839e14cc1c5890e853f0a7c18e451f89fe147a2aec5130ab90c361e3830c87ef002c46640fd840a03f219dc4fd067500d61b883f6800f00d400345d1801614722e2c4ff0ff116d600588f485ff143c17f45a38a1e1e1a228c20708a1167600585d28347002c2e8411d834604722c5c0ed0129138626a858a81ef03dc2708483126e0cac4a9859d0bf616d407b84e11102191a2cec2170e051386348832b0e2224dc07b859d0b4617141b989531132120427086448b8b191c2dac257112619ea2d1c93701ee13d42d189530f16120410b85f88b4724dc07b879109ea19e42f9848110b1167627a820d117614943c58679068e1d6a270c84300d20d0417c84e085531d6c33d42a186c61d6a07bc627126e03dc2aa831305520a842d1869885530c4c49e40f7926e0cac27a8555062603dc15085fb0e922472150c2a90db103de27a85fb0e92244c1fd86470d22095c0e58299086e1c8c26b8419082e210c38f8439027203dc31b82370c9e0884111818101a6012c2da859d0b0601ec1a582a081ef04e414c81b5094a1fc4143801901a203dc36e839f0635168e239801b0e9e0a140b3438b8442051608b81448553249415440598b8a0162195c56b0d450bfe17d834b065502e61c582ff0171162e40187268377065c0dd4007800e162a2c8c5a30b21170e0da8286816f0bf417f80b687630b6c1c383b08b67085c37d452b8032136a1fbc52b09fa212c36b86fb01be0fdc16783b9054f0a9c43a452b913214aa234c4690ef916a634385710cb90a86150831883bb07743624589856221aa2c0c2ff062d15fe09e890e8abb07a40f5807709b5145e12b82510c71141610580850dee0222268c20f0a490e5611c860886230e54188446d882a11b441744cf8a7e13f427944b78e16080222cc65d0d0e15c435243458b6606020b5c1b90032059a03ec3f7068900962308463084e2482011c53b10e1002e01180250a0601f43428747001617e428a868306ea141c322808502d501f6012851500461a0c28185070c8a002c2fc80850e8e1164135807c88b30094281860f0047009428380230c8d03e627e89608047008c22c80f902a2133c1f48607010a082c1ba85c283df07bc18740f981f2189a011c0250a0e008c32341718e6605560b885628047116407c8025001617ec01186c304d602141f986268047009407c85050bd202140aa820b02a2008a0aac6030c3503e622c80250a0a002c07c8155096e09ac2fd820709a219ea25bc4b701f211640aa827f004a141c00587c30bda192c1f48375021e1624000863d1076190a268c0850e360dd42ae4155804a141c25b81550c8215cc3254155804a141425b857f0016134428b80f908b209ac103808504020554459457f8cea15cc33f44d18bea15cc2ff44b7804a141c00585170bf61b0c323845901f214e4458826b040e00fc14881ad010a24d410040f98cba03e405d802481f312dc30384590a72133c1f480f90abd133e3618024899b19042bb864a896f197425b868682ab081c01f81550ddd12de2bc802488b3009428086a487e7082c0a8820083cf054445b41e58a82176a0b8c3f30061009601286a081fb054445b81768113017c002407d840e01ac0fe403f821603f40184025804a002c01f807d0c0e085404481710ce625ca0b8c21506fe149427b84e5021e23dc135859503f605c42434089804a022401f860706ee25e2044c607042a002c01f807d0a4a139426f895f04d6241c37981fb0ac6021404081a907ea0b4c263407d83ce01f4044858106ee133c292403f8c0e085401f83770a5212043bd84b70c09036e3bd866c807f116430380db007e258c1bf821504d6133427585430c9a07ec015845707ea159201fc0db0902181c22c877b096e079401f40db8c0e11644b182150a5209ac0518830807f1be432a80db007d13363798457014608020f2c2090a4a079429444b78016170410a85fa88b3002c25b845906ee17ea22cc4b70016079c292852909ca138c30384590c0112de3f086a488a3021438641e7842a08242684025804a1a8207cc4c1098a1b4433385a88143150c1f7855e804b009407c800b014211443fd8973099a085c1bb886712860acc25b81e6899b17b428885f888a30284012800b090211442f786e50cc21da2228c0a1090200942288607042e1982228c4810016114410b88570afe14a41bf8577129111462f685130be5028601280a112bd079e2bb81e68143197407c80250c4e181c4b1873b08a2244c34886870ede0fa414c866d060a1b1c050879a88a322f4303896306ee133427a85390e121cec23384510d221dbc14c866d086a0c144a683c90932017c00282d50f3e04842f044518e1214e41f7830b120a157c22888548cab1864289861e8bef14e42b0455d89d613a40fe855d067d132e0a8820b10dd05ae1f482b3068500963508025041a05ac2fb837709961a4a2fbc16b041a1764440800b0bde17dc2f8865908ce195232cc00b10ae14a42ff83730cb105ae45d8978804b) (ReplayFast.packedGroup 6 0x1c0439f871b07d209dc371848f061a0f1c38083e90dc6123c39f871b04ee2144263842100d60c3a036c61101e608e41ca864f06561cfc120827f000e0aa41b186470d0e18dc2ce807100da068c07a884d07360a1c462803b03621e344648409022e0b6c2d283d088771c5435042a9878e08e4380819504f71c6c1f482a901b21b8c0d5827a872b072c0e6863885531c6c1f4840f0d760a1617282f684af2144348416581b209ea079c0f30d45057e45e868a81e7248c12b80f3099e22ec1898627003624f423e84210db2249423081330e9e0a140af40f384ae133c15486270d320acc1d1867b0e9e03cc142816485530834440878b0a4a0d1c154869082cb0abc00d836307f603a4239816502760e521d1c78b06e60fa449d844a872b0b1c164829505e10e1608383c484af133c12b892304fe024c129c2530f160dcc4a8821884af248c1598093011a094e323800701f1066615782fb06c60bfc3d188c501361ba416d838500de005c15f841d07c2066437641fd8396026c0c7c0170022095a05cc5770ce9001e003805b86561a92003c28309de001a01ec3990f5d001e141850d00b6193c127824d01720784195824903fa1cfc2b183d709ea0c4c049839507f60d7c4268763007a0e641d383a30e0212643f782530c620e04003861f036a063a129c2490bee123c32784f507de214425a825311f500f62c08403007a167a129c24f049a09fc0c482430502094a1cac32b0e7e0e542578674879b0f0c2588700872b0cac39f82a78e361a1a129c0c305ae0f3400387070e01016e12481fd0a1a02e402d832b0e7e094c3b180690a561a7a02dc32b0a1a09240fe873f062602e434384f50bee1c6c02d85f70e36158c1f688c3012612dc16a8519072102e605c843b0c9d02e60fe832b04921cfc12980b90c8d094e07682a70e360e5205cc1fd06c60cac39f8249095e07f4195873f04a6095404d821f0492158c1eb82390d0e02e430842e785ce12b445240b9874e1d9c1c78403017200f42c8450d85061434277c34f00160cac0fe873f0492158c1eb84ee8a1b19ec28685790d411436124832b03fa1cfc38d87150d1107f60fe86a2870308341c08866896f22ec25b84c6897f0bf418b438f874e031a10ec5390a8a19420fec32b0d4a248c1c7824904fe024c005857505061434275852d0a8a193c25f82fb069e2094466884705b602541ce806900de07f4101821d0a570834293c74f0c4d087610e841d02a21a6a25fc50d0492133c33d84e909be12fa286c249095e158c1eb800b05060d3c277c2fb0136227443b44cf8aea1a8225fc3e91056112c2b284550565016e24a84910bae016c31644b7805a083446888d5096d0e3e1c7843b8496191a1c7c9230c9e15141c74419869e0fde03a80948723251430f438f8492191c38d89030cf60f5c25f408d86e602320c3c495030d074e38d867c82f7074c0bd8724865715bc07b425783d207ac0a181410f1904b601b80c881f3246c33d40f78d4200d6195852b0126155427a80f7025a03e41b88257006a08341a2c89b111d095e1b884f50f1608342e940f9926e04b407b80f9065614ac1bc8867041a065633d891b0c8d04b607b832b04ae161c28685e081ef03dc0ca832b0bd224dc1b884f512a60efc43a873111b503de0ca852b06560d141c7809306e6002c07b812d0c390d1649b8195065614ac0498373127a04b61828815077e0cec39080cd025a01920cac32b032a09fc2d4825709ea0de41df87310d6a12a4216880f060e0c8c21f8520854f08e4305425186ae220a0cac0f9065614ac128864f126e189c29984f50036244c12b8379077e19ec1ab8691039a0fdc20b84190442059c0ca8345050a01cc04c42578fc21782128c2370472189c308863701da170a07cc32b0a56092412882570c9e03e421d8647001603dc26784830a7e13d410681d50472149c0fe82a70c160d1c1c844cf910218f221dc52b0656094432780f90126155413f843b0bd20dc4267821911160acc44744cf860a0dc429f81d5099e108415985db077e15c221dc52b0656094432782570c8e03e400585e10a7e075411c82a70b66189c2e28610854f13d41bc86b50a4212b4254843b0daa0b5207cc53f04ae155415385570b0e0dc418280f9006a0834277458784fe002c2d480f70b0e083431e455784ae0a9c00580f70cda155c1bc8867041a191a2abc2570c8e19ec343820d03aa22ec2ee8698854f024c2c7855504fe155c14082a701ee19a430e845388f21fb2153c53f06e20c1407c84f50bb2148410c81d5054e133c22982b28b1f0a0414186270036221400d87f10ced129e253849f0b910bc62c785cb05e1177615783db06d209240fe80690661176e18281d509ee0acc36b87e3009e151c27984250009171600d8882848f09fc1234571860a1cbc2ee85c4871f15c431042a789f20dc4182884b0fc60b3c1c782a68b670da41ab86748ad704cc2d1434b85f60d2c18b452b8d42007e2aa827f0bf6176c00f85b3003e17ec2f6827f0aaa176c28bc6d90d31012e0da8160803f1a442fd855504fe176c00f821710ce0caa00fc5fb0bd215ac364862704fe15542ed855504fe116400f864f0a2e14cc0e682210446002c27c86a30c8e0efc0d1859d0e7a04d402580d312260fdc20b801302ce0d160da81b90689004e009852a803f)))) (q (q (q (ReplayFast.packedGroup 6 0x1a621e8c4430d590f3621386988777108434c43b188861212159c44305650e8e2218488873b170434c439b89f2084c292439388e222821c7c39d097d0e1e2fd86270cf623cc323438586561cfa1c0c21710fd029601f80a50de105563898154844b073411241d1816207421b9c07101ce0252015c02b008223c21a7c0af04450d1622b848686170c2c19e872f07de116219ac00b039a14cc26e431b8a66088c39280af01621f22188c541119e1582187c54110690c3608c808a858706d422942bd85260b0a155c2f906810aa619a82b085430f74198428389ae152c18d427b88f210543eb8735056e10da032c00300c908a61ed8330834b13ec1a383610e6217c20c2c229034a0612129c3210aa5080e1be886683fb0db43e341d986e20ac20e9c2cf05a612d20ddc37110e906c61aa851c82bf0db42e840f9849616ea06ac1b50c4d02e618383bb0a860e5a00bc6270172035435081d30482062407c820d110222ec3c185d90d2219ec34c860b0b6606c404d88eb0492005c03985a303760a1a07cc1d30482024c0fe864703b2184205cc6270d42074c05c80f9041a1e0c0af41b191d601a42b5820081f31a841068783124502e605c864f0362191c2da80750cf502e607c81d30d42080c1bc83470362133430583f7017219fa101c0f90362094c45e860b04061902129c1d30d4213e429081730f0506c635081d3012606c2123c5310c9d06c61b884f90689067e05f85d681f308d406a4011853a004416340d58c4e091c35081d301f2035427c820d0a46119c3c185b30c16220445d8007036219ec34c89790c6e1a4420a82af0136005c18085a308920254235819f00e6127425286dc848f1a8407c81d30bb2083431340f98c4e03e435080d50c22191c12381d983b2214c33d41d983a603b400381d9032b065434342478126074c0fec3710e12226444741f580d216720ecc64701262264336888f03fa19ea07cc24701ab035435080f90c4e083444084f510d214e4003866d0796154c24c869108d61a6207cc627117a0354350820d000e06c206ac64701aa1a840e982390c9e07641258539079603e41b8830506750766313824b09061c241b880f88373092c48d41998d760bda06ac8bd000e09fc04981b901aa066432380e50d0e002c0e983c106f2065441384670906076206ac1b90d120a0c003864901aa16720dcc1b9000e09fc04981990c8e07d434342038cea07f603a88ea83eb024c0e984f907820de40ca895108ce120c44c884112e6076627c89510d321a4433d8357055e105403a88ab05f20cba0e9c0070cd906e600386490d1203540dc85b50c9d06e632480070d1203542ce8545000e1a2406a824911d6074a0d8c58d0cd9066630e862104321e0a0cac4f910c10356337806900ea19f4473836f0dcd016e13b8202800f001c02d403d87260fe2003c0d5000e00f435084f50d45001e2678195000e0a8433d4195807a13dc34840f38ec21862003c00701ab00f405d84fb00df002c1b2806d863e1472003c06d007a001c0ca815e800f01b401e80d5085a001c189806f01e6065435388bb120103ce27180f3032b13d435040f38b361a9a06ac0d509ea1f5206ac6a709ee1a52037c3e909c601bc2ce80690f361a82037c64909ea192a036c923007a138c26f800707d2133c38d844b06e61e6c2af80690566115429481f50b3a191a01ec06d00de00f4343808d869219ea01ec08d03c200f403680f3032a0c941af80ed000e0a1c31381b9036603542c54195841a21fc0c9c75f0d2103ce037868681ab0c441c7408d800e0654037806d064a0d8c34383a701da001c19586470b3a026c18b8071002e0bf414381a3063a065c15e859907c6100a037c363007a01b4037808d11760352046c08d00da03564148626811b0234037803d07f601b444080ed000e0cac00582a10d1e0bfc14380d503310236037803d05660e8c33d406f807a09fc0498253012600f403680ed000e0acc046806f0c8e001c48d406f92e618fc0fe8678807b10ec07986a106ca01bc0d8867b007a03cc350806f03b209ec1548701032601b406186bc8553230c0f282d484f703cc350806f036219ec28c82a10d2107660d8867b0f521a620d8c32b0e7e01b406183e90e36157c13c82710362130413d82d5076a0c2c1cb80bd03b2236422d830e84f70cac39f871b079a1af2113c0c905be1532079c007032a1a841b2832b04fe0fa4037873f0dc603cc0d884c10cce09ec38041b18e861a62079c71b07d21b8c0d880f305aa14640f8c31f0ba106c624784910aa6089c1cc84f305f20c5a079c3b5061608ac1cb406f899e1a8a036c61101e601b411c82a90a920c4c049834f0c9e07c41c082411196073400382ab01ea1d8c426839b050e00ec18682fb00de01cc16d88c9036206cc30b430d8c62170c30f42ab800e18cc31088050b8603a418641f186c608e4120864f039a0c940f080070c6e1a1c07a87630736170c15586270446220426a81f0869f10ec154c2a90c210c360e6830d0442088c0bc84090b4a173405b83b1062d0aa6079832b04720fec036800b0e7e152400382a90c9e07341c2867b05f60d3c1c38824870b0f1c38d8385104d0aa611c83fb00161524154864f0d4219ec0e68365076e0bec1c3c2db061a13741108223091a0e1c3ff430d8a6a14dc27042a9878e) (ReplayFast.packedGroup 6 0xc7a0dcc637048213f41df82370aa6193c47d81b907ce16fc2fd837b00be103407f80bc86e70c0c03b832c84c3116431341e3821e0a42024c0950092025a0cec20502a2238201cc1e3033a0dcc04b809500720982242c3bb0805120e00587948833099c3db88de880f13f41df8552867b0fa413e833c87fb121403f88b8872b19941aa85d08717041c0184389876a0f0c16a43198786154a17ec1cf0a660e2c11185af0712171c1ef42d7816202d435b427984f20fb42b1421787d20cf2106c10907d2103a0ebc4cb067d056610081d702b1057e1ac8664816f018c12240718016073440883fd0f12106444a8259009300e43fe403589f61524273852d0a7e14ec29e873f006a153c024851501ee193c0af8129125a120c16a86530c5e228c42b81cd05ae0a4c10682170a4218ec2f78347048609742ce80c300e208841118319063a05f417e80b70ffe169c3ec415f82be00d4336415f8092145439f80f70cba08f40af42eb86fe14920afc0a3000a057c31341738a2e09f4257415f8146057c024873f047e046429f864f09d613ec0b9858f0a2e085410484af04fa16ac0d2c7810bf505ce2bf81730c22191c2fd878104121b6c13e884482e7145407b875502e60dfc046c08d0c21057e02485150e7e04ae07b865c80930e1432e86a1009200d439f850107aa19b2024c0490c4d028e001812a80931c5c350823d047e0b5c01a873f0a7e14b40248395014611bc336864f0c6e191c308836104ba0e344878221033605f41e9838a814719b4203864680931cfc09280050a9e13ac273820507f611bc0af856d034a17ec08788a30146007417582e1038e01221fdc4bf02a21db415841a582de07fc03f85fa831f0a3c209417389a2149410a863a814713ac2ab404f805e1ed201ac0350e7e028c0c780350146013c39f823f0ada0692051c04f0e7e03dc051865e806b013c39f8515006a028c32e404f8a7614f415184e7009e153c451404f88b2120c092816f02e6022429d86c10a720fec27d8731068e0194027418f8ade1972032c4670a39013e27d8731068e1cfc29f84eb01ee193c32f85fd000a0734032804f03fe192412e891b031e19f4494836e8147019429d853d0546142c051855080cb019409280610c2101962ca8093047e01922cac6230bf5154639f80c3034a15b435041a589f60efc032837b0e61019611e80650255028e241845b0146189c0d287810b55069627d83bf06f21cc2051c0a301531dec2fd40a3834a14ec29e82a30a16119c39f853f09d613ec11e85510e6202a41a380a3025604640ff85d10c92193c2bf8628834b14ec29e82a30a16119c2fe86c1034a1742285c53d0a76139c40488a28a1304040184045881a011420544e187d2157a0c7c511031d0e2e12e838a89af143c26b42298a1608a2248c2090b29042e08584e087f7142424843cf87f60f3a17ac3fb05e90fd61fd83f488231044343440f881e1a1a206c40d0d0d102e20586868827104c343410d821a1a1a088c1110d0d03ee07d868681ff03fc343410182021a1a1f2c3e50d0d0ed61da868687670ecc343410f821e1a1a1b7c36f0d0d0dd61ba868685e70bcc34343eb87d61a1a1f6c3ed0d0d0f9e1f3868687d30fa434343bd877a1a1a1e1c3c30d0d0f061e08686820b04143434107820e1a1a1e3c3c70d0d0dee1bd8686877f0efc343437f86fe1a1a1bcc3790d0d042608486868b23002c497458f88b6148a2c5c37f124516261b6874083b313e40ec85208b0f10543a2458189d6241a2b8c4f70cc515ae1dd84f2818f02d4063431b82b6005a0bdc17b0635155e13387928a6f10a40eb84f2875713f429e8848853f0eac14f452b8422002c124859d03d201a4099826d0e2600fc00e80ab02ee0d1c23385d08a3f081c2ca450d84161302224c3bb0a2e0e7422d8911041e085c25b43db842611e21cdc5d9052f056c28a8213042e19742fd80f7002e1a9212fc23b0c6d01ce109831300d20e6c286834706fa0de433d85fb05621a1c03980750a3e191c233848308961bc43488977055e14ac351825f0d4a09ac3d385f707ae12e4439425f882a1c3432782af07b6097c180844d089204cc25d820104ce00cc36e8297086d097e299825f097a1562295c91504261bdc13586aa8a3f084c034850d0cf601d4323851989f21fca1cdc39b0cd914361b8889f11321b5a277c0630bf50f6e1eb83db109619ea13dc27b0c4d13860e387ac8967062425944dd860a13ca1dbc3ad076d135e1aa8740899b11ec0af407d8eca02141ba807c89970f5c2ac44c7875a1c9c2a6444388861f6a186c30d0d31131622187e685cf0b9c34c44c18eea1a6225fc8e30d3100960128698896f1f7c34c44af8b121a62252c86b0d31008e011869883cf079c34c449d88861a0a248c4430cad0fce1f9869883cb079434c4489888618d2089c1130d31062e0c58698890f147c34c40fd81fa1a62242c4cb0d31022e04586988903110c48b447f91621a6223ec8bb0d3111e6434869888cb20b434c446390721a620a7c14f0d3111863cf86988297052c34c415382a61a6222bc4570d31117e262869888bb130434c442988521a620a8c1510d31115622a869888b711f434c445988fe1a62225c4810d31056622181588877110c263442788ca1a62210c4630d31100e22f869887f3118434c43e388ba)) (q (ReplayFast.packedGroup 6 0x8404d81af036e039c06286dd02fa063217bc845034e145c32388650c4d087636580f90492087415342dd827a11c42838393089e0ae40b142d185660d02167c36d0a390a161de86b284eb0ef416a42698a72158c2b0843b098a0b4416983110aa60f3c18283f484c72344109426185e6104a12ac4fd013d04fe12c813f0345094e281846880db0fa403641198a720462095c12b0d4906463b581910b0a107c2ac85cf066a0ca41ef4127824e18da121c54504ca158a11ac2350c6d08de1fc83bb0d2107c60f8863683c708440f14213810a085c2b141f3839e097439241a784261bea0acc511089e113425c880709b1054628782af10660bfa06fc3ed02a1015e104826b01ae156c01783f505a610ec0d386ef03f6015c047402f84d600bc06f8159103501161f383b3008a0f142b141e583ca07cc0c5422f86ae1e8210bc3ed0b41082e117863684030a1420941ff846e18da0fcc27d10cd07de11e863683e308bc11e865083df0dbc36941eb8d46189c27a82970a45079e07d838a83b7002c1ea41c18abe158413783f483730f04209417784aa07aa0b7c42503b613ca0b6c3a905b9059601a811882a31684042414d80161b3419141498792154a097c1330b620542092c36f10e9046627d856a821b116c08941078bb20dc4182820910f503f627c80d986f2211206bc26b0ac615942758541087606a40fd40b78a262074180844d00ee1072052c2fb0629027e1dc872a813b09ac37985650a860fd2042c0850a120a42042c111052101f614881090489019e40d80df0e390166214800480ab0fec45c401d803a0434055403f86fe1342011c023013e035a011c03f04160364092803f041602142d0817700b2008c28a83b0807f00fc0fb826304d6082c0b4816f029201f4189809d025e110402c851500ce0154122803509f613cc067843d08460e242a9409d80b208f4046c7b10d4500fe0a6803f013901f603e808d0cd902760b4820b05210236044820b02320704387408584d222d203ec66d00be001402c851501fa008a02cc02304160acc0468505010a114437880d70dee193c01f80ab068e0ddc1ba866f088201ac00280590c26206c20c805511b20924134800b039a0e9c354803300fa0f5c29983830446156418e80af097612f414a86dc811b008c04680690102168404e8347014a02dc33e849d055e2234337837b0a3e08a435440b7811a01fc45c8106813b02340b2809d016d059604f808c820f041c0318122820f023403f86c900cd02de105808d0102168405b81f902ee023403f80230416041c3bc86fb02471a4433d87910cd9041e00280fd824a0ec2046c20b0de200fc06b80ab0d420df4046837e81af082c0b6801d04ce0802046c66d04161bdc220808c816f082c14888af0b41008e011801d00d6118a011c0d7005a03f422583fd02a2082c035850d0e7209ac083812308520c34264848f09260594011819d016d008e27e82530045059634886a10cf6229c336410782a2082c06cc06b03fe01fc00240d784ce0fcc0f3820b013a0a42067c6a10ada1a92066c36f060a085a05dc2af0cf502e608680ff0061028634882570dfd01b61ba82a70abe011405d840c80cb019400580b9014201b205dc3c504ea06ac0b240a18af202ec1c4856f0d4a1cfc1a381070372103420580d905aa028433688fd0b7e12d402880cd01ae08dc05e40a18ade1a9405d873f0af2001c1a685fb0cf603fc15380cf0141036617280d883730fa40d8c3550cf5041e1a3804507d20f9c33d82d506b20bcc2fd810d082502e6032856f01761cfc2bc800b05a602e4405831f0a3a036620383610cd902e603286910ade1a9405d873f0af2002c05c80d904921af432381cb0b3a07a40838069026606c42e8846707a20f3422e84028363002c28d83550cf60fa42af834309721174156877c81b31a4400582a703ca19ec1e886b90a3a12641a684070cd902e6032856f0d4a02ec39f85790016041c06c82a703ca19ec1e880b90a39041e032834703e103662bc80bb078e01942b786a50e7e002c06c867b063e06c206cc3e9081a01142af80d9098600c205cc34d06b213bc33640658ade02ec39f857909f602e4428855307860efc16a84230cda002c152836100c902e605d84fb0ade1a9439f85750af209fc1f383b50dfa1c040dc8243017200b4022810709960d1c20786bb0abe13141dd822b0c4e098425f8151056207bc4aa422b88f6174205cc3b507ce0b3c05c866d000e17ec08282f7081d02e61f380cb017106e605d856f0e7e15e435283e7037219b42df822b0ac506e605d856f0af21a941f381b904ea12ba0dcc0070bf602ec2b7873f0af20ed435283e7001601141ba82b109960924138822b0c8e0e5c0e581b909da119c23785bd07f1132e2b786a50af20f9c25780ba837302ec2b7873f0af20ed435283e7000e17ec28381b90c9e14741a3834d008a19ec13a82a6837302ec2b78579076a1a941f381b9031209fc283821f04860414366840c895f15bc39f84858ac61a92223c1270111090609984670972111c24241b9837219ec31b85070ade15e42ba80bb0e7e1a941f482a70abe06ac12083bf07860ed433682d50e861172120c6a507d21bf418f851d068e011420680d9006106e631b85070af215bc2ba80bb0e7e1a940dc866d069a0bec28e883d0dfa) (ReplayFast.packedGroup 6 0x20441c6807b015e0374299825d121e246c17e831f0482156206ec6a304fe1a9439f857b08fe1f2c2f3867b081200cc0aa40af839e09640f4819b03e608842bd84d50a6a179c16d858480f716441ae80ef057e1e5a038c0010d460084350866d0c9e003c0e780490c2201bc06585fb00f615b41a486a50e7e19ec23f807102e101ee06585fb0422000435180210d4219b4327800f039e0124308806f0a0e01ec33d834d05f61bac1c6851d05b602bc352873f08fe01c410940af8a66097448786e103e60cd40cd811700f210bc246819080f717ec00086a300421a84327800f039e0124308806f0196056c19280dd0d4a14cc12e890f0dc207cc111819b028a02bc058807a81bb14e41538071851614aa000c0210d420124308866d019609fc2a483b70ae6000433d808d07d201c42fd810f00fb0dd4206407180421a84336864f001e01243088531075a153424c8549011a0edc33d850700de032c1b2859103a220441c6831d02da119c14984310d220eec0898129029e137c31b81550f76127c25380330d6e04fc2cc406f8cda00843a186a0801f0084350866d0196191c01185fb00de191c035866d0c8e01c402486110196008c2fd80210d420d94102800f074e01f4351856d062e1a9417c826b11a2019c134811880fb191c00780210ae61a82007c64f0196012430880230bf60084350836500e61a940468533047a18dc0e6838d001e09241338221044600cc0be8179015e05ec14f86dc801f032c01185fb00421a8403986a50a0224bc233820500fa021414886df01ca003c3bb407d8196081426080230bf60084350864f0a0224bc1b285a105c619ec17d8335088a0cbc0b4840480e7081413588d101be1e9a038c0210d42032c03884fb0d4615cc03987b080e3032c01086a1004617ec18f807100e61a94280892e80e7137c272820504d6098a038c0210d42032c272831f0d22081426f80cf0de609ac25c84c103f6140c097405986de0cfa024c0210d4201743c780210d421ec402480590bf6030c01086a100e619b400383650cba002c118825f0c9e062411f81cd0d4615cc00080e70a3a191c23380710cf6083418f87430776053c03e82490e2607a4099895480fb01f410981c709be1acc474817e80e70084350805d0f56012411f821f0d46097c0c480210d4201642fd857301ce191c1e080dd01b619ec1ac82b100e5039e13587cf042e01f206ec0210d42037435180650cba15cc08440dd80421a84032823f0cb9012606580490f1d02b635280cf0a66097437083eb044601a4056404981ba193c06580590bf6012433680210d420814323800b04fe030c000857300e21ec433d820d125e119c18f858905120a9c26f86b305ca0b8408940dd8462032a024c0cb0462032c11f864f0196081432381cb00421a84005827f00b217ec06186a3102215cc3d883c10212036c33d807506b21e2412c804881b70dbc1f4840c81971974041c02100c70194350405d80ca197202cc0210d42019432e80590ae61e3a02cc0db00421a84032865d0206018c336805d047e032c35180210d42019432e800b000a0d843a1851d00b2052c3d88467029e1ccc1fc80310562020c1f680e281b7008435080650cba008c32381cb047e0a2c351852b0f6101ce0e585070ba2119c18f846f07760fe4099816903d2092403e40218022197428a812b063617ec03984f709f219b4010869109c60a5c2bb837f0a5222643c8833d0cf501ce01080110cba1454095831b0bf60a5c2c585248043004432e851502560c6c2fd829702b61a8c0f584f50a72080c23c87530702119c336867b0d2210540a840118a2a09fc00880210bf6036c0628610804301cc010869080e7145400880a100e50086010864f002201cc1b18299046603743514021802201cc1b180210c6e04a4348829901ba08f435140dd875a0c72010c0730022145401086a3075a242c0c640218a2a004403984f5004203741ed4073802209fc30880730462193c073864700e219ec13e81a681cf0044440847d01bb1c4434840738f1e08c43278011074a2424496872904bd004633680110c8e0e6c33d829708fa0abc4bb80230bf60d5c039858d066208a41eb80e6802319b41cd867b00e613e414b81e112c624b42c685230a4a1de41ed869108ce0d1c2fd82af01ba1f4c0a18141002206bc2c183030d5d06be150859281b717ec06d82310c9e08fc3518531047618dc2fd81a706fe0e9449687290a99069e14b81a70a521a4423385870895064e0508192818b03140c6c0a10d21039e06b86a4818b19743af86a1042a0dfc06288890d21031610a837f0a52119c43386a305320eb442e40a181421974350892d018a0286350827f025602841d680070bf611241c08627069619ec2b8864701f21f1432782490a8a15dc15340a1800e17ec13f84f7085a1a8c1c284490702189c15980e70cf60ddc18585710142191c1cc81cb027a0874241835b00d20aac18b40e788e60d24157803f0c8e04f40ac40c58c4e1a8427b865d018a1a8c01085fb042a1d5433d834905d503161d680c50bf6230433d836300360c5c17c875d012e09f403482d10a2d031632e84f7075a0d2c3aa867a80431a8401080ef125a149a010c6a1047a18dc01a84f505ee09f433d86e9104a0a541cc8553093224ac010892d0c4d00861cf83630036))) (q (q (ReplayFast.packedGroup 6 0x1ac03080df0816000c0a981e701f60fa4047805a815b0f041bc84f90a42119c2c682930d4a04240f3841301b60bb433d82b106ae079415782c0813709fc04980070cda019407b86a5002e056c022837909f2148423380ad018e026c32740458a86011204dc0630526019407b86a5002e001c33682a30d2210dc0b584170135031e13f809300ca03dc352801702b6001c336858d0432151413882a70cf6006c12840ad818609fc049806501ee1a9400b815b000e19b42c6821909f20b4c2458541021209e401880330136193c13881d511ae0c4424a8309033d026e076806501ee1a9400b81cd0a62026c056810d0dba0e84063410d875e089a056c24f069d026e0d9824d050d018e2bb806304fe024c03280f70d4a005c0ad80070cda163410c81e109f20de42908467003602b428b869108a605ac0b181b30266043404d83570cf606ec074c3b304e9026e003866d0136220c07486111152045403040ad8036001c33682b3015a033433d8357055e026c40282c7059203a416c82f081e30f9c3524099800e19b40498539004b01942fd80f70d4a005c012827f12de18443c0815b0d4201161bc858d008a0862012c4fd01320b540128148813325bc3088055026203dc352840701e202642fd413180aa15e4203410d83160434158401d81860072052c0a5049604c2052c66d000e02542fd81b50f8a0a1c22483ff014904c62bc864f117a08e4097c66d03261842095c24b03d104a61f486a4824b0d9c1154121847e02860508610823b047424b41198ace19c2089c851080d04362a0845d09c1042613b830e81bf0de40dc40b58442088c0c080b501bd01f61f2807c820b0d940af41038c7a076c30c40ef8c7a1dcc31f40e786b21742072c4670f7a191a070c15b004100ae47c802a81bf0b342db40dd820a1842017c02f0d45027e290843f013d035e12f861081a308c430840cf89ea00fa065c2390c2102e61e08610816f0dfc43340af82121842039c12100e502b60d98926814f00bc17540a3835602e204bc09b012e0e3c0b1800f01a204ec2cc87fd094e131a03cc07902ed0276157815881331dfc00b4057814e104a017c5690aee15cc32e80010d4a026433680a30c8e082405684f7073a149406b802f00ae0ce424484eb103500be32e8209073a000401780c50ae2184404e83f502060b4c2218490815b19b404a80af0d2219741d280c50c22097c11882471219028e04c866d014602b2057c93d0bf502b61d280a58eb21a42051c5770cba026433683a5012a13dc05185fb0eaa085422483510cf6148c09e8467055e029414a829b016d028e04a801b0e6a02542b486a5013215dc32e866d0f3219ec00d835f09ee07841d280010a2e129415683370486193c48487970932100415e810c813315a435285770cba13e43bd85fb0132015c0518647012a19ec03a801b06a6025a051c26b04121fcc04e84570c29027613587050139015e00083870412035c02b802f013902662bb865d0ef617ec27c809506e22114290864708ce041c1b4801b055a0acc22d869105de0b24163816308020a743e08098812b000431340598856016424b408d8312074a041c4470c6d013e0c4804e80f70624051407383120612038c189030d01be3c2863680cf06fc31b40278312009a02cc1830c6d0156255863680a7062425a404983120722012c4b10c6d00860c48130803b06241224015838a18da007c0151019000601086a100ca000400e800f0d45007600e85fb0092000401086a10aea15cc3d885670cba1514132819d054e009433d401d8092000401086a100ca1974108801d0d46014c2a282650ae611fc109405380421ec4350404980421a84032865d00921a8c119800080930084350846f0002008435080650cba012435282650a8a140c2b982a703621472024c0210073159c350402580421a841ac80490c22000410f8647123601d401c8482803b0004041800f84661972000c04900421a840658001001e00740128647040a15cc2b686a30d4a13f413588d100ce09a4260403d8ae61a8a012c02500a6008423786a0804b0084350800f0ae6033c35180250bf600f4029c0210d421cdc007403d819614e4000800f00421a8401e8305060e070422e82d50e320c7a01ec00109fa14e400e84610111009601086a1001600740078001009218441b580ef07ee19ec28e830502320c7a00ec11b00a60012007c0cb001e191c00e807300421a8435285010196081401185fb03fa162402a8690803b032c01185fb00421a8400084eb09e2002c0fe8589090e1a42007c0210d42193c02481cf0002032c00785fb06f6084408780590d4a1b84034801d0156023427e83bf081a104c4748323004a0384092803c804b0084350864f0d4a243c09981cf01960a442d08175015a19ec15884d70049016602c852b03c50166087837b0386168412283ed077e1032007c0210d42193c0e785070002003c352806f00b219ec03a81ed02660084350851d08ce008435082b108de11d411b4059860a0fa402c80690b3a025412480e5054e0a1406d406f8126000402480210d420d6433d830507d21a3402c400f80421a843278507000214cc12e890f0dc2246c034867b06da0c141b7851d063e09040eb4001819609fc32780490c220084350815b0cda003c28381cf00de000403883650b22) (ReplayFast.packedGroup 6 0x1a019c289000d004e04d83b3060e014405e8396801f0f5c006c51300ea0d5c117832d06620aec15b885a8013000404a8691001e00240058477059d0026348812f0012001c00686190bd6027c103810f0095003600485fb001e001c348800d021e11dc00980db0c8e081c08f813109d6026400a80670876118a009c10f01aa04a40378291040e17441aa863e801b027c32340098042003c0038691001218ac2fd810f00261dc4338837b08ee141c13f81f10f7e1cf40068029027a00ea006c00d01d21032006c129001900a604c80cd01bd004e12487bf0b3a01a40ed867102120032004c0950026003c02680070d2200243df8347005201bc08080d5006500a6348804d000e003c0098029021e17ea014c1e1001214541488029043500ee0d1816102c6096c01d402986f600a4019c0db081a12e41de83b305ba033416a40298f7e04a40d8400988ee141c13f8249014202dc01981cb0c9e14c411182210346167439e80b101a6045c01484db037a16dc0b38181001200fa009c00f0d2201c4009861c80e30394007404f821e081c04f8291003a013c04781d50e1a01c40a0807f017d012605b8048813b0354071404b826201bc06a80810b02047a007c00f0d4100ee01d81bc801f1a8c025800f012a001c348819508ce09fc04e84a30151027600380fd0c8e1a44003827f032a119c04e80a90942126c0e5883f02ae006c105867b02c6193c0948121026a04e42988455019e02d2054c4d3086a15f41d083af082e165c2f1409d8152001a025c04b001d01de06285fa8097012c003827f0bf60106062866c801f0104026800704fe1a4403b86290d4e128c00786230bfa244c00d857d0bca16b40b187f108da20640cb8146801f18a4005800704fe0274068864f0e7a20442be85e71226003c204409d8c4617f203bc0070082013425986910c4e1a8c05780b906f21034078812901aa0654233841309f203f425184390fd60a4c19182b109da13a408e82d505e602dc018806d814a037a020c04d0d461a440a4866d09460a6421c402b808200aa026c0d7000f0004003403f893610ca00bc6910027002c23a87a4800f025432e801700ba001a006c3550cfd001e003865d01961a441bd86a109f21b24290864708ce003433d81290242042415680690fae167422a80ce801b072c036816b002606cc14081a30b3a15740ae829d001a10e416f82f105960c9c16240138396002c0b381610272004c2cc830300ee175402680b307c200fc15c8332800f19743368007013a17ea067c24901b5027633680cb0246027406740e583b619b2067c69106ea1a8c39f80a30e2203940668388813b19b41d686911226217a038c08f01f60274038822c81471cfc09480e5081a028c24240cb8196005c32e40cb80ba051406e814b01ee18ac314873f01ea13d41bf80cf0826154c06582e500a6123c0cc80de81ef051448980f70d22053c35186a10e7e13d414c8553093210e20a7c0f50d45052e0a289710d4503ee04780fa8293244c04a41458c4619b4348809512260a6421c8283086d015e172805682870ed4087807c828303c408f407180e207ea095c375025504fe04f80de827704a4242411d819a026408e84268093037c14880a5009104c604f8290825f10b4010412b82521042090c12903dd039609480e4816f02ec05b8030823f027c24241158ec217ea089c429023d0426182836f02520cfa07dc09d01bd03de311866c8187083c10140278186009a05fc0c3017d02f606180bc8183030c06040f5878e1842076c555099103962af86a481bf158435240db8aca1a9206ac3ed0d49033622e86a4818f0fc435240bb84de1a9205bc26d0d4902b61f786a4814b117c35240a184ca1a9204fc26b0d49027613886a48137150c35240998a821a92047c5450d49023628a81208107073c0954079806a044a036c51300f1018e000827a80c313ec173405b80020e1a025c93d012901162a381dc807f144c1b9401f842a02da00cc58d06f2063a001c019117a005c27b837f007e148428b8467008a0254323813d0006184402582348007000c00f86a5008a151400b837f0a2e0acc00c827f0186016c33d80cd054e138403682730b7210ea02dc0950006007c352801706fe145c27b803f0c8e04f402285450a42119c04e404589ee005c1bf803f0a2e025432780f90c8d006600185fb012a000c00f8019019e1a9422484730a72152432381cb027a056410e80ba80331454022866d0142000c00f86a5008a112427b805b0cc60d4423983810cda14e44b780d502ce058409d84730cf6006417f82fb02a20f741ec841b05b61b7202dc04500b625bc052864680b7145409740458006007c3528539008a020c0124045812a06d400b837d0d921c240728516802f17ec001c27f0126001c336806501ee1a9400b815b000614e402d840700c21c6425482d5008a1a82030c00300ca03dc352809901c2005a02dc0070cda000c02d83cb01ea019407b86a5002e13f4380806110a21a8404f83470e990186032805b000e19b400183cb01ee1a9427e870100ca03dc35280030132023403280f70d4a005c00180990586095a02dc06501ee1a94312801680071a8c2bb86a3099e018c03280f70d4a005c0ad80070cda024c13f84f906f216342908219008a026c30883c1015a0a8c16a883f05c2)) (q (ReplayFast.packedGroup 6 0x7e00680010c8e001400f82490f8a025200fc0950c8e001416e84b901b604a433d84d700090056002800d000200542818740802b001415985df02420052000c00d012a018c2b386a304560d541b0867b0cda050c000401586da0d842f8400d801a1a82008c10f0046081c04f804f002e04c41058067002a01bc043801e801f00cc16a4005801e000c0078029008e00840088053041214840fb80510552015403d811b000900a6014800f008e00843f980028057123c0214029801e0084001802907b60162014c02f001d007e06080810139003e00786a0803b00d401280370631003e00780138cda076c04a400f80ea003c3bd8002801f1a84007806b003a004c1908054802700740078013003e00d401f8552802700d400f83070a6e20dc02a400f803a01d40258029001e0dec000807901e2011407f801301b9003e007860c805300ac007c01d00ea00b4007837b021e009e03c8000801f0074016800f004e00d400f804b00e20ac4014803700760b5418383b9029a0ba41fc811300ed00a600e8035003e012c2a988fd023a1afa013c01d008200d403a804b009a16ac158804907f2009c1f182f50352042c06680b700620b540638484801f0074016803500ea007c02584dd007200a401b803b05aa02b4007805f0c4616fc05d80bc8053010400e8035003e012c2a988fd07920b54066802900e6125a016c01d006a01d401c856d077e0dec203810f0002104c03e803b04aa23a415882e9005a03b421081330c8e243c32740398466007601c804100ea00743114039807a00e4350805d009601d41bd8045011e043c0508029090a01b406a82d500620ef4130403d807a1a82022c01f060e011402b800480f303c41d9840c80ef012c2324041808201d603a800300ee011c28c407780ea000c023801f009607641ed84b6800f001c2d5407580c61a82001c0030cb90106020808880e311ec04a403980721a8a02bc54700ad018e04a84cd0bf5000603c80008007000c0004061811a000202cc1730001015e0b7800080ab05940004035806a0002029c58f000101462528000809b1164000404b87760002024c0610001011e22d800080870a940004041824e000201fc851000100ee2548000806f12b4000403388460002012c4fb0001008627b8000803f13fc000401781360502000c001004a19b2000c017003e0004195865d0042024c03b80d680431a4408a8094802f000400b8025023200840194025806600943bd86a10002159c01d4025803e035c34880951226000401d852f04fe007c2fd801b02ce058c0cb802503c2082c3278037075e0e8401f841508d604dc476849b05ae0b343e88224807f0e841d786910a9610d440c841707a6051a01bc823037a03ac0964025812a1a44489803b0bf6006c0b38163032e002c000852f04fe007c32381cb026a0094327825d102206f40758037021a032405a854b0fed00ee00f81f70d4500ce000802b86561972012c01f041500860fb801f81c20252004c0090cb900662d586a2801f026c0568484800f1e0404a40018002001c006c125012900263bd8040800300040048095034a001a000c6a10002002400386910ef61d7c3364009800e002401786a0801316ac000c001012a0084004800f0cda197439f8007004a15e4004866d09fa1cfc00c855307920eac0ff864f00161a8416a80c30c8e03e404183cd019a04cc00684f300b2077a00cc05511f61a84360830706fa0cea007c0070d221d7c4b88008801b13b4182808a8013001c45e865c800f0004007831f0016001c16785fa800f001c08786910012001c00c800d02621cfc08f80d5027e06840188047001e0c7c25c801f0ba20d1c20983890052094c15a86f4801f001c004873f001a047c06a813f003e04ec00c803f0fca04cc0d48085035a003c314891302c1003e1a28856801b002400f800d063e003c39f813b01ce19ea007c00700121cfc00f813b003217ec0878291001e0dec20383bf00560802007c0070032007c00485fb021e0a44006831f0d221cfc09d81f7006603bc0318048801b007c348800900321cfc02585fb001a00ec433800e80770de4350400d8012012c2fd86910e7e007c3508485001a00ea00fc009000e0064124809f017602dc146801f063e002c16785fb009a04a41ba84110146010c1df80ab03ea040a026c5fb009a0dec1df805f0826024402180aa809b02540ed8394803f1a84003809f0492006400486910b1a07e400f85fb0722246c01dc0f30c7900ce0238007022217ec09585fb063e001c088801901de00ac1a388a08033000400c400f827619f4324800f09090066004873f000e006404f8209040e04fc09d85fb00760a3c019804d080e123c02982e508260d1c0a485d10d410136350831f0016041428e4033800e002404f803300520e22019c00700121cfc04f813b0902127416786a08033002439f8033090a002439f8033027601342fd821b0c8e003600380090d221cfc06f80f101aa0f5c09d80510052029416a803107860bcc00c800d072101464328094809b0024019873f090a00cc0258009063e00ec39f80df00a20134077405186f6101c1df8057091e014a026c6910012001c019873f01be03c406a804b00160c7c0878063005202941c4803105aa0bcc36684128097001c004803f803e1a8201dc00903ee) (ReplayFast.packedGroup 3 0x50d420004001400580ca1974000c001000a145413f8009003200040108005042a029a002c005000e000413f80950bf611cc00d800b001a19b41b18061012e1a8a006c005001a0002005c0010bf6001c01081f70d46003c33683630016035c42283ad04fa1ebc33d400b800a00042fd866d06c607dc351809500160acc02d864704fa072c09e81ed00d20d0417c87b901ad003e0028001000e003601082b301b2041c02d40078bf6001c01780018d4200140068001002a007c01183a30022001408782070262005c0128035003a009c09f800f0056110a008c0110c46004a013c37b004d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2484831 : (runProg 6 (evenMask 217) (s2484831,get4 s2484831 0) p2484831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h28 h36 h56 h58 h64 h74 h82 h94 h100 h120 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u26 := (R (R (R Z4030 u56 56) u90 90) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u154 := (R (R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30) u58 58)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u212 := (R u154 Z3568 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u211 := (R u212 Z3830 212)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u188 := (R Z3864 u216 216)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u130 := (R Z3334 u211 211)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2484831 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z1392 u123 123),(R u64 Z2455 64),Z3959⟩,⟨Z525,(R u64 Z1615 64),Z2682,Z4146⟩,⟨Z794,(R u57 Z2076 57),(R u57 Z3000 57),Z794⟩,⟨(R Z1046 u5 5),(R Z2271 u100 100),Z3321,(R Z1046 u5 5)⟩⟩,⟨⟨Z264,(R (R Z1469 u30 30) u157 157),(R u121 Z2516 121),Z3992⟩,⟨(R u74 Z575 74),Z1732,Z2770,(R (R Z4162 u56 56) u120 120)⟩,⟨(R u65 Z854 65),(R u74 Z2150 74),(R (R Z3099 u123 123) u128 128),(R u65 Z854 65)⟩,⟨(R u71 Z1165 71),Z2339,Z3428,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z366 71),(R u94 Z1546 94),Z2588,Z4043⟩,⟨(R Z650 u69 69),(R (R u36 Z1839 36) u164 164),Z2843,(R Z650 u69 69)⟩,⟨Z932,(R Z2220 u123 123),(R u121 Z3142 121),Z932⟩,⟨Z1213,Z2368,Z3663,Z1213⟩⟩,⟨⟨(R u74 Z473 74),Z1577,(R Z2644 u123 123),Z4077⟩,⟨(R u71 Z751 71),(R u101 Z1932 101),(R u121 Z2932 121),(R u71 Z751 71)⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),(R u36 Z2237 36),(R (R Z3259 u123 123) u128 128),(R (R (R Z992 u18 18) u28 28) u148 148)⟩,⟨Z1341,(R Z2406 u39 39),Z3868,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1427,Z2465,Z3972⟩,⟨Z535,(R u94 Z1633 94),(R (R Z2698 u100 100) u120 120),Z4150⟩,⟨Z800,(R u121 Z2100 121),(R u57 Z3010 57),Z800⟩,⟨Z1076,(R u37 Z2291 37),Z3328,Z1076⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u94 Z1475 94),(R u121 Z2529 121),Z3996⟩,⟨(R u74 Z588 74),(R (R (R Z1762 u66 66) u97 97) u100 100),Z2784,Z4166⟩,⟨(R u82 Z903 82),Z2183,(R (R Z3103 u123 123) u128 128),(R u82 Z903 82)⟩,⟨(R u71 Z1174 71),Z2346,Z3469,(R u71 Z1174 71)⟩⟩,⟨⟨Z386,Z1553,(R Z2615 u179 179),Z4047⟩,⟨(R (R (R Z678 u10 10) u30 30) u142 142),(R (R u36 Z1843 36) u164 164),(R (R Z2856 u103 103) u120 120),(R (R (R Z678 u10 10) u30 30) u142 142)⟩,⟨Z945,Z2224,Z3158,Z945⟩,⟨(R Z1231 u120 120),Z2372,Z3670,(R Z1231 u120 120)⟩⟩,⟨⟨Z493,Z1585,Z2649,Z4134⟩,⟨Z764,(R u101 Z1937 101),(R u121 Z2940 121),Z764⟩,⟨(R u82 Z997 82),(R u36 Z2241 36),(R u64 Z3267 64),(R u82 Z997 82)⟩,⟨(R (R Z1363 u28 28) u155 155),Z2414,Z3891,(R (R Z1363 u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z1437,(R Z2486 u128 128),(R (R Z3976 u56 56) u120 120)⟩,⟨(R Z545 u67 67),(R Z1657 u128 128),(R u101 Z2738 101),(R (R Z4154 u56 56) u120 120)⟩,⟨Z804,(R Z2112 u97 97),(R u57 Z3014 57),Z804⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u101 Z2310 101),Z3384,(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u94 Z1529 94),Z2553,Z4009⟩,⟨Z605,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z2799,Z605⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R Z2195 u171 171),(R u57 Z3112 57),(R (R u82 (R Z916 u66 66) 82) u90 90)⟩,⟨Z1184,Z2353,Z3506,Z1184⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z1557,Z2621,Z4063⟩,⟨(R u7 Z710 7),(R u101 Z1892 101),(R u57 Z2922 57),(R u7 Z710 7)⟩,⟨Z952,(R u36 Z2228 36),(R u94 Z3194 94),Z952⟩,⟨(R u57 Z1251 57),Z2378,Z3755,(R u57 Z1251 57)⟩⟩,⟨⟨Z499,Z1592,Z2656,Z4138⟩,⟨Z774,(R (R Z2035 u39 39) u56 56),(R u121 Z2944 121),Z774⟩,⟨Z1003,Z2252,(R u64 Z3274 64),Z1003⟩,⟨Z1369,Z2424,Z3951,Z1369⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z1441 u90 90),(R u57 Z2497 57),Z3982⟩,⟨(R (R Z571 u28 28) u140 140),(R u36 Z1726 36),Z2753,(R (R Z4158 u56 56) u120 120)⟩,⟨(R u82 (R u65 Z840 65) 82),(R (R (R Z2141 u10 10) u58 58) u170 170),(R u64 Z3058 64),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u7 Z1139 7),Z2329,Z3390,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z339 7),(R u94 Z1536 94),(R (R (R Z2567 u18 18) u58 58) u178 178),Z4034⟩,⟨(R Z625 u5 5),(R u36 Z1827 36),Z2806,(R Z625 u5 5)⟩,⟨Z922,Z2203,(R u121 Z3132 121),Z922⟩,⟨Z1199,Z2361,Z3545,Z1199⟩⟩,⟨⟨(R u65 Z430 65),Z1564,Z2630,Z4073⟩,⟨(R u71 Z739 71),(R u37 Z1906 37),(R u57 Z2927 57),(R u71 Z739 71)⟩,⟨(R Z966 u67 67),Z2233,(R Z3237 u191 191),(R Z966 u67 67)⟩,⟨(R u121 Z1277 121),Z2383,Z3820,(R u121 Z1277 121)⟩⟩,⟨⟨Z512,Z1598,(R u36 Z2663 36),Z4142⟩,⟨Z782,Z2064,(R u121 Z2975 121),Z782⟩,⟨Z1025,Z2261,(R u64 Z3283 64),Z1025⟩,⟨Z1384,(R Z2434 u103 103),Z3955,Z1384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1393 u123 123),(R Z2457 u176 176),Z3960⟩,⟨Z526,(R u64 Z1616 64),Z2688,Z4147⟩,⟨Z796,(R u57 Z2080 57),(R u57 Z3001 57),Z796⟩,⟨Z1056,Z2276,Z3322,Z1056⟩⟩,⟨⟨Z267,(R (R Z1470 u30 30) u157 157),(R u121 Z2519 121),Z3993⟩,⟨(R u74 Z576 74),Z1755,Z2771,(R (R Z4163 u56 56) u120 120)⟩,⟨(R u82 Z891 82),Z2164,(R (R Z3100 u123 123) u128 128),(R u82 Z891 82)⟩,⟨(R u71 Z1167 71),Z2340,Z3443,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z367 71),(R u94 (R Z1547 u90 90) 94),Z2594,Z4044⟩,⟨Z652,(R (R u36 Z1840 36) u164 164),Z2847,Z652⟩,⟨Z935,(R Z2221 u123 123),(R u121 Z3143 121),Z935⟩,⟨Z1219,Z2369,Z3665,Z1219⟩⟩,⟨⟨(R u74 Z479 74),Z1580,(R Z2645 u123 123),Z4078⟩,⟨Z754,(R u101 Z1933 101),(R u121 Z2933 121),Z754⟩,⟨(R (R (R Z994 u18 18) u28 28) u148 148),(R u36 Z2238 36),(R (R Z3260 u123 123) u128 128),(R (R (R Z994 u18 18) u28 28) u148 148)⟩,⟨Z1358,(R Z2408 u39 39),Z3888,Z1358⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1428,(R Z2482 u128 128),Z3973⟩,⟨Z538,(R u94 Z1634 94),Z2700,Z4151⟩,⟨Z801,(R u121 Z2102 121),(R u57 Z3011 57),Z801⟩,⟨(R (R (R Z1098 u18 18) u30 30) u150 150),(R u37 Z2294 37),Z3372,(R (R (R Z1098 u18 18) u30 30) u150 150)⟩⟩,⟨⟨(R u71 Z320 71),(R u94 Z1476 94),(R u121 Z2532 121),Z3997⟩,⟨Z597,(R (R Z1763 u66 66) u97 97),Z2788,Z4167⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R Z2191 u171 171),(R Z3104 u128 128),(R (R u82 (R Z911 u66 66) 82) u90 90)⟩,⟨(R u71 Z1175 71),Z2347,Z3473,(R u71 Z1175 71)⟩⟩,⟨⟨(R u1 Z398 1),Z1554,(R Z2616 u179 179),Z4048⟩,⟨(R u94 (R u74 Z684 74) 94),(R (R u36 Z1844 36) u164 164),(R u57 Z2919 57),(R u94 (R u74 Z684 74) 94)⟩,⟨Z947,(R u36 Z2225 36),(R u64 Z3172 64),Z947⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2374,Z3689,(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨Z494,Z1586,(R u36 Z2650 36),Z4135⟩,⟨Z769,(R u101 Z1938 101),(R u121 Z2941 121),Z769⟩,⟨(R u82 Z998 82),Z2242,(R u64 Z3268 64),(R u82 Z998 82)⟩,⟨(R (R Z1364 u28 28) u155 155),Z2415,Z3940,(R (R Z1364 u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z1438,(R Z2487 u128 128),Z3977⟩,⟨Z546,Z1712,(R u101 Z2740 101),Z4155⟩,⟨Z805,Z2117,(R u57 Z3015 57),Z805⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u101 Z2313 101),Z3385,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨Z334,(R u94 Z1530 94),(R (R Z2562 u58 58) u178 178),Z4010⟩,⟨Z606,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R Z2801 u120 120),Z606⟩,⟨Z917,(R Z2196 u171 171),(R u57 Z3118 57),Z917⟩,⟨Z1187,Z2356,Z3519,Z1187⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z1558,Z2623,Z4070⟩,⟨(R u7 Z716 7),(R u101 Z1901 101),(R u57 Z2923 57),(R u7 Z716 7)⟩,⟨Z958,Z2230,(R Z3205 u128 128),Z958⟩,⟨(R u57 Z1253 57),Z2380,Z3756,(R u57 Z1253 57)⟩⟩,⟨⟨Z500,Z1594,(R u36 Z2657 36),Z4139⟩,⟨Z775,Z2052,(R (R u121 Z2945 121) u123 123),Z775⟩,⟨(R u82 Z1011 82),Z2255,(R u64 Z3276 64),(R u82 Z1011 82)⟩,⟨Z1372,Z2427,Z3952,Z1372⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z1444 u90 90),(R u57 Z2499 57),Z3984⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),(R u36 Z1727 36),Z2758,Z4159⟩,⟨(R u82 (R u65 Z845 65) 82),(R (R (R Z2142 u10 10) u58 58) u170 170),(R u64 Z3069 64),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u7 Z1141 7),Z2330,Z3424,(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 Z340 7),(R u94 Z1540 94),Z2568,Z4035⟩,⟨Z632,(R u36 Z1828 36),Z2817,Z632⟩,⟨Z924,Z2205,(R u121 Z3136 121),Z924⟩,⟨(R Z1205 u56 56),Z2362,Z3550,(R Z1205 u56 56)⟩⟩,⟨⟨(R u65 Z431 65),Z1565,Z2632,Z4074⟩,⟨(R u71 Z740 71),(R u37 Z1910 37),(R u57 Z2928 57),(R u71 Z740 71)⟩,⟨Z970,(R u36 Z2234 36),Z3251,Z970⟩,⟨(R u121 Z1279 121),Z2388,Z3823,(R u121 Z1279 121)⟩⟩,⟨⟨(R Z515 u3 3),Z1600,(R u36 Z2667 36),(R (R Z4143 u56 56) u120 120)⟩,⟨Z788,(R u57 Z2067 57),(R u121 Z2977 121),Z788⟩,⟨Z1028,Z2262,(R u64 (R Z3288 u56 56) 64),Z1028⟩,⟨(R Z1389 u123 123),Z2435,(R (R Z3956 u56 56) u120 120),(R Z1389 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z1425,Z2462,Z3963⟩,⟨Z529,(R u64 Z1626 64),(R (R Z2694 u100 100) u120 120),Z4148⟩,⟨Z797,(R u121 Z2093 121),(R u57 Z3002 57),Z797⟩,⟨(R Z1070 u69 69),(R u37 Z2278 37),Z3324,(R Z1070 u69 69)⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1472 u30 30) u157 157),(R u121 Z2523 121),Z3994⟩,⟨Z579,(R (R (R Z1760 u66 66) u97 97) u100 100),Z2772,(R (R Z4164 u56 56) u120 120)⟩,⟨(R u82 Z894 82),Z2170,(R (R Z3101 u123 123) u128 128),(R u82 Z894 82)⟩,⟨(R u71 Z1169 71),Z2341,Z3446,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z369 71),(R u94 (R Z1551 u90 90) 94),Z2597,Z4045⟩,⟨Z667,(R (R u36 Z1841 36) u164 164),Z2850,Z667⟩,⟨(R Z940 u3 3),(R Z2222 u123 123),(R u121 Z3144 121),(R Z940 u3 3)⟩,⟨Z1222,Z2370,Z3666,Z1222⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z1583,(R Z2646 u123 123),Z4132⟩,⟨Z758,(R u101 Z1934 101),(R u121 Z2934 121),Z758⟩,⟨(R (R Z995 u28 28) u148 148),Z2239,(R (R Z3262 u123 123) u128 128),(R (R Z995 u28 28) u148 148)⟩,⟨Z1360,Z2409,Z3889,Z1360⟩⟩⟩,⟨⟨⟨(R (R (R Z61 u10 10) u18 18) u130 130),Z1429,(R Z2484 u128 128),Z3974⟩,⟨(R Z540 u67 67),(R u94 Z1635 94),(R u37 Z2719 37),Z4152⟩,⟨Z802,(R u121 Z2106 121),(R u57 Z3012 57),Z802⟩,⟨(R (R (R Z1101 u18 18) u30 30) u150 150),(R Z2299 u173 173),Z3375,(R (R (R Z1101 u18 18) u30 30) u150 150)⟩⟩,⟨⟨(R u71 Z321 71),Z1499,Z2541,Z3998⟩,⟨Z599,Z1765,Z2796,Z599⟩,⟨(R (R u82 (R Z914 u66 66) 82) u90 90),(R Z2193 u171 171),Z3105,(R (R u82 (R Z914 u66 66) 82) u90 90)⟩,⟨Z1182,Z2348,Z3501,Z1182⟩⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z1555,(R Z2618 u179 179),Z4049⟩,⟨(R u94 (R u74 Z690 74) 94),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z2920 57),(R u94 (R u74 Z690 74) 94)⟩,⟨Z948,Z2226,(R (R (R Z3183 u30 30) u58 58) u190 190),Z948⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2375,Z3746,(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨Z496,Z1588,Z2651,(R (R Z4136 u56 56) u120 120)⟩,⟨Z770,Z2011,(R u121 Z2942 121),Z770⟩,⟨(R u82 Z999 82),(R u36 Z2243 36),(R u64 Z3270 64),(R u82 Z999 82)⟩,⟨(R (R Z1365 u28 28) u155 155),Z2418,Z3943,(R (R Z1365 u28 28) u155 155)⟩⟩⟩,⟨⟨⟨Z158,Z1439,(R u57 Z2490 57),Z3979⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),(R u36 Z1723 36),(R u101 Z2742 101),Z4156⟩,⟨Z811,(R (R Z2138 u58 58) u170 170),Z3052,Z811⟩,⟨(R u7 Z1132 7),(R u101 Z2320 101),Z3386,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z335 7),(R u94 Z1534 94),(R (R (R Z2563 u18 18) u58 58) u178 178),Z4011⟩,⟨Z609,(R u36 Z1820 36),(R Z2802 u120 120),Z609⟩,⟨Z919,Z2198,(R u57 Z3123 57),Z919⟩,⟨Z1193,Z2358,Z3521,Z1193⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z1559,Z2626,Z4071⟩,⟨(R u7 Z723 7),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2924 57),(R u7 Z723 7)⟩,⟨Z961,(R u36 Z2231 36),Z3211,Z961⟩,⟨(R u121 Z1274 121),Z2381,Z3757,(R u121 Z1274 121)⟩⟩,⟨⟨Z503,Z1595,(R u36 Z2661 36),Z4140⟩,⟨Z777,(R (R (R Z2058 u100 100) u103 103) u120 120),(R u121 Z2973 121),Z777⟩,⟨Z1015,Z2256,(R u64 Z3277 64),Z1015⟩,⟨Z1373,(R Z2430 u103 103),Z3953,Z1373⟩⟩⟩,⟨⟨⟨Z184,(R Z1446 u90 90),(R u57 Z2503 57),Z3990⟩,⟨(R u74 Z573 74),(R u36 Z1728 36),Z2760,Z4160⟩,⟨(R u65 Z849 65),(R (R (R Z2143 u10 10) u58 58) u170 170),(R (R (R Z3076 u28 28) u58 58) u188 188),(R u65 Z849 65)⟩,⟨(R u7 Z1146 7),Z2335,Z3425,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z341 7),(R u94 Z1541 94),(R u82 Z2574 82),Z4041⟩,⟨(R Z646 u69 69),(R u36 Z1831 36),Z2824,(R Z646 u69 69)⟩,⟨Z926,(R Z2217 u123 123),(R u121 Z3137 121),Z926⟩,⟨(R Z1206 u56 56),Z2366,Z3610,(R Z1206 u56 56)⟩⟩,⟨⟨(R u74 Z467 74),Z1566,(R Z2641 u123 123),(R (R Z4075 u56 56) u120 120)⟩,⟨(R u71 Z748 71),(R u37 Z1911 37),(R (R (R u57 Z2929 57) u58 58) u185 185),(R u71 Z748 71)⟩,⟨Z976,Z2235,Z3253,Z976⟩,⟨(R u121 Z1280 121),Z2389,Z3854,(R u121 Z1280 121)⟩⟩,⟨⟨(R Z519 u3 3),Z1603,Z2675,Z4144⟩,⟨Z790,(R u57 Z2070 57),(R u121 Z2978 121),Z790⟩,⟨Z1032,Z2265,(R u64 (R Z3289 u56 56) 64),Z1032⟩,⟨(R Z1390 u123 123),Z2439,Z3957,(R Z1390 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1426,Z2463,Z3965⟩,⟨Z531,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R Z2696 u100 100) u120 120),(R (R Z4149 u56 56) u120 120)⟩,⟨Z799,(R u121 Z2096 121),(R u57 Z3003 57),Z799⟩,⟨(R Z1072 u69 69),(R u37 Z2285 37),Z3326,(R Z1072 u69 69)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u94 Z1474 94),(R u121 Z2525 121),(R (R Z3995 u56 56) u120 120)⟩,⟨(R u74 Z584 74),(R (R (R Z1761 u66 66) u97 97) u100 100),Z2773,Z4165⟩,⟨(R u82 Z897 82),Z2179,(R Z3102 u123 123),(R u82 Z897 82)⟩,⟨(R u71 Z1172 71),Z2342,Z3449,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z370 71),(R u94 (R Z1552 u90 90) 94),Z2601,(R (R Z4046 u56 56) u120 120)⟩,⟨(R (R (R Z675 u10 10) u30 30) u142 142),(R (R u36 Z1842 36) u164 164),(R (R Z2855 u103 103) u120 120),(R (R (R Z675 u10 10) u30 30) u142 142)⟩,⟨(R Z943 u3 3),Z2223,(R u121 Z3150 121),(R Z943 u3 3)⟩,⟨Z1225,Z2371,Z3668,Z1225⟩⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z1584,Z2647,Z4133⟩,⟨Z759,(R u101 Z1936 101),(R u121 Z2939 121),Z759⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),(R u36 Z2240 36),(R u64 Z3265 64),(R (R (R Z996 u18 18) u28 28) u148 148)⟩,⟨Z1361,Z2411,Z3890,Z1361⟩⟩⟩,⟨⟨⟨Z141,Z1430,(R Z2485 u128 128),Z3975⟩,⟨(R Z541 u67 67),(R u94 Z1644 94),(R u101 Z2729 101),Z4153⟩,⟨Z803,(R u121 Z2109 121),(R u57 Z3013 57),Z803⟩,⟨(R (R (R Z1102 u18 18) u30 30) u150 150),(R u101 Z2304 101),Z3382,(R (R (R Z1102 u18 18) u30 30) u150 150)⟩⟩,⟨⟨(R u71 Z330 71),(R u94 Z1528 94),Z2544,Z4002⟩,⟨Z602,(R u36 Z1773 36),Z2797,Z602⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R Z2194 u171 171),(R u57 Z3106 57),(R (R u82 (R Z915 u66 66) 82) u90 90)⟩,⟨Z1183,Z2349,Z3505,Z1183⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z1556,(R Z2619 u179 179),(R (R Z4061 u56 56) u120 120)⟩,⟨(R u94 (R u74 Z697 74) 94),(R u101 Z1891 101),(R u57 Z2921 57),(R u94 (R u74 Z697 74) 94)⟩,⟨Z950,Z2227,(R u94 Z3193 94),Z950⟩,⟨(R u57 Z1248 57),Z2377,Z3754,(R u57 Z1248 57)⟩⟩,⟨⟨Z497,Z1589,(R u36 Z2655 36),Z4137⟩,⟨Z771,(R u36 Z2029 36),(R u121 Z2943 121),Z771⟩,⟨(R u82 Z1000 82),Z2250,(R u64 Z3271 64),(R u82 Z1000 82)⟩,⟨Z1368,Z2420,Z3945,Z1368⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z1440,(R u57 Z2493 57),Z3980⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),(R u36 Z1724 36),Z2748,Z4157⟩,⟨(R u1 Z823 1),(R (R (R Z2140 u10 10) u58 58) u170 170),(R u64 Z3057 64),(R u1 Z823 1)⟩,⟨(R u7 Z1135 7),Z2325,Z3388,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z337 7),(R u94 Z1535 94),(R (R (R Z2565 u18 18) u58 58) u178 178),(R (R Z4013 u56 56) u120 120)⟩,⟨(R Z621 u5 5),(R u36 Z1822 36),(R Z2805 u120 120),(R Z621 u5 5)⟩,⟨Z921,Z2201,(R u57 Z3124 57),Z921⟩,⟨Z1194,Z2359,Z3524,Z1194⟩⟩,⟨⟨(R u65 Z427 65),Z1560,Z2627,Z4072⟩,⟨(R u71 Z733 71),Z1905,(R u57 Z2926 57),(R u71 Z733 71)⟩,⟨(R Z964 u67 67),(R u36 Z2232 36),(R u64 Z3218 64),(R Z964 u67 67)⟩,⟨(R u121 Z1276 121),Z2382,Z3769,(R u121 Z1276 121)⟩⟩,⟨⟨Z509,Z1597,Z2662,Z4141⟩,⟨Z780,(R (R (R Z2060 u100 100) u103 103) u120 120),(R u121 Z2974 121),Z780⟩,⟨Z1021,Z2259,(R u64 Z3280 64),Z1021⟩,⟨Z1378,(R Z2432 u103 103),Z3954,Z1378⟩⟩⟩,⟨⟨⟨Z261,Z1447,(R Z2511 u33 33),Z3991⟩,⟨(R u74 Z574 74),Z1730,Z2762,Z4161⟩,⟨(R u65 Z851 65),Z2145,Z3098,(R u65 Z851 65)⟩,⟨(R u7 Z1148 7),Z2336,Z3427,(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z342 7),(R u94 Z1542 94),Z2579,Z4042⟩,⟨(R Z647 u69 69),(R u36 Z1834 36),(R (R Z2829 u39 39) u56 56),(R Z647 u69 69)⟩,⟨Z928,(R Z2219 u123 123),(R u121 Z3138 121),Z928⟩,⟨Z1210,Z2367,Z3613,Z1210⟩⟩,⟨⟨(R u74 Z470 74),Z1568,(R Z2642 u123 123),Z4076⟩,⟨(R u71 Z749 71),(R u37 Z1915 37),(R u121 Z2931 121),(R u71 Z749 71)⟩,⟨(R (R (R Z991 u18 18) u28 28) u148 148),Z2236,(R (R Z3258 u123 123) u128 128),(R (R (R Z991 u18 18) u28 28) u148 148)⟩,⟨(R Z1282 u90 90),(R Z2404 u39 39),Z3866,(R Z1282 u90 90)⟩⟩,⟨⟨Z522,Z1606,Z2677,Z4145⟩,⟨Z791,(R u57 Z2074 57),(R u121 Z2980 121),Z791⟩,⟨Z1038,Z2268,Z3319,Z1038⟩,⟨(R Z1391 u123 123),(R u64 Z2451 64),Z3958,(R Z1391 u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484831 ok2484831)
