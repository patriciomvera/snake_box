import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2374563 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 9371810785588751483038) (lf 2089087) (lf 126457259802696)) (node (lf 1220629) (lf 778319) (lf 3375433) (lf 1220629)) (node (lf 1318945) (lf 69825498701855) (lf 1867911) (lf 1318945)) (node (lf 7449468971) (lf 136904835899561) (lf 14362706006) (lf 7449468971))) (node (node (lf 11074183301) (lf 125907571875973) (lf 141303956250849) (lf 2031695)) (node (lf 47830433718291) (lf 14698586323) (lf 3408225) (lf 47830433718291)) (node (lf 11208532131) (lf 123710025212065) (lf 14228324376) (lf 11208532131)) (node (lf 132504104607913) (lf 7584194637) (lf 15302311990) (lf 132504104607913))) (node (node (lf 92919001325701) (lf 99135754527527676485861384) (lf 3260687) (lf 139652339056726)) (node (lf 84626873552489231146975240) (lf 1540282755513507862) (lf 3449251) (lf 84626873552489231146975240)) (node (lf 11611185285) (lf 130307766132933) (lf 14228357148) (lf 11611185285)) (node (lf 1396146674501730326) (lf 140203907735783) (lf 13087801408) (lf 1396146674501730326))) (node (node (lf 1433745) (lf 1794255) (lf 3359031) (lf 1433745)) (node (lf 1286173) (lf 9224371956933029675162) (lf 11274616839) (lf 1286173)) (node (lf 1384489) (lf 1908841) (lf 13892911144) (lf 1384489)) (node (lf 1581213) (lf 2056403) (lf 14362894422) (lf 1581213)))) (node (node (node (lf 1204359) (lf 1441187619047669792) (lf 141304358985951) (lf 1736783)) (node (lf 10537312403) (lf 1827023) (lf 3195211) (lf 10537312403)) (node (lf 53330676293661) (lf 140202833862871) (lf 2031751) (lf 53330676293661)) (node (lf 16040452263) (lf 132506789159081) (lf 16107536496) (lf 16040452263))) (node (node (lf 73735) (lf 8412634141899923931268) (lf 1157561459784024256) (lf 14363033686)) (node (lf 100615582834835) (lf 121510330785989) (lf 3514795) (lf 100615582834835)) (node (lf 15235080355) (lf 1153045214564941984) (lf 126454038577176) (lf 15235080355)) (node (lf 1466531) (lf 130307497500845) (lf 139650191573046) (lf 1466531))) (node (node (lf 110512261177481) (lf 936859236700815496) (lf 3277079) (lf 16644833376)) (node (lf 84628054252200188107194376) (lf 122060220809366) (lf 3416479) (lf 84628054252200188107194376)) (node (lf 8412490009117514285188) (lf 1044961022799544484) (lf 126454307012636) (lf 8412490009117514285188)) (node (lf 100617260679318) (lf 1974385) (lf 14228652096) (lf 100617260679318))) (node (node (lf 927837191354318982) (lf 1925339) (lf 3522871) (lf 927837191354318982)) (node (lf 10478164982626875768844) (lf 6510321693) (lf 12214919222) (lf 10478164982626875768844)) (node (lf 89464347826477860678565896) (lf 62129453998121) (lf 15302197288) (lf 89464347826477860678565896)) (node (lf 35738356244535) (lf 137454121795762) (lf 15435874371) (lf 35738356244535)))) (node (node (node (lf 1597603) (lf 1614019) (lf 1153061709118554334) (lf 15033172047)) (node (lf 10268876933) (lf 62128917192777) (lf 3424599) (lf 10268876933)) (node (lf 123705863954585) (lf 9371954918371161129118) (lf 11543969816) (lf 123705863954585)) (node (lf 35737416572945) (lf 7449976939) (lf 105565330604086) (lf 35737416572945))) (node (node (lf 1237127) (lf 7896134315035445444742) (lf 3416479) (lf 16107864176)) (node (lf 118209782161559) (lf 120960574963908) (lf 3457383) (lf 118209782161559)) (node (lf 11342749859) (lf 15772459235) (lf 92369446043676) (lf 11342749859)) (node (lf 12282388627) (lf 1957999) (lf 14228602938) (lf 12282388627))) (node (node (lf 1155085) (lf 647245) (lf 3490073) (lf 2031844)) (node (lf 84122707067016) (lf 53332287348761) (lf 3383707) (lf 84122707067016)) (node (lf 100616656707747) (lf 1612349146718330950) (lf 11544100904) (lf 100616656707747)) (node (lf 31339772715033) (lf 13577312605488242360368) (lf 126456722931776) (lf 31339772715033))) (node (node (lf 14026940553) (lf 14027432133) (lf 3350935) (lf 14026940553)) (node (lf 8117288054694580748428) (lf 123709890928797) (lf 1597575) (lf 8117288054694580748428)) (node (lf 8560081976655523119240) (lf 136905372803303) (lf 139649252048936) (lf 8560081976655523119240)) (node (lf 69823350956079) (lf 2040040) (lf 2031811) (lf 69823350956079)))) (node (node (node (lf 10000343173) (lf 1613893) (lf 141304358969585) (lf 15435874383)) (node (lf 14295474325) (lf 132505178546321) (lf 3277151) (lf 14295474325)) (node (lf 8265006124671624773776) (lf 12986944728738600452128) (lf 13087473688) (lf 8265006124671624773776)) (node (lf 97318524526761) (lf 16040943843) (lf 13893025846) (lf 97318524526761))) (node (node (lf 22541666164741) (lf 99135754527527676485877828) (lf 3547567) (lf 15302574166)) (node (lf 6715326495144419672198) (lf 120960574849172) (lf 3441009) (lf 6715326495144419672198)) (node (lf 15369281699) (lf 15772442787) (lf 105563585773596) (lf 15369281699)) (node (lf 11946721428) (lf 69826438324327) (lf 126456320278586) (lf 11946721428))) (node (node (lf 647215) (lf 1695949) (lf 3522845) (lf 139653412798566)) (node (lf 32437539397651) (lf 14967087323) (lf 3506559) (lf 32437539397651)) (node (lf 127005875364007) (lf 131407143526599) (lf 11274838056) (lf 127005875364007)) (node (lf 12819325099) (lf 9445818464107210014896) (lf 13423370312) (lf 12819325099))) (node (node (lf 1812111379) (lf 13758931085) (lf 3473729) (lf 1812111379)) (node (lf 12819095707) (lf 53332690034775) (lf 1736839) (lf 12819095707)) (node (lf 1342130966160039970) (lf 136905372803301) (lf 1597612) (lf 1342130966160039970)) (node (lf 140200551866543) (lf 16846250171) (lf 14228717640) (lf 140200551866543))))) (node (node (node (node (lf 1106053) (lf 1581121) (lf 210015244632158) (lf 131954818023496)) (node (lf 15944596496389) (lf 909391) (lf 3424585) (lf 15944596496389)) (node (lf 35736342749209) (lf 105784551419033653416149022) (lf 15436144742) (lf 35736342749209)) (node (lf 12819243183) (lf 128108474212521) (lf 15033794656) (lf 12819243183))) (node (node (lf 13221666949) (lf 125908377247941) (lf 141303956250817) (lf 2031823)) (node (lf 30238650343447) (lf 14295916691) (lf 3440993) (lf 30238650343447)) (node (lf 11476967587) (lf 141302345474209) (lf 117657945423896) (lf 11476967587)) (node (lf 8855301943827497320592) (lf 132507057873069) (lf 126456051843126) (lf 8855301943827497320592))) (node (node (lf 110511187370117) (lf 128106595147973) (lf 3326223) (lf 15302656096)) (node (lf 84628054252200188107210772) (lf 1540279456911376406) (lf 3219847) (lf 84628054252200188107210772)) (node (lf 15369347237) (lf 128108474179749) (lf 117658213859356) (lf 15369347237)) (node (lf 11437260579666835849238) (lf 140203907735727) (lf 109964048269376) (lf 11437260579666835849238))) (node (node (lf 1302663) (lf 1925327) (lf 3408183) (lf 1302663)) (node (lf 15944730714125) (lf 1810525) (lf 11275395112) (lf 15944730714125)) (node (lf 89464347826477860678582308) (lf 62129454243913) (lf 14228455464) (lf 89464347826477860678582308)) (node (lf 1417373) (lf 1859795) (lf 15033983072) (lf 1417373)))) (node (node (node (lf 1335431) (lf 1441187619047604256) (lf 141304358985919) (lf 1736911)) (node (lf 14295408787) (lf 1958095) (lf 3244363) (lf 14295408787)) (node (lf 53330676293657) (lf 123710025162911) (lf 17046757502) (lf 53330676293657)) (node (lf 16040583343) (lf 136904835670185) (lf 2031788) (lf 16040583343))) (node (node (lf 188423) (lf 1630279) (lf 3227907) (lf 15034122336)) (node (lf 118207768879251) (lf 121510330785941) (lf 3539297) (lf 118207768879251)) (node (lf 8338730055520019054755) (lf 9445746397716005126304) (lf 131951596797976) (lf 8338730055520019054755)) (node (lf 1466515) (lf 1080994218402152652) (lf 105565599039546) (lf 1466515))) (node (node (lf 110512261243017) (lf 1044945627757707400) (lf 3375385) (lf 139653010145376)) (node (lf 88520954929289) (lf 118211594469526) (lf 3506557) (lf 88520954929289)) (node (lf 1368103) (lf 1062975421309026468) (lf 131951865233436) (lf 1368103)) (node (lf 104465886920854) (lf 62129856946257) (lf 117660629778496) (lf 104465886920854))) (node (node (lf 1140957193) (lf 1053962173398220994) (lf 3359035) (lf 1140957193)) (node (lf 10805813403) (lf 123709890978005) (lf 12483354682) (lf 10805813403)) (node (lf 97318121824421) (lf 132506789404901) (lf 126455112319016) (lf 97318121824421)) (node (lf 35738356244511) (lf 17181909224) (lf 15436636262) (lf 35738356244511)))) (node (node (node (lf 873787397950718084) (lf 1630403) (lf 1153061709118423230) (lf 15034081376)) (node (lf 117108257235077) (lf 53331750363153) (lf 3490135) (lf 117108257235077)) (node (lf 88521223381137) (lf 1843297) (lf 100065759117336) (lf 88521223381137)) (node (lf 62126769446953) (lf 7315742763) (lf 12214362166) (lf 62126769446953))) (node (node (lf 1368199) (lf 8486430125394151096454) (lf 3449251) (lf 2031828)) (node (lf 100615985488019) (lf 120960574963860) (lf 3506535) (lf 100615985488019)) (node (lf 125905424130211) (lf 15369789603) (lf 11544002588) (lf 125905424130211)) (node (lf 1466533) (lf 62129856929895) (lf 117660227125306) (lf 1466533))) (node (node (lf 1207006482650996740) (lf 745551) (lf 3522841) (lf 17047519358)) (node (lf 87971199090824) (lf 48934106505241) (lf 3408255) (lf 87971199090824)) (node (lf 100617059377319) (lf 1612349146718330918) (lf 100066832859176) (lf 100617059377319)) (node (lf 35737953443865) (lf 13577312604388730732592) (lf 131954281152576) (lf 35737953443865))) (node (node (lf 11879587985) (lf 15906513101) (lf 3375425) (lf 11879587985)) (node (lf 10805829783) (lf 121510330736797) (lf 13422878792) (lf 10805829783)) (node (lf 1044928033423917192) (lf 132506789404841) (lf 12215222326) (lf 1044928033423917192)) (node (lf 69823350956063) (lf 17114816747) (lf 17047249022) (lf 69823350956063)))) (node (node (node (lf 11074084997) (lf 117111747322053) (lf 141304358969569) (lf 15436734566)) (node (lf 14295408773) (lf 8265082710607389065360) (lf 3318163) (lf 14295408773)) (node (lf 1335331) (lf 12986944728738332016672) (lf 109961363914776) (lf 1335331)) (node (lf 106114751766697) (lf 9224444023324234498218) (lf 14228570166) (lf 106114751766697))) (node (node (lf 40133852274697) (lf 99135164195684672269221896) (lf 3383707) (lf 126458199326806)) (node (lf 7895918115861830975622) (lf 1761367) (lf 3457393) (lf 7895918115861830975622)) (node (lf 11611218085) (lf 8634112179769926238370) (lf 13087506460) (lf 11611218085)) (node (lf 1499191) (lf 69826438291503) (lf 131953878499386) (lf 1499191))) (node (node (lf 9961593105864873607174) (lf 1679555) (lf 3424553) (lf 16644964464)) (node (lf 50031738724379) (lf 14832853203) (lf 3539327) (lf 50031738724379)) (node (lf 6715398561535624495238) (lf 1071984270166999238) (lf 13087604776) (lf 6715398561535624495238)) (node (lf 1532077) (lf 9445818464106941382832) (lf 1736771) (lf 1532077))) (node (node (lf 10134659219) (lf 15906611405) (lf 3506497) (lf 10134659219)) (node (lf 12819095703) (lf 69825498701915) (lf 14362402902) (lf 12819095703)) (node (lf 837765199746654370) (lf 132506789388489) (lf 13423181896) (lf 837765199746654370)) (node (lf 140200551833775) (lf 16846119099) (lf 117661166649416) (lf 140200551833775))))) (node (node (node (node (lf 1204357) (lf 11806208975238511067168) (lf 210015244632126) (lf 16644636744)) (node (lf 10268876947) (lf 1712335) (lf 3457353) (lf 10268876947)) (node (lf 35736342732825) (lf 105785658223678075989245982) (lf 16107233392) (lf 35736342732825)) (node (lf 12819226795) (lf 136905372803273) (lf 1867948) (lf 12819226795))) (node (node (lf 13221798021) (lf 125908377182341) (lf 141303956119745) (lf 17046683727)) (node (lf 47832447000599) (lf 14698602707) (lf 3473761) (lf 47832447000599)) (node (lf 12013838499) (lf 141302345375905) (lf 123155503644696) (lf 12013838499)) (node (lf 1499315) (lf 130307900350637) (lf 131953610063926) (lf 1499315))) (node (node (lf 92919001391241) (lf 128106595131529) (lf 3490065) (lf 126458870415456)) (node (lf 84628054252196339615170568) (lf 12617996333166656798742) (lf 3375485) (lf 84628054252196339615170568)) (node (lf 125905692565637) (lf 1062977070778040516) (lf 123155772080156) (lf 125905692565637)) (node (lf 104465887019174) (lf 140203773485287) (lf 12885549120) (lf 104465887019174))) (node (node (lf 1433735) (lf 1794243) (lf 3424567) (lf 1433735)) (node (lf 51129237069845) (lf 6510321755) (lf 1409159) (lf 51129237069845)) (node (lf 89464347826474012186542088) (lf 62129454243881) (lf 117659019165736) (lf 89464347826474012186542088)) (node (lf 105565599924380) (lf 1859763) (lf 1867843) (lf 105565599924380)))) (node (node (node (lf 1335443) (lf 11806208975238511067168) (lf 141304358887615) (lf 14362001487)) (node (lf 10537345173) (lf 53331750395977) (lf 3342667) (lf 10537345173)) (node (lf 53330676293649) (lf 140202699612375) (lf 85772107743256) (lf 53330676293649)) (node (lf 62125695688745) (lf 9150666052579048063144) (lf 17047060606) (lf 62125695688745))) (node (node (lf 319495) (lf 56630687899719) (lf 3293443) (lf 1867988)) (node (lf 100615985504407) (lf 117112149942421) (lf 3359079) (lf 100615985504407)) (node (lf 1351717) (lf 1153045214430625952) (lf 16644243480) (lf 1351717)) (node (lf 12550856883) (lf 1080994218402152620) (lf 109963645616186) (lf 12550856883))) (node (node (lf 6198790635083801870468) (lf 1044949476249747592) (lf 3408153) (lf 15436906598)) (node (lf 720660063086346376) (lf 122060220711062) (lf 3539325) (lf 720660063086346376)) (node (lf 56628003282983) (lf 1062977070777794724) (lf 16644276252) (lf 56628003282983)) (node (lf 35737953558569) (lf 62129722499121) (lf 123158187999296) (lf 35737953558569))) (node (node (lf 82209907429036952849055752) (lf 7315529805) (lf 3391803) (lf 82209907429036952849055752)) (node (lf 14832345243) (lf 121510733455517) (lf 12886007872) (lf 14832345243)) (node (lf 92919941079177) (lf 136904835916005) (lf 131952670539816) (lf 92919941079177)) (node (lf 69823350956091) (lf 17181909224) (lf 16107724912) (lf 69823350956091)))) (node (node (node (lf 872488965) (lf 1728707) (lf 1153061708313116862) (lf 1867855)) (node (lf 14295441557) (lf 132506252353741) (lf 3539287) (lf 14295441557)) (node (lf 123705863905425) (lf 12986944728738600517712) (lf 102264782405656) (lf 123705863905425)) (node (lf 62125695639569) (lf 7449960491) (lf 13087719478) (lf 62125695639569))) (node (node (lf 1630343) (lf 8486466157489704943750) (lf 3482023) (lf 17047388286)) (node (lf 118209782145171) (lf 117112082825364) (lf 3285391) (lf 118209782145171)) (node (lf 11611185315) (lf 15772475619) (lf 100066027552796) (lf 11611185315)) (node (lf 1466517) (lf 69826572574823) (lf 123157785346106) (lf 1466517))) (node (node (lf 647185) (lf 876623) (lf 3391773) (lf 131956831289446)) (node (lf 1269787) (lf 53332287234073) (lf 3441023) (lf 1269787)) (node (lf 100617059360931) (lf 1612345848116068390) (lf 102265856147496) (lf 100617059360931)) (node (lf 172627486793770) (lf 141303419363565) (lf 16644571200) (lf 172627486793770))) (node (node (lf 14027071633) (lf 14832738501) (lf 3408193) (lf 14027071633)) (node (lf 12819112095) (lf 1008927827197264028) (lf 1695879) (lf 12819112095)) (node (lf 1044931881915957384) (lf 136904835915977) (lf 12483657786) (lf 1044931881915957384)) (node (lf 34638576148511) (lf 17114816731) (lf 13422420040) (lf 34638576148511)))) (node (node (node (lf 13221568645) (lf 125908377215173) (lf 141304358969537) (lf 16107044943)) (node (lf 7822122132367603810436) (lf 8855446076609906966672) (lf 3342687) (lf 7822122132367603810436)) (node (lf 2885984291) (lf 12986944727638820388896) (lf 10201194520) (lf 2885984291)) (node (lf 97318390276241) (lf 1941613) (lf 117659958689846) (lf 97318390276241))) (node (node (lf 40134926016521) (lf 99135754527523827993837576) (lf 3326221) (lf 131955757547606)) (node (lf 7896026205551422750854) (lf 52232641372183) (lf 3482023) (lf 7896026205551422750854)) (node (lf 11342749829) (lf 128108474425541) (lf 109961632350236) (lf 11342749829)) (node (lf 1396149973103861798) (lf 132507192090855) (lf 16644522042) (lf 1396149973103861798))) (node (node (lf 1187975) (lf 1794253) (lf 3309867) (lf 139654083887216)) (node (lf 87421711769747) (lf 16846135515) (lf 10201653272) (lf 87421711769747)) (node (lf 8486285992611741450374) (lf 1071984270166999206) (lf 109962437656616) (lf 8486285992611741450374)) (node (lf 1532061) (lf 9445818463007429755056) (lf 1736899) (lf 1532061))) (node (node (lf 10403111059) (lf 663631) (lf 3522881) (lf 10403111059)) (node (lf 14966579351) (lf 69825498701911) (lf 15033491552) (lf 14966579351)) (node (lf 8707655931444491223180) (lf 132506789388457) (lf 1695916) (lf 8707655931444491223180)) (node (lf 140200551833759) (lf 1144052309766652090) (lf 123158724870216) (lf 140200551833759))))) (node (node (node (node (lf 1597573) (lf 1441187619047669808) (lf 210015244501054) (lf 139651399532616)) (node (lf 117108257235091) (lf 1695943) (lf 3539273) (lf 117108257235091)) (node (lf 53328528777241) (lf 140202833862875) (lf 2031623) (lf 53328528777241)) (node (lf 12819226791) (lf 136905372803241) (lf 15436447846) (lf 12819226791))) (node (node (lf 1105927) (lf 7822338331541218279556) (lf 1157564758318907584) (lf 17047347326)) (node (lf 84023517546408279781031942) (lf 14430134419) (lf 3490145) (lf 84023517546408279781031942)) (node (lf 15235063971) (lf 1153045214564942032) (lf 15302066200) (lf 15235063971)) (node (lf 1532083) (lf 132507057823917) (lf 16644489270) (lf 1532083))) (node (node (lf 110511187435657) (lf 1044949476249747652) (lf 3211543) (lf 131956428636256)) (node (lf 84628054252200188107210760) (lf 122060220809414) (lf 3391869) (lf 84628054252200188107210760)) (node (lf 15369281669) (lf 1062977070778040484) (lf 15302098972) (lf 15369281669)) (node (lf 104465887019158) (lf 8855513644349823500462) (lf 13893107776) (lf 104465887019158))) (node (node (lf 1695903) (lf 1925315) (lf 3506487) (lf 1695903)) (node (lf 10478164982626875818004) (lf 6510321741) (lf 12214255623) (lf 10478164982626875818004)) (node (lf 89464347826477860678582280) (lf 57731273269289) (lf 123156577386536) (lf 89464347826477860678582280)) (node (lf 1564735) (lf 1728691) (lf 1867971) (lf 1564735)))) (node (node (node (lf 1597587) (lf 1441187618644951072) (lf 141304358756543) (lf 14362992726)) (node (lf 117108525703317) (lf 44535388905489) (lf 3359063) (lf 117108525703317)) (node (lf 88521357631641) (lf 8265145767599913156766) (lf 92369177608216) (lf 88521357631641)) (node (lf 62126769446959) (lf 8855486620552901755048) (lf 102266795671606) (lf 62126769446959))) (node (node (lf 1122439) (lf 127008023060679) (lf 3350935) (lf 15436775526)) (node (lf 118208171548823) (lf 121510330671253) (lf 3424615) (lf 118208171548823)) (node (lf 95119098552483) (lf 15504023779) (lf 139648178307096) (lf 95119098552483)) (node (lf 12282388643) (lf 1080994217999302828) (lf 13893058618) (lf 12282388643))) (node (node (lf 7379382255801213173892) (lf 1044949476249731208) (lf 3424537) (lf 16107995248)) (node (lf 87971199107220) (lf 53332287348809) (lf 3359103) (lf 87971199107220)) (node (lf 56628540153895) (lf 1892455) (lf 139648446742556) (lf 56628540153895)) (node (lf 35737953558553) (lf 13577312605488510992432) (lf 15302393920) (lf 35737953558553))) (node (node (lf 10805715081) (lf 5436448781) (lf 3522875) (lf 10805715081)) (node (lf 14832378013) (lf 123709890928845) (lf 1105987) (lf 14832378013)) (node (lf 792726454291169416) (lf 128108608659657) (lf 16644374568) (lf 792726454291169416)) (node (lf 69823350956087) (lf 2097401) (lf 2031683) (lf 69823350956087)))) (node (node (node (lf 2483134469) (lf 1859779) (lf 1148555359906676926) (lf 1867983)) (node (lf 10537312389) (lf 132506252353737) (lf 3211615) (lf 10537312389)) (node (lf 7084274890716363292816) (lf 12986944728738600517664) (lf 105563317338136) (lf 7084274890716363292816)) (node (lf 62126769446929) (lf 16846266603) (lf 109963377180726) (lf 62126769446929))) (node (node (lf 1122313) (lf 1646665) (lf 3514795) (lf 123159664394326)) (node (lf 118209782210711) (lf 990909030104334484) (lf 3375473) (lf 118209782210711)) (node (lf 125905692565667) (lf 15504007331) (lf 102265050841116) (lf 125905692565667)) (node (lf 1351829) (lf 62129856897071) (lf 15302344762) (lf 1351829))) (node (node (lf 647199) (lf 12175328519692063703106) (lf 3490077) (lf 16644882534)) (node (lf 32437673631771) (lf 6376087579) (lf 3473791) (lf 32437673631771)) (node (lf 127005875298467) (lf 13208364209916567142438) (lf 105564391079976) (lf 127005875298467)) (node (lf 172627486793754) (lf 9445818464107210014928) (lf 139650862661696) (lf 172627486793754))) (node (node (lf 7674638256168252833928) (lf 15906480325) (lf 3440961) (lf 7674638256168252833928)) (node (lf 10671579287) (lf 1826911) (lf 1736711) (lf 10671579287)) (node (lf 1400875) (lf 136904835915945) (lf 12886310976) (lf 1400875)) (node (lf 69823216705591) (lf 17114816699) (lf 13893173320) (lf 69823216705591)))) (node (node (node (lf 13221601413) (lf 117111478853765) (lf 141304358904033) (lf 16107823216)) (node (lf 1237015) (lf 14430150867) (lf 3375457) (lf 1237015)) (node (lf 2886000675) (lf 141302345490653) (lf 13892780056) (lf 2886000675)) (node (lf 132503030833321) (lf 7584194667) (lf 123157516910646) (lf 132503030833321))) (node (node (lf 40134926082057) (lf 99135754527527676485877768) (lf 3211535) (lf 16644751446)) (node (lf 1253401) (lf 1540282755513507910) (lf 3252619) (lf 1253401)) (node (lf 15369314469) (lf 125909316706469) (lf 13892812828) (lf 15369314469)) (node (lf 1396149973103861782) (lf 140203907735787) (lf 139650460008506) (lf 1396149973103861782))) (node (node (lf 1302673) (lf 1925325) (lf 3326251) (lf 17047683198)) (node (lf 981886983952621714) (lf 16846151899) (lf 10470088732) (lf 981886983952621714)) (node (lf 8486322024707295297670) (lf 1044962122311188646) (lf 11274936360) (lf 8486322024707295297670)) (node (lf 1581229) (lf 2056419) (lf 14362001475) (lf 1581229))) (node (node (lf 7748434236364146507923) (lf 647239) (lf 3547567) (lf 7748434236364146507923)) (node (lf 14966841503) (lf 53332690001951) (lf 1867783) (lf 14966841503)) (node (lf 3154468903) (lf 136904835899593) (lf 1736876) (lf 3154468903)) (node (lf 7084410014100092207262) (lf 25502253148) (lf 15302459464) (lf 7084410014100092207262))))))
set_option maxRecDepth 524288 in
private def p2374563 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xbee149828d05f51706253831c8b2b0dd41f844fb876a1012093c12707d10c0600384fa85f70bec18086928af300fc1b481688ab7001c2ad445d8022003c00384bc82f300fc0c983690db50006000845d02f1156e0078011090514ee008800f0951146601f82d50d9113ee008800f098513e60e681cf0a1d089e1b6832f06920d1c13b822689e700fc2bd449d86e20faa1e2c3c506b5063e0c7839f0d25110e221849c89e30f1419a839a89cb0cc41f444dd87c20ad2009c5050025134627e84d08993137426444c38a12130a260c4e9098112f627684bc89bf13e42ee44bb89f612ea258c503096112a626f84a88937140424d44938a16124a242c4e30909120e272848288e313cc238426b89ea09aa109c035042508d6143823484630a1c1184233850e08ca135c4f104d50046008826a800f001c135400f801e09aa009c5ed002513462f180128993146400944c38be2004a260c595002512f62e080128977178400944b18bd6004a254c53b0025126e2f38012892717cc00944858ab6004a241c579002511c62ec801284cb099400942138426004a10ac2150025096e12d8012842308440094217842e004a21ec4710879000624d800088af130c22b447f8982120a236c4c908d901b6254806c88df12a4249446b897a12ea222c4bd096110b625e848480db11140364001885a000208cc07502310c16140830486070a0418140a78056029a027c02f009d0a6e21086b2844f0844113404d805e0132142c28505350a76142829c817700c405d40bd806202f205cc03101710576019815c878f0a2c1e3415b8066056a0afc03302bd0c46144831084530844114433b842e0cea187c289061d08d610982348463084c1184233842608ca22fc0310d011106184832880b7110402d441785ee105a217c47f08dd060e268846a80e701cc0c1429786120a5c193425782f2095c217845e8e0f02dc0e344b587c60f841cd430b874e0d32057c0af06160b32220c4b5088102ae05582c88d63071c0e280ad0d610b6e16d82d9058d1c160fd81fd00d11c0e197835a8e03027c16446ff813e0bdc16446fd85f20afa37dc2390df30afc247848089230c5c219c43309211bde16582cd054a0c4237ac3e7037112362468256887710ec37446f384061bc61f883ef070a109a377c293047d03d60e481c7030e03d2122c1b907ce0ad2027c01d048a013a102c1cf03d2081433286e88ddb077c2c646eb82a21a3a374c0a5037d1b9e21083ee8dcb0b5436c46cd884a0fba229c2d50d99113e260844e887310e4229443f887e016a371c47708ca1b1a370c1350b191b7e09d858c8dbb11f40b4445b8982116a23ec47d08b51b6e148810b0482083423e84828db30a4418e46d7816a072236ac10504111b4e05882ca81bf0e2c1f8407d80fa037a368c0b1038d1b3608386cc8d9f0dfc1f546cd807e0322365c151038903de111834a81bf03dc06f44518952114208ac47d089d044608881148d930da4148823e8d8f053c0de448f89a2123a362c32f043a0dbc1a446c383de081a360c2a105611afe04982b4823303cc08c46bd83ee06fa1a2c21d06891226199834688af122412b4437886e115a35dc30908251ae60fb85d68d6f0a7c159442f885e123235ac2fd080d033604780cc8d670e141f546b182a601a2357c32f068911562648454864b0a8c15a4119864a0462356c21d06911aae0a881af0391060e0c180f581ea01a222cc43908b110ce21984a28d530c2416446a786fe0fc2352c13b0b0917762ee80128d4708741a283e305611a8627c860b00d11a7e151807e834306840ba469d812a034234dc62b0c6a106c3194699899e082a34bc687093d1a56199834888c31184268844a8d27016c12b843f09861222348c26905e91a3e0e281c901f602ea346c43107dd10ee21d84608d1707fc107467585e20aca339c37907d9198e1b683ec886317fc33984308bef11ec253c4a9094d0d0e1a182b4898f131c26484a0886b0a7c16544318c0a0fc42ff85d90bf213cc302868b0372022c04d80130666026429e80950a3617dc1c083790aba180c347868d0b8604140e9820f08f210d425d8431073a0d2c2bd82ad0446076c1f486630b5a181c0f68674886318142ff83790c060db430084f30bee176411983610bf210c41e785fb076a0a7c163860708120fa2347c1930b861a360ef857a886318142ff83790c060e042ae836d0c020d8434685c3020a074c107847508f210c421a84c709760ffc1e782e9076a17f420d86068d1b18142ff83790c060db43008361083a109430385fd076a0bf41e784030d0e12da345c3e7035606a400982250d13026c15a467586da0e04300855d076a064c202820d099f19d42674469887211a2343c4d1099d10ee21d868588e60822257c4af09821352341c1a5038d1a0607b807d017119fe082820e8cfb0cbc1ae467b89aa119626084648cf3135426084908cef0a841f4467589a211ca339c1430af519c614f82c6810f021c15182b2822b0454034417180e205c2221c05b085e110a337c2e9062d19ae1bc866a8cdb0e9c0a183468cd70e9c1a3466988ea199e26484c6895b1344256466588e612fe268846089170e1c1f6447d898211da0ffc43908f9017e02f806103fd10ae0008257085612fc245466387e60fd4135426784ce004a330c21d0561) (ReplayFast.packedGroup 6 0x1b72145c36d0515187e30b861f0c461f261bc83f08f8f07bc3b247b383d21c72381c1df0af90a2e143828b0e0508160828204849f19343d98642849307443014137849e09241ba823481ef04dc1d480f68f8b159c0c986468f870e943e146798ace15742b285530ad6143c17e822d014a19e23e1c3a9002117762ee859e8f77175c20d85cc8f3f16a420d859e8ef71e7c32946ef807a1bba348c1f70379097e12f869087b709c415c427387b609cc1ec472983521ca2055c2a701551da61b083f08893016c22480a68ecf194c0f785a08ecb1c7c3b284728e87109c1f7446185d2042417e82cf0ef506163d581c50256061410043fd8e32099c13283fc8827079c0f4841307ee12920e1c0c708c2070a05cc29f0ce21a2c07e879d000a02e2389c14b0e250ebe1a2821d0e8505e60e98178875b0eb412f83ae85830bf416042fb85020bea3a6c2810ed103d63d080f48867002c219418d831a1d9a278c0350e9907460e887ba83eb02640fa43c587e613c219ac3350789156e2be855a8603188c1804235806a08d2119c03504651ed631380070f691f060ed858c8f7f027c08080ce8d27024409e81b8817b1a4c05e47bd8dc2124a3bac3870ee91eee0a781c08f730e741ff47b785d60bbc00847b58c4e004400784928f6717fc3d686388cff074c33f47b18c660a7c31f42c3891e0b0a347c7a10d1d08c601a82308f5f0f9c16347ad86c60ed425946eb8ede1e62219c00d0dd503e607c8200821b0a4c086831c858b10cc16247ab839203ec0e247a98b36073c2e4475382160a443a947a7806200cc0e5479b87de1e6c3d2c76f0a4d1e563ca850c8deb0a8c37a87a3826204f410a44c785d20424263479d856a0acc13a82288f370fc406f879b034a1e743d0c031006607223cec7a106ee0e04119873b0c5a022c04d879d09351e5e14882d50f2d1e861c086a48f3f1064327479d8d961bac20786708f370fc41c0841d0f33173c0e785a08f2f041c17484c7863a131c1ff415382a607ec0e246cb835e1b2a1ddc1f1077610123cac1e30a211e4e0ed85828f23076c2c0478f83b615fa3c6c5410f17078c2bf478983c616023c3c4bd0846004a3c2c2b30562022c108478383b615da0cbc1df0b05063e0cb80e707fe036c0c7478183b615ca36bc10b03a61e0229fc1b10dad14ee29f853a896708b416782fd09651e0601f82d501911c961fa87248eff1b1c37485288d27034c07980d08cdb0c24163436b86d619b21dcc3b90d251df61f780df07e210741bb82330ef1063e1d0818e892b03f405c41c1814a0b4c11682c3092a11a40e042cd86120b1c16683e1054e02e407d84128ceb0a8c33a443982161ad4063843909b51dee2038697062d1de614f8671086a1a2c07e82b30eef0b64188477588420faa3b9c0990ce91dc620c83ec89171064245476f87020fc23b6c37707e11dae2108672895f0ed425744eb839a13aa18ac75906291da617f82f90d251d9e1b283b707a11d9634384068ec7082408a80c68ec3041c337475d870e0fc2257c4fb095e0d5a369c0b10da60b341f3840f038d1d6621982be8e8302540a187548bc3042c0c985e08e0f0bdc3384679880e19e4162469586f21a52122c09504891bde20e83ee8d7f0a4418d468b85960b1c07e807b017117de2fb831a81ff0b3416586f707ce03fc3834239885a08e22dec68b095516ee14f82b08b6f0cd41f445b381260ad400e80d08b5b087c35f42c185a21c7c239848f05811556148836907a112ce1a884b308de0afa275c19303de1b8c36144a58b7a1d7427585b706da0de41bf82330b7616b43ac85550b62129404a8515007e026429b80810e8216ac0e981050cfe11dc22780c901820b4c04f84350b651d7e04f80c08ebb0fc42de47598eb216f2375c1a90dd51d661f883810b6d12963ac85b082f30b540bc442d885a12922bcc1d3032615e23acc5b70eb213ac3aac1b9048a06ac0d487548eb70cbc1af4759828615d236ec6dd041d1d5e1f382b2848300fc1204755844a08423a9c20b07a611ac23c475183c615da3a7c41b07dd1d3621083eb06e20e14119420d834a1a0c0e481e7029608341a9844508f10ca6159802304510c1e175830706511d2e01c808301911d260d781b104211d1e10e874306911d1618486708e870f8c15a474183be15d20c4c35f06b6056e0c4815a8e7f050c185473d88361b3a39dc1a5037119fe0c9867e8e7307440e985908e6f19ec374473583ee1b1c33d84fa8cdb0cbc33641f5812e022426f40a3814607d2399c3bf07e61042398c54b03c61622397c54503c6160a396c1e103be14ca395c27d05020c52394c1ab09811c9e30a85e509fe1a4a392c2a507d11c8e19982168e430ccc1a541f583ea06fa38fc10b0411058e0a5812d02c51c7608482088e3700ac01480c68e33085410b83e88e2f09f4140831a8207040c0f582088e2b0a0c14084028e270ec41ae471183da13ea387c38507e11c361da84028e1707b436a445d8b8e117229dc0070a7517b62f682ca8e1307b435a46db834a05a40b3812d029606e40e48081013e0312364c1c5039203ec340c07b017517ce08581050a8917c62cc8011000e003c26045ed816e0c4416345eb830e05722f3c32f06da0d1a2f1c36d07e117860e9820e8bbb1ad42ce43cf873a0ec41e745d983da133e10384cf09f5)) (q (ReplayFast.packedGroup 6 0xac014802d03850d1e198834683330664285865f09a6096432944d3833218d2260c7c10b7d08861bf834d068e0884391420d843a1b1410682b488df0f940dc43cd8d0e13ea1afc1ab010a06e20ccc199011e04c404a85090ca204fc3aa42998532150a194c1b9027e1f5215fc3290b75066604781310c6502c60f1854c811f023c27e80b10b061d0432140b1811e18aa055c1dd0a89023e0cc837101561d0c0cc84ed016216442e8808f0b960bf415f86b504be1bc42e142bf83ee1e0c2d5408f812a023c260425f89b211bc15f420b8d6e0ad410e82330ce20b2c07e877683331754055c74301620d7c055855303de025412f853102120ba4260856505fa1ad423084db09a613642ae81ff0cce129c10583ff06320e741e68569033215b2260c29f0d6e0ad41b886f104ea08cc3df82f484bf1d0c05580b1012a154c0f7835f0fd2159417e86b509b211bc2b485e30ad6097c15a821d057e157212fc3e70546163c0dc40ab8e860d7c05880ab039a0254260853504be17740e6848e8bbb167417481090bba118426d84d30b2e07fc333820b07fe064c1ce85a50332168212fc29f0d6e0ad41b886f104be09d411985f10f7f0b6433844c18162078c2b940ab86be1d0c05887c3015607bc26087bf08e612fc34386b50d8e18e42f1863a8f7f07bc38e8543012a1ad43ed84db094a11a435e87bf0411130605880ab03de0a7c26087ed8f1a11ca3f3c09f037d130614f85af0e3a14cc3a08546815714d4055848f8f02123a055c109012a13a410484730b421a1c3aa85dd080e130417b80aa8f870d7c05887430f861fb40ee84a503c607bc3f383710b0d1fb63a1835f0fd30a7c2d7808e8f8713a42b987410b41023e04786b70de2096407787c28fcf053c33d82fd0b011e9e1bf834486bf02c43f3856f06be169c31f81ef0d6a136c0ff87a68fcf15bc3a1829f01620d7c2d381ef0f1a11cc3d3c58b03c61c742a6478d897e1a1c0df86ff080d1d0e2e485630c661e34084874303de07341048473097e18b436387a38bc618ba33dc6910cf6101a3a1c0b10b351c061f38701037d130609c84c0803f007c114435f8baa07342d3415b86be0d6c090815a8d2712fc363458f828e04e424244c1828e1302247c1ef03da163a1c4c1470272130a102c79d03b3009415a40b183b202c428581a5012a06e432f82590de21fac2c641d9816218d2098c3f107de0e1c213404b834a012c1c281d88097012c020802f012a06e4098813f040a1e7207ac0a901ea033a0ecc09501a206e4349803102621e8c10882b4825705443658333030a07640954385810a02a4068424d871209320d1c0310066018c03287a703460802058c7df01620fc43a183790c8502c63ef81a507e21e841f78371084e0de41c28233016218b404a81b90fd615dc2c082fd0fd217fc2a387e7059e0424247849f0cdd1fae0ed8141026a1e7415183fc8fd307740f184a50b020bf438484d908de1f9e32685ff057f08b416782be8b67027c2d9879c8bb318ec07f863c853315242a587ad0a79093614c824c81ff064c2ec40b1816203fa3f2c7a10e311f8e2c0857b0f5a16223f0c17702551f7e28486330b161d0432843af81620dee068806f819e01bc07a419986f60eba097c12f02de06640ce8068849f093c3274113891e0afa087c10f02251f7632387c50bb117ae0d681a30bd6071a34cc02f0d311f6e0ed8209021214ca2efc6870d6a177a29bc5430e1214da3ecc1db0b151f5e0f1858a8fab06e409e879c86e30fc41f78371084d17de00685f68fa7022c04d87188fa3172c0e985648f9f0fcc1fa80108f9b0e941a54145844a05141a547c3853e023c06982b5003a1e723ddc3f5061a1042089c11300d11ede1b6875a8e0b0bbc180470387ea088a360c34b07520e9418082eb0d810a263d0828b05111ac627282228d0318a416785f8808f011c3404699808e01a2340c11301a50e2e0c98554853b018414e437786ee0e2c1194627884212721a1c2eb0685188e34582b48c3f088c30dc3f309c90f6e1fa822306910d0e1778343000e003c1098670865b0f6c1964223844a088c30bc26b0c27003c00882108963003c00880070961183e19983e88c17088c1d4834c8bef055c34745c7843e0ae22d7c031006a0b2a2bec57d0f751666329841b0c85158610c85608afb109420e864a8397027c0a581e70395158617182b88a771804169863a8a3f042c2fb820881730a7c05c82ca892b0f8c154834a858f125416344f5853e1982033c0670f850d0e03387b681ff019c07f400780ce001a007c067001d0046033801080e7019c039428b80ce1c12144c0670d6103d603380f48223019c088406980ce01a2011c2b100460aca143c76f0c99068e0d681c882e705d40b9813b0345019e30b80670ede188a033c56100ce188a131c193040d09860f6869909f5019e3e6806684b3025412c406780ce15f212cc3f10eaa0d0c106c139028e0816151821480cf182c30b84f50e820964130826303c614ec38185c70c2e16bc30586270c2604241748143050e0a24338860f0c3e0a2c30d83650326019c28f81d30cfe0814168847508f6166433384a70e760ffc18e868107960832313c28b0c36187c38185c703260fbc27a841b0c4e17640e987410a3d1f360ed857c85170a2c30b45bd852216f418e47cb825a) (ReplayFast.packedGroup 6 0xbdc01f867104ae0b4c31e40dd816e013c02580dd0ed607040ed855103b616240ed80f9032601bc2b941c18b5603e410086030caa16940a781ef038218f414f84390d26041434242018eee13ac3c040f98406073c01640dd809e012c3b580f9035a0fc42f181db06c21544100814b038a079c2c480dd0b0d08060ed804b09e6076c2c4819302ce116c23b867f099d03e60e985aa816f013c3b780b7009e012c20082030f1e12940f685f90c56158c08581d3041211cc23b84bf0d0e113c35a86d70c52020407c859b049e1a4420286c70c62052c1d8862f06f219f205bc04f00961e3c25281ed0ede02dc3b582010ac5093e0c984eb00de18ba100c63101ba1e8a05bc1d30ac5018638a861109b2042c153404f8c5a012c05f840104061404127829f04be15a409883f107de0ddc21a8671017202dc18f85bb092216143658151025e076c1008061009d097e316824f053e17fc02580bf0802074c01f825f0b421d9c05c838508fa190a1c2c04b03a60a7c3b984f10a8e193c3f6867e84bf17fc01f81d3053e080c0d2838507e21dcc37383610a8e193c082867f032611dc36e844f08b604b40b3873b029602043af81c8849f012c316825f0ad213743ae876d049d137631c80bf0802080c3ba876d0c9e193426e85a10ece1e6439b84fa89bb140420081a5086616140ed81330136022c1fe425f8bfe012c01f81d30c720b4c26e864302160bf412f87650b42079c341809f018e113c25185850cde1a6226ec5ff009600fc31c82d3080214fc0e9810509ba16843b380a50ec513760e983f10dce0d8432781930de219fa248c0230f090b9637e82e5092112be18d842d047d123e2b385650aa60bf40e787c6858307bc05282c0890f026c045801288fb0b5408587650dfe1d8a21cc7730a950e1615f833d86e208ca191c1a50d0607240f3814b041211f40b242bf853e19c42f6825d05b20afa130c2d505a618da12fc1ef014a10e212bc04b020a1cec0ed8081094a1c4c064419985d61c12049c0930b8d03d60128210819f064c31d806f0b3902be08f817f04ad023e158833d07d101be0f7832f06da1b0c23984bf0d0e10141d8835d029606f2025c06f0fbe01bc057804b0802080c0cc808f0ede138c3a08550811f02542b485010dea0acc15a8585027606e40d481ab07de03d424d404b82c201bc2008203011e01bc057804b0dce033c12f85e30a061d042c3425f8dce0254200825f0caa16541f7858904c20f9c15982b50f3a03d619180f484c306e4099813502820024009425f812a123c20081930b420734361864d0a0211cc2ca84bf0b0a04cc1f385b3037d04ce09981b881eb007406940cf80de02bc02580cf01ea1624282874081eb13ac27487410ae5033e025864f09d61682057c06f00960794057862f0bc618b2057c59b02c210041018199069e13ac318876b05361512037c04b0a4214b40578401040601bc06783710a51033e03785250a2607bc1a78487069e0fc438783790a3608cc05c85230d6a0bf412f406f819e0d3c3738486809701bc07a82610c66012c2b74261834a1e8407a806f03ca0964025856883cb158c0aac76f0c5903d6037852d015f1e9428740ad8136022c264406f81ea05842008203011e03d405781a5015a0554319809500de06e20aac1a50f42178c12c862e815b03d40578401015a06943d084010c5a02540dc864d0b2a04cc2c24111875a0e6a07ac0af0a5a033e29485e30a4d02be20082030a2a066405786e7015b18cc056858a80df0e24054806f070902b60d287a1012a06e4099811101ea02b2057c1550802080c28a8199034a02bc06781b90272050c0a38533090619d42bf415581c214541a78161034a080c3d080af019e06e409c8143028e07942f580a90e32084426e84de819f145405781a50f4210041018199069e058405984a502aa064c130858502021cec0a080cf026a02a41fe4155834a1e8432d85890e7615140a08135015a004c07ac06101e902be200820303320d3c0d280950122021426f86330c620d941f8862d0afe0dfc09c833303b617e411981850b62052c0aa81ed095e08b431486d1015e080228ac5210a5a14543e485268a2b100410185270a560d941da85110286076c39d85150136022c0f684fb0992135c1998185088a19ee0a583528bef12fc37444fd800e004438c4133828613f2095c133025513f60d987ea871b13f41c6443985a210e2095c1af025506160d78184865b07dc33d412f801604ba126c1af0bed06c6177832c80ff06c403f402d8e7200b2024c049049909e61bf86a281ef0ccc07b401f84f2007a0b7c1a50e510116022816e8eef076c2c347438b1203fc2c347238a9603fc2a44713822a1c2a243c52b0a2613ac29442bd890e136c11e82bd080d123e0f7848e8de311dc36dc44f08b61b6a1e7c5e7079e0d7234cc1e30a8d17c601f81668bbb14c40f185508b57076c2a844cf83b6077429940dd8326133a059c1db0b0901fe05980dd00fd163e0f185308a8b0fc41f78421071d04460a08135098502b608880cf01a602b434c453f8a8e078c2c244fd82920e3c0128136891312fc34386910e261012224c13909110a9e253871681f306943d081b9028e04e41fe80b50a7e0a9c07c8682805700ac22444d383da162c0e1c1db094903e603f818701f100b637585528053))) (q (q (ReplayFast.packedGroup 6 0xaec3198187022601cc11940b98d6619cc24e8233017106461c08377017101ce1e0850906121eec39980730601044e18481130e6606620c3c63f0f6219b20c0c3df07b5059604c876f09c6159414f86b7056a0bb4112822307e613940d481ab0421056e04f80a50c7e1ec4354413180ce0d2a088c40d022104b6152830d05910476240823c822b045410440e3883219ca039c29507820dcc139841507ae01cc071406f85ee01ba089c41f052d03fe39e8663046503e60d287a081c709ec19540d587de197a01dc6bf0076035206ec5b503d2167a06bc3d106360ec420b40d588860c1205bc33b07d102ce135800f09f9029e09e873a8097073c07c85a68057029c02580dd0c9200ac2d381cf058218fc3d880b28057035401580d7043a029c06e86490a12012c0d280ab0ade074c05b871f08e611d434386670d6a18fc3d884f5056a0b8c04d808b07fe0e24261839d0e41037606a80a70056035c10e80dd0b16050c36040dd87c60cc40cc8660815708741c1813f06921d1c1ef80aa81af029c32840d5814e18ca05bc0a709a502ce0f787650e3e0bdc23982c9097e1f9a055c3330fa501c61bf8018809b008c158821b0c2d006610e824b048e01c4026801b00321d1a053c0a70056100437940a780561a9c015829b0c9e02cc25280a70a7e00ac025870b08e61a1c38885950c99029e015804b03a6037c2b440a18d4e18b2037c2910a3d01b62f18232809f150c29a81d10a9100ae027802b0b4e18cc03682bb0f62012c0f781cf00de11cc38f86d50c921dcc2a6406f809e00ac2d381ef00da012c0e7878c80db013c01585a703de012c0e7863f0b1617dc239807b041100ae02780ab00561004101813f034a06e4095863300b7026c04584c2805706ec027856f00de129405b80a10b1602c414f82bb009e07b4302804b007e074c31085070bde041436a847308ea11dc23d81830d0e199c2278407080a075c0ea82f701b2035c06d8181072a00ac16a82c90606027c24b84990182115c02d80e3051e0644036402b820a074c3b180c90056029c07280e3032201b422383ff04da115a050c0b7009e01bc25286050ade02ac31f858b0162162c02582d303da00fc0e985070bde041436a876308e611dc04f80a103061a1c227845b080a1d2c06481a50102075c0ea80d503020e5434f80010236047408f84c30af20594112865b06c21cfa05bc04f0c6502ae027865080f70414058406f8fb2013e200820300de04c402740618136022c268404f80de02dc027804b017e10041018061094a07b403d80f901560a7c3bc823306da0cbc331842706d6160c38f84730912154c2cb803f08f902ae07c8401040608c424780ab025901ee0308401040601ec19e829f0b5e10d433885ed016a0b6416f85bb004608443a4860e80f7033c06e4061817e1004101807b00c20cf43bc406180f61004101823100c202ae1b6832f0cc60d6c0ad842707aa179a030c0cf017e018433c81a301f21e4435a84db08d21ba43c04061819e01840f781f303e2154c2cb859309ce16742cf85a3007e042c089407b8802080c0558371053e16bc0d68233041610d433885ed00f60b641fd85bb00460fa41998210815710041018231015606b41b6832f0cc60d6c21383d5077a1abc11183fb0ced033e13081c10bf902ae055810b0382033c07f81868383098416885fa819f02ac067818787e207741bc8298819f038406740ab8bfa02ac13081dd020a033c07f412d83da068c38f876508e60bf425f859d0d8e18ea06ec1ed01ba15742b3856508c2177206ec1ed046204b41b6832f06b60ec406e81d303da1cbc38f84730d0e1c243c48536825b074c0f6818702161c7c3b2847705fa113c31d85fb0dae0d9c01f80810ec61cec04f812d0645061e0e985fd0c6e19143ee83670e5e069401f81d303da041436a876303fe027c15e86830646072410c8187025a1a540ae41a38bfa18dc2cf81d10c8904ce1fd822282270bf4116836705ca12bc259828d05260ee206ec10501ba08242398687080903fe06e820908e611d423b847b0cce113c253871b0f261a1c202840705d2177c35a83ff063a18ec2fd839107760bea06ec20303a61f442ae84610acd033e0f381ad019e1e4c06e855d0aca15ac17e822d0eb21d8206ec5f303ce1a0c0ed868d013e161c2c0803f018e0bf411681130895033e10181d30fa2071c2ae85670ad60bf4116809f058a1d82037c04f0ede02dc027804b01ba129409980f903da01bc2a9876b0ada03fc2b5836d065e122423980ce81ff07b427d84db03fe033e2a8870b0b1d01be07c81ed019e0db4197862700de169424484730e161cc2037c0f90326081c23b847908b611ac07f806f0b2d03fe0c9832f06da00fc1b481a30af1033e07c81ed04661dac07f85a30caa064c3618473097e1af4374809f086a033a07fc0f901fe08cc07c85a50c06053c0e8832d0e0e1762099c0dd009e1dac09941a382ce04b40a583ce826712940f680b7009e100410183f1034a068c2f18361038215ac2b68551076a13ec0a1813309ae026c0458445090a0ccc33d81848383013c2f1823307e20d8420082030346069425281ed016e012c0e9874303c6050c09987230136022c36a83fd08ee0ccc22d8185029607043008655007e064c0b341c183da012c0e986d508e61a1c07f84070c06) (ReplayFast.packedGroup 6 0x3942d180ed0ba214a40e7802b0cb2195c06885b90c5e07a430c85e90e3e11cc23a84bf0306199c3bf81d503ae18ec058865503c6028c2a440bd85420ab405e40e58cae039432286cd0e9e03c2072c28701c903c632c802b0ba1039607285d101db077c2c340e58ad60fbc072858702861932075c477041d039632b81a5037203942a480810056196428184190caa0ba407585290cfe074c317847508ee022c333844f07fe114c326839d04421802075c1a5037202543174045835e0544022828881cb026431740dd87ea0fcc25840d18ad614a4061c79b000103061bf874680cf019c39040bd87c60a8c09882148177053c1b28354803b08940a3846f069500163ce82b5000a007205cc21f0436184a05bc3e30672013205ac26b0022001c0078211042a0ac2059c3b7029a0d5a01ec03d032a059a057c3a9074a1172053c3670be101ce02f80730a2d01f61bc830a80df01bc2e74077866619aa039c6eb0e72155a037c7c90ba501a61fc8132803f06ac0d484bc803b007400f405f89da172412c85ce809310bc23481bd03aa052c3f0404787660d4201bc02b0c690086010808b097a04d42bb402581be1e7200fc0bd01a1006e0f486c6801b026400d82b9034a1e8404c81b90036003409c833f01ea0a8c024400d813206940dc802503c607743d0801b0d6e011c00f822904ba09c402f807701d60524037800d006e03cc05d81fb021d011e3eb8099034a06e401281e301be052410d81a50f4202640dc800d006e048405b81fd0516072414f80470175012615b861b0e060fa200dc1a505e60bb402483e101660a8c14f83e301de078c0ee82f10132006c3eb873b07de00dc09181390832044200dc0690b16029c0d2873b07de0fc400d81470832034c1d6868f00e60f140ac817a80e70e3414e815c80d306943f2404983c60bcc17681a5013201a40398005001a003c03c81b9029202bc11480df009101ce0d2855b07e60fa419c807303b21cea039c1a50f42085a034c1e305e60bb40d2861b0ab5012604c82b501da078c17982ed05e207840d280b7040a00943d0807d04220524007869f02a60fcc05a806907d208d4039804908520e6420840b78f9e049a057c099064901fe3628139028e084a03ec06300fe084203cc3f30b6d01de04c80f901de1bd4159407587ea0b82039c30f05be09a405b406f8f421a7c0e4812104b5017e0d280f100fa078c0e381c90f420a2c090814902d605b403b4051873612d419c8490806f048409281c480530c2414f82c90b5e1d143b98029006e0d0c1f986bb0822017c07d818b00d100de184829f0592110419380f300e900a618483f7034e1aec20883e903f20e641ac83c6800300040148051030e15a40d281430e76026c0458485066603dc3e7867707d2019c1568720800300a40c3858f005201cc252855303d2000403c8564800300a42b480af00a2000403984a50052061c071856d0172159c060853105d213842ac855f034a050c0dc86a70bc602042ae823305aa19c401b806e8183078c0c340b9883603fc3a240af805202bc2b440b1883202e2057c073094a00a42a981e900a2000415d85590abe02fc071856d015e159c085820908e611d40b284bf0306199c29881d503ae028e06d80a2815f106c07f82cc81470ba41ff81bd07420e7c057407b874a0d1a014c00100a2061c05f8029014610cc03d876f0136022c24d40a381be0a7c1f783f10b5e0ddc08b8670805301440008187005201cc25280b10916078c3a780df019e17cc05180c103d20824239847b097e060c25386e903ae150c31e85fb01ca1b62060c76f0b41028e2cf80dd087618da014c00100a210040c38073094a02c43a7848b03c6037c014403b85d21b62014c3ef019e17cc3b785990b4207a4014820908e611dc23d84bf0306113c25386e9014606f40eb81d501921c5c2a1863d0bf605fc06d803a816302fc041c0df03220fc2039c1db030d01460c3856300a20204039807b82761cea03cc6e90cca1b52039c59b0ac600040c384010916076c06f8631094a078c2fc81e90a820fbc08286d50d3611ec14882d505d21702028c5630002061c0ed84a503c601442a04037820a079c0f58683013e030c226844f08aa199c23b803680a3041424586310bb613dc304874f01be18ac2fc82d505d21b6425584a103fe11643338103006f063c10740018ade061c01b818700f601cc2b781870162169c101820908e611d425f818308aa199c06086490852067c02885ef0a0e076c25281d703aa01e40f1854d05d2020c1ff81bd0726047c0bf800080a304ec0ed84a503aa05dc0f1854d05d203a41ff8051073a05f2060c20908e612fc2d3815b037e169a058c5a70332061a039c0730ade061c01bc633034a04ec0f181b90a9a020404d808b020a130c0a886ab0d961eac04f81e7025e00dc08a80c080e7061c03985a70c7e029405881050332057a039c56f00e6061a055c223069501ce2d380730cb61944319813b0a1202c408281710c9206b430280ab07060f9435641ad85d2041416a86d9095607fc38e819983d2070a0b8c15b0612104c0afc20908e612fc0df40738c6601cc328819f02760dac1d3837d069a0f64305844907ba08741e1815f02e20a120c3c5510b161dbc2c241178812103c36581a50fa60ca2089c3ef0b1501d603a811680e7)) (q (ReplayFast.packedGroup 6 0x4160ae83ee817302e4079402f854600ba06ac08b013600a204cc73b0b51020e04c852f020a020a04cc0530ca5020e0f1854e80db045c07d810e80830f9c0d58008804b1b7c01280410c6a080c39d809b0116002c0958652804b0094020c6ed0bad0096012852f0096010431a85a90cbe020c32084c100c707a421d40418c6a009429780410a9e02640f085d702160594036404181aa00942978105020e175c0ae865e804b18d40ad8095019a010409e80250cbd010602083f10cbd0106020813b0cbd01060ad8095037203341af81a9092616b4020873b01e6059c32f83ef070e05dc031817282cf0acc00280d302da1eba0adc76f0cbd055e1da84ad05860f340e5835682a707a40e686e304c5048e09182da82a3059c03087b480a7031431a4015802a09bc029414f88f60bdc2538318827f00ac0c980010b19015602a842a8207015422b40dd80aa123202cc055087d015e09f86a480ab18240a885f50c42037412a825304a2016402b805502ea183411882cf02fa14740ab83ed02a605ec2af814f0e4e03ec0ad810282f705ec310415782fa147406e81510bea05d430682cf0c42055c2af814f022e18520bec0dd02a217d40ba860d059e1884140827f04fa02541f883610df6158418a4177812a0014102873a82eb05442fa862101ba05dc16a817482ef188414f81510bea037413f827d02ee02541f886b7056a0d84171821904721caa0bbc6210a3a05dc2af817b82ae0fc20bbc62102a217d401f876902a217d4310827f04fa08fc0a983ee82eb1474062861482a31854353862081bb05440ba4079853e01e407d80dc82a318840ae815902a105d61f786208223044407d8344824f048c14f812701720ad20adc2d502b502ce1b280b2818702fc06141738626109a0b8c31305e90186175806082db0c84030416b863e01820b3c2ef00c10596178806082bf1084030415d884a01820acc41b00c1054e0a9806105020a0c240847f0d0e128c20181590e2d056e01f827f04fa146411d861d04320f540a441598216189420e85c482af0e0430a41538c42106c21281518c4a00ac2e2414f850209fc13e803f06ce1be411f404983ee0122080c39d025d03ae091868a80c30184324406d819a0aca013c06d004d0376392822280c301842928643018a18aa067c1cd04c50186315864300c2192c01581970b990186030813280ff01fc04580dc80c31bdc2e680bf0186159c0e980e30f8a191c1b2806101f201c42fe80cf02ae00fc00686db0be603aa030c29f0d4e03cc3388101061a0fbc0d2840907d21ac419980610569040614f867100121a2c18681ab0c3e0ad2061c161018503f609481c481eb1b94216851880c719c436680f50dee03f415f831100c60b6404a86b681eb0fc41bb8434817b0a7c1f44003800602f205cc003017103b600180f481cb000c24840dd80060542068c0030441033600186f4818f000c3e940c580060962051c00307f90196001878480c7000c3be405d80061d5201ec0030e3100d600182168067000c13240318006099a017c003042900a6001825a804f1b4c1f7401381f6045c1a4400b8006085426f802b04b608441328785056a07d417a84930006096c13282670e9e0c02004c2c70595000e00985090016000c00480270702126a013c00b0012000c0138013006600bc0ba819b0905009e00980c501c9004e001800b00120174284801308e200d401780310d3a01c424d40138012002c0018027002600a402e803d0976142424280a300c613240e8815280c700bc018869c804f000c0058009004e031c25e40298052142400580030012004c3c384190056124a014c05d0006002c004803d0976142406e84d1004e12f420e84930f5a00a201ec035006210d2013c00b0006002406e84d105221214068805d014600d401881cd0326018c107847708f2116c235838b07a60e44014814f031a00f401382cf086a12ea013c063041e11ec253800b0006002406e84d1006a13bc01385bd05ce1afc17b86710e9a12ea031c00b0006002406e84d1005e00c40808109021612a406684c880bb0194031805d0d4100a628080ed005101fe03f802880f301e40144157869e068a027c34f009d054e24e802882a30834014414d849a00a20a4c6af0051051e113802882771db401441398b2a00a2099c5e3005104c60c48028825f179c0144127866a00a2092c1570051048e117802882430cdc014411f869e0e3a08bc36d005104561ba802882230dbc014410f86ba00a2081c35b005103fe1a7833a81f70cbc01440f9869e08d2079c34f046503c6331802881db142401a80330f6d0396032805d006600bc0b940dd8a12002c001800901ca037425e40e58d9a142206ec02b0e9e124a063c00b000600240ef8482818b002c0018009018a031c25e802b0a1503461b0803500660d9c281875b0a01031e2458508818b14241c38033005e0682052c14306621f32051c4e9000605bc3d040518a5615b431e82490b4900ee084803a80531ddc28186570c5e00a412c864c805316e407685d10c5e00ac32c865701ca168c0f485030a5203440e785870146191420d80290c761ba4052846308ce12fc236845108e6075413181770caa1acc300853b007e031c0628101020a020418381b10a9212c406e82f1077e0e8c0284029883602c401440a38b0e) (q (ReplayFast.packedGroup 6 0x23c01d809880bb00ac006852f0c82018c3cf403f811e03b201bc0370b9100661f0803f0a9e00942be852f0c6a15c433f847708b6194c049813300ba0ac400c815080bb15f401285710326074c1f083df02ba01a410e82250b7e181c0a980a70f3e052c39d8185055e019201fc15d0056172401f80538266026201fc15d00560f840298557007e0e5c02e845d07560b74158834107e1017613b827b0561014e3b78098807f02641b283b50056034c1ef809306961e9c066821900d203cc2e184a500ba00fc04584bd01aa1cd42c8818500a6052c04185ca81ab00fc1b28161076a0f7c39c81850296014c3e880838ce20bdc38684d7088a0d4a029c2d300a50036041800c819b051400640038006003203bc077001901ee03d800c819319ac00640bb81ee0032052c3a50019023e09a800c80d70674006406783c6003202cc1e90d7100ee033800c8033029400640058a2e0014295837900561dc429740058192148428b81090326083c23a8667001a0ba41ff839d08f6129c23c846b08ee116c015852f002e006401d851b000a09e201dc237059e0a441b485550a460c641d882f70ce203cc02c401987d60dfc1c080f10a36143c07982cf0522064c291820f029e19c200bc517005614bc05d8517002e132c253803b0a360fc41bf8526802f145c015852f01c2003429383ef00321e6c27c83f10a26050c00b81a50e76026c00180ad019a023a00cc2e907fe149c084806b03ce0064064c76f0a1d00661ce802b0a5e05840c985bd041e146c239847908f604441bf87a7003212b423584a706ca0f7c11580d707960d42035c02b0a5e1c7423a847b0cce129c03580bb8a56038c293406b85d20ffc1ce802b0a5e00ec006851b0a4e09e400286ce802b041c2288437094e032407480e7062e0c74035801504de0b5c05d40d1802e0032065c65d005601ba04cc6530056173a049c143001901f61d4800c80db00140064035824200d202ac141001901060ef800c80731294019c1db001900a616a81d30216032a00bc1df005200cc002802b02e6153c0e1802b0792005c29780c50ef5005e01580250ae20b8c0e9865300fa00c41578098800b00cc01580290832076c252804103c600140e980170a961dec0ed84a505c600c42d2873b055e0aac0498486806307a43d986e308ea04bc33387b8802f064c0e9810b017e0b8c2f0847508ee11ec22a866708b6129c1ff86e5073a0e841cf843100da179427f8547002e16840678153053e04540758123024d005e39d83f10102026c045836101d2039c01880db01b2046c02a8017007205a2002c1e3008200a401981db094a10641718005018a14ac05485130e7602b4155807f019b03dc3e740a983d2054c08080a8800b00ac3bd84a50a4e151c04a82450e7606e413a82a90b4205c40e681e902a61ecc16c813908e6001425f8700818316842ff81e902f102be000850e808300a40198041015e143c0628568815f0004025873b0136022c15782ab090a15a4049c07f07ea019a020c0290066030c0f187a501be031409d8095048a03cc066827502ee05c418686708067077c01985570ede173a019c1df00de0f240b9805f0a2e00a417185cf01ba010416c82ed0a72041c057839d0f2e170c04980c106fe022c3568333006502be02f851700de04bc03685c301e603d4338822d0b9501060ef80dd015e04bc036804103c61cec0b880f701a901b6060808b01a101062c8805f0a2e170c07981d10b96010430f806c81bb0a840578494819f02cc2d04029828604d40a081e3036e06cc01482a3019e05c413a82b4819f00a4151826905ba033a069c05f0a2d033e1f480ff02721e72065c1930b7902ce08581cf00c618e2014c029006605c2036c29f0c4501660368163025d011e17c82ff045a0d8c1488047071606341d9874d021a10b4377404786c612dc25c84ad08fe011c08180b30dde016205dc43d01b902a61ff8669019d024e10f868880ff06bc307400d8b0a034c089858b0196107403f85330aee02a42a880930b120034025813f020a042c2b986a70af60da401f87cb03ba15d40a981e9025e0e743a9407f81a6044c2c580cb083a15dc0548551017e15fc0498589001a0414085857305d219fc239847b095a129c372857b0b0a01c411580bb00fd032e0898105012605cc3968113020a024c0b980d305d2041c2c2857f0b16044c0498589020a034c353857b02661b9434b80ca801b044c0498105021e05cc2bf800d0b0a044c0498589021e15dc08280d3015215442f0847b094e042c2c586e501dd003600682e90a65043e0f0858b0afe044c0498589020a034c29982e9020e043c2bd82d505221b943cb8585093e128c1ce868708fe032c09d81170292154410c83690481032e089858b083a16340498589020a032c07987070e19043e2c583f106fe1612082c58b020a162c2bb802b016a1632069c0d30afd03be353857a81a7162c28880c50b09024e049858a8197108c20e87e30b1902a62c5802b01861632049c41908461634015857680a70d8c11681570239010e31a8053034a02541d7873b021e02a4095809301a6010c3de4093834a014c1f78095075e1cec08780a90256080c37080cb092603b4049813701de0462095c1770b1a0f840a081350079043e0d2837a816b05641f74031806200cc01481710169) (ReplayFast.packedGroup 6 0x10c66000400580410baa001400a800d012606e402d809b000602ec00480068017004c0084005802e0b8c0d2804b035206ac00581a707ca129400085a703d20014007871f08ea199c1ff839d019a1942002c001002e06a40d5800b001e0f9403080050ca1005e0d481ab0016003c1f38022802b0004328400980120054180400987ea002200ac3f30011004e00087de800b003c066807d014a0012008c0010a59003e0008632801b000401585d48013000432f40078352183a002c011000d00061f78001000a010401b40058012000420e84190c62003c0028521000200342b1878b0a820ba401480a10bf1003e000852101861722004c00f0012000405f8091010a05bc00980570082034c01580250b360a24035804509bd004e00780bf000201040698015083218c42cd8009010a02440468001001a137c04780130d4e051c013868109ee176c2a085630bf218a41748291045a131c18a83a1008d005601580430b51003e01c800f00021484007804101a6005c0008419002a0024006808d010a137c047854105d218c40aa8563015218b200bc02b000218d200ac00f001200040488520801f002400b8015012e06ec000800e802f06ec00480010112003e31680bf0002003404980410066172401b87a9094a030c00780ae802b02fc004800100ce0272004c0410012004e000862c801300240028001012600cc39d81b9094a04cc1f280c90c62054c2cd400f82c200642cd854105d200c2004c00103c900162e48001801a0004020806700de034c29c80050012170c3cb85cf073a024c0dc801d003d002600080410d4e173a002c0010082003c2e1809b036e003400283ef00da0022007c0010082026c04584bd036e06d4033853901a601bc002800d0f2e173c1ce83330006186c016800e8013173c0018660800b0104000800d00de0f240b983ee80030034101802b000200942b8803300ce12942a782e9000a16a4021852f0012023c3298077019605cc01486cf0c0d0026000802b00661294033854f000a16a40d2800d00121cec1f7802f01a20392004c09b0116028a002c00d05d200ac0128571039a194c049803080030fbc00081a90356002c04d800d00da1d5a000c00d07de01b40008095007a021c01f82b88003003403382030002030c3cd850d000a149a000c00d07de01b420c8009005a0004009829f0035004e009800d006a00bc39d809b0006005429382d10c71005610183ef002600d4017873b0136000c040800d002a005c2864015883200842b4864f03a600342f085e50a7e11d423d8667002a0e7c1ff402f80aa023c0174035801200b400683ef00da1064000801b87d20fcc00d4021801a0ba429f401b809a0fc41588223023d004e0048033001a0fbc0368001002600b414f86b70b760fa434583f30171004e00c80af07de10640048001001a03e40108071003202bc2528203001a004c00d82e901260324018800500a200a42cb401b80361292007c0930155001e0078007001500b61fa867680370064057801b00261ecc2d0401b88e612fc00d85a0801300241f74019840613e401640138a7a013c286400987be0004006806d0026022c04a80c7003216ec00480fd07e2103c338824301e500261f1800901e602dc186812d08be01d200cc3df001a01b400980c702520ccc04a8018804312942d080cf02a614aa00cc00d0d9200cc25280cf0a4d004e1f182b2800300040d281390026006402a808f005e06dc1024019834a00f439d809b011600d40058125029a071405e840b07dd004e049801280030034000806d07dd000601c804900020f9c0724001809200840008095018a1adc01e801902ed0006024800d0076000402a802f01c90006000801381f6004a024c03b001a06a40478121007a004c000c5270096000402480530b41004e009811700f6088c0c0867680a70ba401880b28093012c00080b1053e1adc2dd80eb043201e4060864e8077003401d81a9011e019c29a803d0a1a042c0258001009200cc25280630a8602c414f85bb0a9603ac10c80790181012600680670352023c01e850d02161adc019854300c6129201ec095037100ee01d803d012a02b201ec75700761e5403381b9010e0154254403b8042039406183e3053e08c409881170a7d008607283e707c200bc06385c6801b02d4006401980aa00ba006c3ef0072057c0ae80cb001a00840158635012a019c045809b0032124c01d81a907d20ccc04c4021801a057402f80210b221d440d2815f02ba032c01b80190116026c01d803d00fe0262010c15d0bae00340af80cb0376016403980370116026c01084bd03520264199804909b613ec099400d82ba01940ae805302be032c02e805f03720f9c00685c880a701a40af815d019600ac01285710f3e054c029406982ba01a202ec15d00ba01a639d80658126026202ec15d00e600ac3cf81cd004a15c2016c02d0a25003639d82b302d60b8c0ae805d0ce20b2404f800d07fe02641ce86a701e604ba006c15d098a133425f81ff001a175c35e8590801b00ac006820903d21e7a02ec15d0e7601742eb80d30b9616440fb86e908c6119433384d507fe13ec080809880770f9c01d8065005e01540dc406587ce023c0dc403b85420f9c0ae80c7055a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2374563 : (runProg 5 (evenMask 217) (s2374563,get4 s2374563 0) p2374563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h22 h58 h60 h62 h64 h90 h92 h94 h108 h122 h123
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u50 := (R u62 (R u58 (R u57 Z2951 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2952 57) 58) 62)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2374563 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1603,Z3211,Z4109⟩,⟨Z440,(R u37 (R u7 Z1973 7) 37),Z3652,Z440⟩,⟨Z758,Z2392,(R Z3928 u50 50),Z758⟩,⟨(R u7 Z1145 7),Z2688,(R Z4009 u22 22),(R u7 Z1145 7)⟩⟩,⟨⟨(R u65 Z69 65),Z1754,Z3307,(R Z4126 u60 60)⟩,⟨Z497,(R u121 Z2096 121),Z3759,Z497⟩,⟨(R u65 Z840 65),Z2465,(R Z3951 u42 42),(R u65 Z840 65)⟩,⟨Z1226,(R u62 Z2767 62),(R Z4044 u50 50),Z1226⟩⟩,⟨⟨Z181,Z1844,Z3386,Z4146⟩,⟨Z567,(R (R Z2193 u41 41) u59 59),Z3861,Z567⟩,⟨(R u90 Z907 90),Z2579,(R Z3971 u42 42),(R u90 Z907 90)⟩,⟨(R (R Z1365 u25 25) u59 59),Z2837,Z4066,(R (R Z1365 u25 25) u59 59)⟩⟩,⟨⟨(R u71 Z321 71),(R u101 Z1895 101),Z3572,(R u71 Z321 71)⟩,⟨Z652,Z2325,Z3899,Z652⟩,⟨Z970,Z2647,Z3989,Z970⟩,⟨(R u94 (R u90 Z1538 90) 94),(R u121 Z2940 121),Z4088,(R u94 (R u90 Z1538 90) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1629 u30 30) u64 64),Z3240,(R Z4114 u42 42)⟩,⟨(R u90 Z472 90),(R u101 (R u71 Z1999 71) 101),Z3663,(R u90 Z472 90)⟩,⟨Z774,Z2414,(R Z3934 u60 60),Z774⟩,⟨(R u71 Z1174 71),Z2692,(R Z4013 u22 22),(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1761,(R Z3316 u126 126),(R Z4132 u42 42)⟩,⟨Z522,Z2148,Z3763,Z522⟩,⟨(R u65 Z853 65),(R Z2484 u108 108),Z3955,(R u65 Z853 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z2798,Z4049,(R u121 (R u90 Z1270 90) 121)⟩⟩,⟨⟨Z186,(R Z1866 u108 108),Z3427,(R Z4150 u60 60)⟩,⟨Z572,(R (R Z2219 u108 108) u123 123),Z3875,Z572⟩,⟨Z913,(R Z2591 u122 122),Z3975,Z913⟩,⟨(R (R Z1391 u92 92) u123 123),Z2859,(R Z4070 u42 42),(R (R Z1391 u92 92) u123 123)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 Z1901 101),Z3579,(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z678 u30 30),(R u62 Z2345 62),Z3906,(R Z678 u30 30)⟩,⟨Z996,Z2666,(R Z3993 u50 50),Z996⟩,⟨Z1554,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4093,Z1554⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u101 (R u65 Z1692 65) 101),(R Z3258 u123 123),Z4118⟩,⟨(R u90 Z480 90),Z2028,Z3719,(R u90 Z480 90)⟩,⟨Z791,Z2432,(R Z3941 u22 22),Z791⟩,⟨Z1199,(R u37 Z2703 37),Z4035,Z1199⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1813,Z3331,(R Z4136 u42 42)⟩,⟨Z529,(R (R Z2164 u108 108) u122 122),Z3789,Z529⟩,⟨(R u90 Z892 90),(R u121 Z2519 121),Z3960,(R u90 Z892 90)⟩,⟨(R u121 Z1277 121),Z2806,(R Z4056 u42 42),(R u121 Z1277 121)⟩⟩,⟨⟨Z247,(R u37 Z1873 37),Z3437,(R (R Z4155 u50 50) u60 60)⟩,⟨(R (R Z596 u92 92) u108 108),Z2230,Z3881,(R (R Z596 u92 92) u108 108)⟩,⟨Z945,(R (R Z2615 u49 49) u59 59),(R Z3980 u22 22),Z945⟩,⟨Z1402,(R Z2884 u64 64),Z4074,Z1402⟩⟩,⟨⟨(R u71 Z367 71),(R u101 Z1932 101),Z3613,(R u71 Z367 71)⟩,⟨Z700,Z2368,Z3914,Z700⟩,⟨Z1019,Z2678,Z3998,Z1019⟩,⟨Z1562,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),(R Z4098 u60 60),Z1562⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1712,Z3295,Z4122⟩,⟨(R u90 Z485 90),Z2056,Z3754,(R u90 Z485 90)⟩,⟨Z808,(R Z2459 u64 64),Z3947,Z808⟩,⟨Z1209,(R u101 Z2738 101),Z4040,Z1209⟩⟩,⟨⟨Z155,Z1839,Z3339,(R Z4141 u50 50)⟩,⟨Z540,(R (R Z2169 u108 108) u122 122),Z3828,Z540⟩,⟨(R u90 Z899 90),(R u121 Z2532 121),Z3965,(R u90 Z899 90)⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),Z2817,Z4060,(R (R (R u90 Z1338 90) u92 92) u122 122)⟩⟩,⟨⟨(R u7 Z316 7),(R u101 Z1889 101),Z3458,Z4161⟩,⟨Z605,(R u101 Z2304 101),Z3885,Z605⟩,⟨Z961,Z2632,Z3985,Z961⟩,⟨(R u94 Z1475 94),Z2907,Z4080,(R u94 Z1475 94)⟩⟩,⟨⟨(R u1 Z392 1),(R u101 Z1938 101),Z3617,(R u1 Z392 1)⟩,⟨(R u71 Z745 71),Z2383,(R Z3922 u42 42),(R u71 Z745 71)⟩,⟨(R (R Z1046 u5 5) u22 22),Z2684,(R Z4004 u22 22),(R (R Z1046 u5 5) u22 22)⟩,⟨Z1594,(R u121 Z3149 121),(R Z4105 u42 42),Z1594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1606,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4110⟩,⟨Z451,(R u37 (R u7 Z1974 7) 37),Z3654,Z451⟩,⟨Z764,Z2404,Z3930,Z764⟩,⟨(R u71 Z1163 71),Z2689,(R Z4010 u22 22),(R u71 Z1163 71)⟩⟩,⟨⟨(R u65 Z70 65),Z1755,Z3308,(R Z4127 u60 60)⟩,⟨Z499,(R u121 Z2100 121),Z3760,Z499⟩,⟨(R u65 Z843 65),Z2477,Z3952,(R u65 Z843 65)⟩,⟨Z1232,Z2783,Z4045,Z1232⟩⟩,⟨⟨Z182,Z1847,Z3390,(R Z4147 u50 50)⟩,⟨Z569,(R (R Z2194 u41 41) u59 59),Z3868,Z569⟩,⟨(R u90 Z908 90),Z2583,Z3972,(R u90 Z908 90)⟩,⟨(R Z1366 u59 59),Z2841,Z4067,(R Z1366 u59 59)⟩⟩,⟨⟨(R u71 Z327 71),(R u101 Z1896 101),Z3574,(R u71 Z327 71)⟩,⟨Z657,Z2329,Z3900,Z657⟩,⟨Z992,Z2653,(R Z3990 u42 42),Z992⟩,⟨(R u94 (R u90 Z1543 90) 94),(R u121 Z2942 121),Z4090,(R u94 (R u90 Z1543 90) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1630 u30 30) u64 64),Z3241,(R Z4115 u42 42)⟩,⟨(R u90 Z476 90),(R u101 (R u71 Z2000 71) 101),Z3665,(R u90 Z476 90)⟩,⟨Z777,Z2415,Z3938,Z777⟩,⟨(R u71 Z1175 71),Z2693,(R (R Z4014 u22 22) u60 60),(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1765,Z3321,(R Z4133 u42 42)⟩,⟨Z523,Z2150,Z3764,Z523⟩,⟨Z859,Z2485,Z3956,Z859⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z2800 u126 126),Z4050,(R u121 (R u90 Z1271 90) 121)⟩⟩,⟨⟨Z187,(R Z1868 u108 108),Z3432,Z4152⟩,⟨Z577,(R (R Z2220 u108 108) u123 123),Z3878,Z577⟩,⟨Z917,(R Z2592 u122 122),Z3976,Z917⟩,⟨(R (R Z1392 u92 92) u123 123),Z2862,Z4071,(R (R Z1392 u92 92) u123 123)⟩⟩,⟨⟨(R u7 Z335 7),(R u101 (R Z1904 u69 69) 101),Z3589,(R u7 Z335 7)⟩,⟨(R u94 Z681 94),Z2356,Z3908,(R u94 Z681 94)⟩,⟨Z997,Z2674,Z3994,Z997⟩,⟨Z1556,(R (R (R Z3099 u108 108) u122 122) u123 123),Z4094,Z1556⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u101 (R u65 Z1698 65) 101),(R Z3260 u123 123),Z4119⟩,⟨Z481,Z2029,Z3722,Z481⟩,⟨Z795,Z2435,Z3943,Z795⟩,⟨Z1200,(R u37 Z2710 37),Z4036,Z1200⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1814,Z3333,(R (R Z4137 u42 42) u60 60)⟩,⟨Z531,(R (R Z2166 u108 108) u122 122),Z3791,Z531⟩,⟨Z894,(R u121 Z2523 121),(R Z3961 u22 22),Z894⟩,⟨(R u94 (R u90 Z1319 90) 94),Z2807,Z4057,(R u94 (R u90 Z1319 90) 94)⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),(R u37 Z1879 37),Z3439,(R Z4157 u50 50)⟩,⟨(R (R Z598 u92 92) u108 108),Z2232,Z3882,(R (R Z598 u92 92) u108 108)⟩,⟨Z948,(R (R Z2616 u49 49) u59 59),Z3982,Z948⟩,⟨Z1411,(R Z2885 u64 64),Z4075,Z1411⟩⟩,⟨⟨(R u71 Z368 71),(R u101 Z1934 101),Z3614,(R u71 Z368 71)⟩,⟨(R u71 Z736 71),Z2373,Z3916,(R u71 Z736 71)⟩,⟨(R Z1020 u92 92),Z2680,(R Z4000 u22 22),(R Z1020 u92 92)⟩,⟨Z1563,(R u121 Z3142 121),Z4102,Z1563⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1749,Z3296,Z4123⟩,⟨(R u90 Z486 90),Z2059,Z3756,(R u90 Z486 90)⟩,⟨Z811,(R Z2460 u64 64),Z3948,Z811⟩,⟨Z1219,Z2748,(R Z4041 u42 42),Z1219⟩⟩,⟨⟨Z159,Z1840,Z3341,Z4142⟩,⟨Z541,Z2170,Z3829,Z541⟩,⟨(R u90 Z901 90),Z2537,Z3967,(R u90 Z901 90)⟩,⟨Z1341,Z2824,Z4061,Z1341⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 Z1890 101),Z3510,(R Z4162 u60 60)⟩,⟨Z609,(R u101 Z2307 101),Z3886,Z609⟩,⟨Z964,(R Z2641 u123 123),Z3986,Z964⟩,⟨(R u94 (R u90 Z1531 90) 94),Z2910,(R Z4085 u42 42),(R u94 (R u90 Z1531 90) 94)⟩⟩,⟨⟨(R u65 Z415 65),(R u101 Z1939 101),Z3618,(R u65 Z415 65)⟩,⟨(R u71 Z748 71),Z2385,Z3924,(R u71 Z748 71)⟩,⟨(R Z1070 u69 69),Z2685,(R Z4005 u22 22),(R Z1070 u69 69)⟩,⟨Z1597,(R u121 Z3150 121),Z4106,Z1597⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1627 u30 30),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4111 u60 60)⟩,⟨(R u90 Z469 90),(R u101 (R u71 Z1988 71) 101),Z3656,(R u90 Z469 90)⟩,⟨Z770,Z2408,Z3932,Z770⟩,⟨(R u71 Z1169 71),Z2690,(R (R Z4011 u22 22) u50 50),(R u71 Z1169 71)⟩⟩,⟨⟨(R u65 Z71 65),Z1758,Z3309,Z4130⟩,⟨Z503,(R u121 Z2102 121),Z3761,Z503⟩,⟨(R u65 Z845 65),Z2481,Z3953,(R u65 Z845 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z2786,Z4046,(R u121 (R u90 Z1265 90) 121)⟩⟩,⟨⟨Z184,Z1860,Z3397,Z4148⟩,⟨Z570,(R Z2195 u59 59),Z3873,Z570⟩,⟨Z909,(R Z2588 u122 122),Z3973,Z909⟩,⟨(R (R Z1389 u92 92) u123 123),Z2843,Z4068,(R (R Z1389 u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z328 71),(R u101 Z1898 101),Z3575,(R u71 Z328 71)⟩,⟨Z659,(R u62 Z2332 62),(R Z3902 u22 22),Z659⟩,⟨Z994,Z2654,Z3991,Z994⟩,⟨(R (R u94 Z1550 94) u126 126),(R u121 Z2943 121),(R Z4091 u50 50),(R (R u94 Z1550 94) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1631 u64 64),Z3246,Z4116⟩,⟨(R u90 Z478 90),Z2022,Z3670,(R u90 Z478 90)⟩,⟨Z778,Z2420,Z3939,Z778⟩,⟨Z1189,Z2695,(R Z4016 u22 22),Z1189⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1773,Z3325,(R (R Z4134 u42 42) u50 50)⟩,⟨Z525,Z2152,Z3784,Z525⟩,⟨Z864,(R Z2487 u108 108),(R Z3957 u60 60),Z864⟩,⟨(R u121 Z1274 121),(R Z2801 u126 126),Z4053,(R u121 Z1274 121)⟩⟩,⟨⟨Z188,(R Z1869 u108 108),Z3433,(R Z4153 u50 50)⟩,⟨(R Z594 u108 108),(R (R Z2221 u108 108) u123 123),Z3879,(R Z594 u108 108)⟩,⟨Z924,(R Z2593 u122 122),(R Z3977 u60 60),Z924⟩,⟨Z1399,Z2875,Z4072,Z1399⟩⟩,⟨⟨Z360,(R u37 Z1908 37),Z3591,Z360⟩,⟨(R u94 Z688 94),Z2362,Z3910,(R u94 Z688 94)⟩,⟨Z999,Z2675,Z3995,Z999⟩,⟨Z1557,(R (R (R Z3100 u92 92) u122 122) u123 123),Z4096,Z1557⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u101 (R u65 Z1703 65) 101),(R Z3262 u123 123),(R Z4120 u50 50)⟩,⟨(R u90 Z482 90),Z2051,Z3724,(R u90 Z482 90)⟩,⟨Z802,(R Z2456 u64 64),Z3944,Z802⟩,⟨Z1201,(R u37 Z2716 37),Z4037,Z1201⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1817,Z3335,(R Z4139 u42 42)⟩,⟨Z535,(R (R Z2167 u108 108) u122 122),Z3823,Z535⟩,⟨(R u90 Z895 90),(R u121 Z2525 121),Z3963,(R u90 Z895 90)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z2811,Z4058,(R u94 (R u90 Z1320 90) 94)⟩⟩,⟨⟨(R u7 Z306 7),(R u37 Z1880 37),Z3452,Z4158⟩,⟨Z599,Z2241,Z3883,Z599⟩,⟨Z954,(R (R Z2618 u49 49) u59 59),Z3983,Z954⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z2887,(R Z4076 u60 60),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩⟩,⟨⟨(R u71 Z369 71),(R u101 Z1936 101),Z3615,(R u71 Z369 71)⟩,⟨(R u71 Z739 71),(R Z2379 u126 126),Z3920,(R u71 Z739 71)⟩,⟨(R Z1021 u92 92),Z2681,(R Z4001 u22 22),(R Z1021 u92 92)⟩,⟨Z1565,(R u121 Z3143 121),Z4103,Z1565⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1752,Z3297,Z4124⟩,⟨Z488,Z2061,Z3757,Z488⟩,⟨(R u1 Z817 1),(R Z2461 u64 64),Z3949,(R u1 Z817 1)⟩,⟨Z1220,Z2753,Z4042,Z1220⟩⟩,⟨⟨Z160,Z1842,Z3380,Z4143⟩,⟨Z545,Z2188,Z3830,Z545⟩,⟨(R u90 Z904 90),Z2570,Z3968,(R u90 Z904 90)⟩,⟨(R (R Z1363 u25 25) u59 59),Z2833,(R Z4062 u60 60),(R (R Z1363 u25 25) u59 59)⟩⟩,⟨⟨(R u71 Z319 71),(R u101 Z1891 101),Z3524,Z4164⟩,⟨Z626,(R u101 Z2310 101),Z3896,Z626⟩,⟨Z966,(R Z2642 u123 123),Z3987,Z966⟩,⟨(R u94 (R u90 Z1532 90) 94),Z2911,(R Z4086 u42 42),(R u94 (R u90 Z1532 90) 94)⟩⟩,⟨⟨(R u65 Z424 65),(R u37 (R u7 Z1962 7) 37),Z3619,(R u65 Z424 65)⟩,⟨(R u71 Z749 71),Z2388,Z3926,(R u71 Z749 71)⟩,⟨Z1125,Z2686,(R Z4007 u22 22),Z1125⟩,⟨Z1598,(R Z3155 u126 126),Z4107,Z1598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z1628 u30 30) u64 64),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4113⟩,⟨Z470,(R u101 (R u71 Z1997 71) 101),Z3660,Z470⟩,⟨Z771,Z2411,(R Z3933 u60 60),Z771⟩,⟨(R u71 Z1172 71),Z2691,(R Z4012 u22 22),(R u71 Z1172 71)⟩⟩,⟨⟨Z88,Z1760,(R Z3314 u126 126),Z4131⟩,⟨Z519,(R u121 Z2106 121),Z3762,Z519⟩,⟨(R u65 Z847 65),(R Z2482 u108 108),(R Z3954 u50 50),(R u65 Z847 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z2792,(R Z4047 u60 60),(R u121 (R u90 Z1268 90) 121)⟩⟩,⟨⟨Z185,(R Z1865 u108 108),Z3424,Z4149⟩,⟨Z571,(R (R Z2217 u108 108) u123 123),Z3874,Z571⟩,⟨(R u90 Z910 90),(R Z2589 u122 122),(R Z3974 u50 50),(R u90 Z910 90)⟩,⟨(R (R Z1390 u92 92) u123 123),Z2855,Z4069,(R (R Z1390 u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z331 71),(R u101 Z1899 101),Z3578,(R u71 Z331 71)⟩,⟨(R Z675 u30 30),(R u62 Z2343 62),Z3905,(R Z675 u30 30)⟩,⟨Z995,Z2657,Z3992,Z995⟩,⟨Z1553,(R u121 Z2944 121),(R Z4092 u50 50),Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1632 u30 30) u64 64),Z3247,Z4117⟩,⟨Z479,Z2024,Z3716,Z479⟩,⟨Z785,Z2430,Z3940,Z785⟩,⟨Z1191,Z2696,Z4034,Z1191⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1799,Z3328,(R Z4135 u42 42)⟩,⟨Z526,Z2161,Z3787,Z526⟩,⟨Z891,(R u121 Z2516 121),Z3959,Z891⟩,⟨(R u121 Z1276 121),(R Z2805 u126 126),Z4055,(R u121 Z1276 121)⟩⟩,⟨⟨Z189,(R Z1870 u108 108),Z3434,(R Z4154 u50 50)⟩,⟨(R (R Z595 u92 92) u108 108),Z2228,Z3880,(R (R Z595 u92 92) u108 108)⟩,⟨Z926,Z2594,Z3979,Z926⟩,⟨Z1400,(R Z2881 u64 64),(R Z4073 u50 50),Z1400⟩⟩,⟨⟨(R u71 Z365 71),(R u37 Z1909 37),Z3596,(R u71 Z365 71)⟩,⟨(R u94 Z694 94),Z2366,Z3913,(R u94 Z694 94)⟩,⟨(R Z1017 u92 92),Z2676,(R Z3996 u60 60),(R Z1017 u92 92)⟩,⟨Z1560,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),(R Z4097 u60 60),Z1560⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u101 (R u65 Z1704 65) 101),(R Z3263 u123 123),(R Z4121 u50 50)⟩,⟨(R u90 Z483 90),Z2054,Z3752,(R u90 Z483 90)⟩,⟨Z805,(R Z2458 u64 64),Z3945,Z805⟩,⟨Z1202,(R u101 Z2734 101),Z4038,Z1202⟩⟩,⟨⟨Z141,Z1818,Z3337,Z4140⟩,⟨Z538,(R Z2168 u122 122),Z3826,Z538⟩,⟨Z897,(R u121 Z2529 121),Z3964,Z897⟩,⟨(R u94 (R u90 Z1331 90) 94),Z2813,(R Z4059 u50 50),(R u94 (R u90 Z1331 90) 94)⟩⟩,⟨⟨(R u7 Z315 7),(R u37 (R Z1888 u5 5) 37),Z3456,(R Z4159 u60 60)⟩,⟨Z602,(R u37 Z2291 37),Z3884,Z602⟩,⟨Z958,(R Z2619 u59 59),Z3984,Z958⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z2906,Z4078,(R (R (R Z1470 u25 25) u30 30) u61 61)⟩⟩,⟨⟨Z386,(R u101 Z1937 101),Z3616,Z386⟩,⟨(R u71 Z742 71),Z2382,(R Z3921 u42 42),(R u71 Z742 71)⟩,⟨Z1023,Z2682,(R Z4002 u22 22),Z1023⟩,⟨Z1566,(R u121 Z3144 121),Z4104,Z1566⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1753,Z3298,Z4125⟩,⟨Z493,(R u121 Z2093 121),Z3758,Z493⟩,⟨(R u1 Z823 1),Z2464,Z3950,(R u1 Z823 1)⟩,⟨Z1221,(R u62 Z2755 62),Z4043,Z1221⟩⟩,⟨⟨Z161,Z1843,Z3384,(R Z4144 u60 60)⟩,⟨Z546,(R (R Z2191 u41 41) u59 59),Z3854,Z546⟩,⟨(R u90 Z905 90),Z2577,Z3970,(R u90 Z905 90)⟩,⟨(R (R Z1364 u25 25) u59 59),Z2834,Z4064,(R (R Z1364 u25 25) u59 59)⟩⟩,⟨⟨(R u71 Z320 71),(R u101 Z1892 101),Z3525,(R Z4166 u60 60)⟩,⟨(R Z651 u69 69),(R u101 Z2316 101),Z3898,(R Z651 u69 69)⟩,⟨Z969,(R Z2644 u123 123),Z3988,Z969⟩,⟨(R u94 (R u90 Z1537 90) 94),(R u121 Z2939 121),Z4087,(R u94 (R u90 Z1537 90) 94)⟩⟩,⟨⟨Z436,(R u37 (R u7 Z1971 7) 37),Z3620,Z436⟩,⟨(R u71 Z751 71),Z2389,(R Z3927 u50 50),(R u71 Z751 71)⟩,⟨(R u7 Z1141 7),Z2687,(R (R Z4008 u22 22) u42 42),(R u7 Z1141 7)⟩,⟨Z1600,(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),(R Z4108 u50 50),Z1600⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2374563 ok2374563)
