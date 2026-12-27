import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2478241 : Store4 := (node (node (node (node (node (lf 286739) (lf 12550824099) (lf 9076870068535266164902) (lf 3506557)) (node (lf 29139004465157) (lf 105015844126878) (lf 811059) (lf 125358553464916)) (node (lf 18143888236557) (lf 51132995624981) (lf 210014640652382) (lf 18143888236557)) (node (lf 15369281669) (lf 121510733455517) (lf 3350935) (lf 15369281669))) (node (node (lf 13221601413) (lf 846777897163456660) (lf 16712016103) (lf 125354526933016)) (node (lf 117110136316053) (lf 117111747289221) (lf 8121147495) (lf 136354877866086)) (node (lf 10805829783) (lf 66526963769429) (lf 3547567) (lf 10805829783)) (node (lf 15637717129) (lf 1843297) (lf 3490125) (lf 15637717129))) (node (node (lf 86321394720901) (lf 136901614297269) (lf 7315742821) (lf 102266661453876)) (node (lf 100066162565266) (lf 8560226109437932765320) (lf 1153058410315186360) (lf 100066162565266)) (node (lf 88521223381137) (lf 136904298930329) (lf 3424537) (lf 88521223381137)) (node (lf 129205167055019) (lf 1859683) (lf 3514795) (lf 129205167055019))) (node (node (lf 10134659219) (lf 9224227824150620029082) (lf 909415) (lf 138550679928886)) (node (lf 7969822190145161576596) (lf 14832738501) (lf 2072701) (lf 7969822190145161576596)) (node (lf 1315079680977813508) (lf 53332555767885) (lf 3375413) (lf 1315079680977813508)) (node (lf 1466419) (lf 13134568226422340206628) (lf 3391859) (lf 1466419)))) (node (node (node (lf 1335443) (lf 169328347856916) (lf 66527500755045) (lf 3408255)) (node (lf 83418980732527781374738436) (lf 46734412161093) (lf 2023651) (lf 1835104)) (node (lf 121508719763613) (lf 12544200348022960848916) (lf 3162371) (lf 121508719763613)) (node (lf 161635054706722) (lf 123709890928797) (lf 3506497) (lf 161635054706722))) (node (node (lf 7231862348606289805445) (lf 1396180759362191382) (lf 15638241481) (lf 98966515908636)) (node (lf 117110136283269) (lf 1026932878649892996) (lf 16712130791) (lf 117110136283269)) (node (lf 14966841503) (lf 66526426865689) (lf 3211535) (lf 14966841503)) (node (lf 1044936279761125512) (lf 53332690018337) (lf 3473749) (lf 1044936279761125512))) (node (node (lf 13758603405) (lf 12416622745) (lf 7315693645) (lf 125356405981236)) (node (lf 18143619751945) (lf 181426532859980) (lf 1024123) (lf 18143619751945)) (node (lf 1008894837821505680) (lf 1794139) (lf 3244315) (lf 1008894837821505680)) (node (lf 15906152589) (lf 7181492323) (lf 3457381) (lf 15906152589))) (node (node (lf 7748434236364146507923) (lf 139100906021045) (lf 909421) (lf 123157785346106)) (node (lf 1269787) (lf 1712209) (lf 208915598770268) (lf 1269787)) (node (lf 15369281699) (lf 53332555702301) (lf 3506485) (lf 15369281699)) (node (lf 3557187603) (lf 1062977070778040484) (lf 3408249) (lf 3557187603)))) (node (node (node (lf 4630585349) (lf 103916265447589) (lf 8121032805) (lf 85772107743256)) (node (lf 99516339626131) (lf 55531042086981) (lf 2056403) (lf 2064508)) (node (lf 8117414155484147122316) (lf 121510330671253) (lf 3252619) (lf 8117414155484147122316)) (node (lf 12282355879) (lf 139103053717709) (lf 3342663) (lf 12282355879))) (node (node (lf 84122371432581) (lf 135802505322663) (lf 7449960491) (lf 116558702215196)) (node (lf 30238247673875) (lf 1638599) (lf 1693419988264484952) (lf 30238247673875)) (node (lf 6509830175) (lf 66526426767385) (lf 3326223) (lf 6509830175)) (node (lf 163831125205026) (lf 12986944728738332016672) (lf 3277149) (lf 163831125205026))) (node (node (lf 11678236816) (lf 1531963) (lf 15906726117) (lf 102266795671606)) (node (lf 84122774184073) (lf 5436448837) (lf 1007723) (lf 84122774184073)) (node (lf 6644080675) (lf 6376087579) (lf 3178785) (lf 6644080675)) (node (lf 1062952877562298508) (lf 15369789603) (lf 3506535) (lf 1062952877562298508))) (node (node (lf 29139004465171) (lf 12685058205) (lf 1657385143260479568) (lf 1638472)) (node (lf 102815008792731) (lf 1728595) (lf 1153060609606779068) (lf 102815008792731)) (node (lf 1482917) (lf 68725718556701) (lf 3424567) (lf 1482917)) (node (lf 3959840803) (lf 1892455) (lf 3539321) (lf 3959840803)))) (node (node (node (lf 10000343173) (lf 846777897163571364) (lf 136904835916005) (lf 109961363914776)) (node (lf 99516339658901) (lf 125908377215173) (lf 1728691) (lf 138553498501216)) (node (lf 6375612447) (lf 990909030104334484) (lf 3350935) (lf 6375612447)) (node (lf 1035927981531652258) (lf 1826911) (lf 3195211) (lf 1035927981531652258))) (node (node (lf 10268844169) (lf 9076626847213796245654) (lf 15906726059) (lf 126454307012636)) (node (lf 87421443301523) (lf 99135754491495030974873608) (lf 1693419988264484952) (lf 87421443301523)) (node (lf 10625756950164884652056) (lf 136903762026697) (lf 3227927) (lf 10625756950164884652056)) (node (lf 15771984035) (lf 141302345441441) (lf 3375457) (lf 15771984035))) (node (node (lf 14027071633) (lf 138001528627387) (lf 15906676941) (lf 123157516910646)) (node (lf 119307280507017) (lf 7315628109) (lf 16980599003) (lf 119307280507017)) (node (lf 8338730055520019054755) (lf 68725987057755) (lf 3227943) (lf 8338730055520019054755)) (node (lf 12819226791) (lf 1053968771944571042) (lf 3408241) (lf 12819226791))) (node (node (lf 46731190542357) (lf 105015911309487) (lf 1007715) (lf 136352864600136)) (node (lf 120409073868947) (lf 14295916691) (lf 1720442135784570974) (lf 120409073868947)) (node (lf 15369412773) (lf 123709890978005) (lf 3359035) (lf 15369412773)) (node (lf 12148170899) (lf 9076870068535266394310) (lf 3391869) (lf 12148170899))))) (node (node (node (node (lf 141839281831940) (lf 12550824083) (lf 9076870067985174806694) (lf 3539325)) (node (lf 46731190509573) (lf 105015575691422) (lf 679987) (lf 126458065109076)) (node (lf 51129505521691) (lf 12544200349672429731908) (lf 141304224751841) (lf 51129505521691)) (node (lf 125906229436549) (lf 139103053766813) (lf 3375425) (lf 125906229436549))) (node (node (lf 11074183301) (lf 1396146124410372118) (lf 15638257865) (lf 126454038577176)) (node (lf 99516339626117) (lf 125908377182341) (lf 8121147447) (lf 138553901154406)) (node (lf 12819112095) (lf 53332287332377) (lf 3383707) (lf 12819112095)) (node (lf 101166211170440) (lf 53332690051161) (lf 3375445) (lf 101166211170440))) (node (node (lf 10537279629) (lf 12416639129) (lf 8389501035) (lf 116560312827956)) (node (lf 1253401) (lf 8560262138234951729288) (lf 1153058410315055288) (lf 1253401)) (node (lf 123705863938201) (lf 136903761928345) (lf 3522841) (lf 123705863938201)) (node (lf 1053944579064422562) (lf 6913040483) (lf 3539297) (lf 1053944579064422562))) (node (node (lf 10403094675) (lf 9224218816401005428890) (lf 7449960551) (lf 109963645616186)) (node (lf 7969822186296669536392) (lf 15906480325) (lf 1711436586065690716) (lf 7969822186296669536392)) (node (lf 1315106069256880132) (lf 68725987057749) (lf 3391797) (lf 1315106069256880132)) (node (lf 3691421747) (lf 13134550210374361710628) (lf 3539315) (lf 3691421747)))) (node (node (node (lf 10872832132) (lf 1387137825643986964) (lf 57731273498697) (lf 3441023)) (node (lf 86321931657363) (lf 55530505183301) (lf 2023635) (lf 1867876)) (node (lf 6936696433977169445004) (lf 12544200349672429617172) (lf 3195139) (lf 6936696433977169445004)) (node (lf 11745419427) (lf 139103322218701) (lf 3522881) (lf 11745419427))) (node (node (lf 1122313) (lf 105015642841255) (lf 16712016073) (lf 100066027552796)) (node (lf 7822230218758660702340) (lf 1026937276964839556) (lf 16712130743) (lf 7822230218758660702340)) (node (lf 1318945) (lf 66526963769417) (lf 3244303) (lf 1318945)) (node (lf 127555698213000) (lf 53332555800609) (lf 3490133) (lf 127555698213000))) (node (node (lf 2211870) (lf 16711622837) (lf 8389501005) (lf 126455917625396)) (node (lf 10330573015638421454868) (lf 1794253) (lf 8389615723) (lf 10330573015638421454868)) (node (lf 1335331) (lf 6376104027) (lf 3277083) (lf 1335331)) (node (lf 103365502861452) (lf 6913024035) (lf 3359079) (lf 103365502861452))) (node (node (lf 1220629) (lf 12685107357) (lf 909417) (lf 125356808634426)) (node (lf 50031738724379) (lf 6510223437) (lf 141304224522429) (lf 50031738724379)) (node (lf 12148056227) (lf 68725987057693) (lf 3522869) (lf 12148056227)) (node (lf 3959873587) (lf 1044961022799544484) (lf 3424633) (lf 3959873587)))) (node (node (node (lf 2483200005) (lf 103916265447573) (lf 7047258185) (lf 98966247473176)) (node (lf 117108525670547) (lf 117111747322053) (lf 2056371) (lf 125359358771296)) (node (lf 8117414157133615890572) (lf 990910679573217476) (lf 3285391) (lf 8117414157133615890572)) (node (lf 15503581351) (lf 121510330736797) (lf 3408201) (lf 15503581351))) (node (node (lf 9731907717) (lf 7010591510958326464662) (lf 109412288176133265261609002) (lf 1277980)) (node (lf 30238650343447) (lf 15436677319) (lf 206716307161192) (lf 30238650343447)) (node (lf 2214830105) (lf 123709622493385) (lf 3178773) (lf 2214830105)) (node (lf 163834346430498) (lf 12986944727638820388896) (lf 3277151) (lf 163834346430498))) (node (node (lf 10805715085) (lf 1414197357163462698) (lf 16980484331) (lf 109963377180726)) (node (lf 119307280507029) (lf 6241787981) (lf 1007707) (lf 119307280507029)) (node (lf 2886000675) (lf 9224371956933029675162) (lf 3178789) (lf 2886000675)) (node (lf 129754989887628) (lf 15772475619) (lf 3359083) (lf 129754989887628))) (node (node (lf 46731190509587) (lf 16980091061) (lf 1007735) (lf 123158724870216)) (node (lf 102814874558611) (lf 6107603027) (lf 1139548160517701820) (lf 102814874558611)) (node (lf 1351813) (lf 68725718491165) (lf 3473719) (lf 1351813)) (node (lf 12282405043) (lf 61029808365607) (lf 3187075) (lf 12282405043)))) (node (node (node (lf 11074084997) (lf 846777897163571348) (lf 128108608659657) (lf 116558433779736)) (node (lf 117108525703317) (lf 117111478853765) (lf 1126035161941164210) (lf 126459138850916)) (node (lf 6375596059) (lf 990910679573102740) (lf 3416479) (lf 6375596059)) (node (lf 11208532105) (lf 6510338139) (lf 3244363) (lf 11208532105))) (node (node (lf 110511187435657) (lf 9076653869361651826838) (lf 16846282987) (lf 136349911810076)) (node (lf 100615582834835) (lf 99135754527527676485861384) (lf 206716307046488) (lf 100615582834835)) (node (lf 88521357631641) (lf 119311307448473) (lf 3277079) (lf 88521357631641)) (node (lf 15772115115) (lf 141302345375905) (lf 3408225) (lf 15772115115))) (node (node (lf 1543675923) (lf 105015911211163) (lf 16980484301) (lf 125356540198966)) (node (lf 88520954912905) (lf 100344827939109294114897932) (lf 16980598971) (lf 88520954912905)) (node (lf 1351717) (lf 53332555816989) (lf 3260711) (lf 1351717)) (node (lf 16040452263) (lf 1876069) (lf 3457393) (lf 16040452263))) (node (node (lf 29138736029701) (lf 105015911309471) (lf 1007699) (lf 138551887888456)) (node (lf 981871590655615122) (lf 14698569875) (lf 210014909153390) (lf 981871590655615122)) (node (lf 15369281669) (lf 139103322218715) (lf 3391803) (lf 15369281669)) (node (lf 12550856883) (lf 9076870068535266394278) (lf 3416479) (lf 12550856883))))) (node (node (node (node (lf 1204357) (lf 1482805) (lf 1908841) (lf 3359103)) (node (lf 46732801187861) (lf 2621472) (lf 13651140118577370775602) (lf 136353669906516)) (node (lf 10478164982626875768844) (lf 12544200349672429731860) (lf 17249042656) (lf 10478164982626875768844)) (node (lf 1368103) (lf 123709890928845) (lf 3408193) (lf 1368103))) (node (node (lf 13221666949) (lf 1396180759362289702) (lf 136904835899593) (lf 136349643374616)) (node (lf 117108525670533) (lf 1026937276964864197) (lf 974951) (lf 138555109113976)) (node (lf 12819095707) (lf 66526426865737) (lf 3178761) (lf 12819095707)) (node (lf 127555698213028) (lf 53332690051153) (lf 3391829) (lf 127555698213028))) (node (node (lf 10537246853) (lf 16711622839) (lf 68726792478821) (lf 1474612)) (node (lf 18143619768341) (lf 8560262142083443769480) (lf 1121531562716496056) (lf 18143619768341)) (node (lf 123705863938193) (lf 1117015867454554312) (lf 3162395) (lf 123705863938193)) (node (lf 15906201741) (lf 7181475939) (lf 3391845) (lf 15906201741))) (node (node (lf 14161207443) (lf 12685107381) (lf 16040935598) (lf 116560715481146)) (node (lf 7969822190145161576584) (lf 13758931085) (lf 208915598884972) (lf 7969822190145161576584)) (node (lf 1351843) (lf 53332555767837) (lf 3424565) (lf 1351843)) (node (lf 3959857203) (lf 13134568226422339960868) (lf 3252619) (lf 3959857203)))) (node (node (node (lf 1089541) (lf 1387137825643986964) (lf 8121032807) (lf 3506559)) (node (lf 99516071190675) (lf 55531042054213) (lf 2023603) (lf 1884262)) (node (lf 8117414157133615939732) (lf 121510599237829) (lf 3219847) (lf 8117414157133615939732)) (node (lf 12282290339) (lf 123709890863261) (lf 3547567) (lf 12282290339))) (node (node (lf 40133852209157) (lf 100617327796375) (lf 7449976939) (lf 102265050841116)) (node (lf 7822230220957683957892) (lf 21878079559) (lf 16577781943) (lf 7822230220957683957892)) (node (lf 2214846493) (lf 53332287234073) (lf 3260687) (lf 2214846493)) (node (lf 127555698196616) (lf 12986944728738600517712) (lf 3539285) (lf 127555698196616))) (node (node (lf 1433745) (lf 136901614280857) (lf 68726792429645) (lf 136351522422836)) (node (lf 10330573011789929414664) (lf 1925325) (lf 8389615707) (lf 10330573011789929414664)) (node (lf 2617548835) (lf 6241869907) (lf 3326235) (lf 2617548835)) (node (lf 129754989936804) (lf 15504023779) (lf 3408231) (lf 129754989936804))) (node (node (lf 29138736029715) (lf 16980091067) (lf 909393) (lf 126456320278586)) (node (lf 10404368998033204142098) (lf 6510223433) (lf 1153060609606910172) (lf 10404368998033204142098)) (node (lf 15369281699) (lf 68725718556749) (lf 3359031) (lf 15369281699)) (node (lf 3691405347) (lf 1062975421309026468) (lf 3449251) (lf 3691405347)))) (node (node (node (lf 4630683653) (lf 101716973625493) (lf 66527500738633) (lf 100065759117336)) (node (lf 117110136283283) (lf 125907840344261) (lf 1859795) (lf 126458870415456)) (node (lf 2214846491) (lf 990910679573217428) (lf 3293443) (lf 2214846491)) (node (lf 15503646887) (lf 139103053717661) (lf 3424585) (lf 15503646887))) (node (node (lf 10268778629) (lf 9076653869361651925158) (lf 16040960235) (lf 123155772080156)) (node (lf 1252017190694215698) (lf 1884359) (lf 206716307161176) (lf 1252017190694215698)) (node (lf 6509830173) (lf 136904298930389) (lf 3227925) (lf 6509830173)) (node (lf 12550791339) (lf 141302345474257) (lf 3318163) (lf 12550791339))) (node (node (lf 10805715081) (lf 1414197357163462682) (lf 139104127590605) (lf 116560447045686)) (node (lf 88520954929289) (lf 5436448781) (lf 1007675) (lf 88520954929289)) (node (lf 6644097059) (lf 1810525) (lf 3227941) (lf 6644097059)) (node (lf 12819226795) (lf 15504007331) (lf 3285391) (lf 12819226795))) (node (node (lf 46732801122323) (lf 139100905971869) (lf 974931) (lf 125357748158536)) (node (lf 120409073885339) (lf 5704933395) (lf 1153060608667254972) (lf 120409073885339)) (node (lf 1876133) (lf 105180088500219139439820828) (lf 3506487) (lf 1876133)) (node (lf 12550840499) (lf 108203214782563847118798918) (lf 3219847) (lf 12550840499)))) (node (node (node (lf 13221568645) (lf 828761849185206420) (lf 15638257893) (lf 1245208)) (node (lf 99516071190661) (lf 125907571875973) (lf 2023543) (lf 136354743648356)) (node (lf 6375596055) (lf 1777753) (lf 3449251) (lf 6375596055)) (node (lf 15637733513) (lf 6510338079) (lf 3260747) (lf 15637733513))) (node (node (lf 13490135177) (lf 12416639157) (lf 9224444023324234498218) (lf 138548935098396)) (node (lf 100615985504407) (lf 119310502125705) (lf 141303956185305) (lf 100615985504407)) (node (lf 123705863954589) (lf 136903762026649) (lf 3293463) (lf 123705863954589)) (node (lf 102816082649251) (lf 8302034753247350751392) (lf 3440993) (lf 102816082649251))) (node (node (lf 1812111379) (lf 138001528610971) (lf 1957999) (lf 126456051843126)) (node (lf 119309428072601) (lf 14027432133) (lf 16846250171) (lf 119309428072601)) (node (lf 55528894275619) (lf 68725718605909) (lf 3309863) (lf 55528894275619)) (node (lf 16040583343) (lf 59930430971941) (lf 3482023) (lf 16040583343))) (node (node (lf 46730922074117) (lf 105015844192430) (lf 1007667) (lf 1736788)) (node (lf 1286173) (lf 119860996235410) (lf 210014909153374) (lf 1286173)) (node (lf 12148056197) (lf 123709890977949) (lf 3440955) (lf 12148056197)) (node (lf 12282388643) (lf 8781695141208057757862) (lf 3441021) (lf 12282388643))))) (node (node (node (node (lf 1335429) (lf 169328347856932) (lf 7047274597) (lf 3383707)) (node (lf 46732801122309) (lf 1613893) (lf 2056439) (lf 138552693194836)) (node (lf 103914654638235) (lf 12544182333624451366932) (lf 17249009888) (lf 103914654638235)) (node (lf 56628540137507) (lf 139103322218709) (lf 3440961) (lf 56628540137507))) (node (node (lf 13221798021) (lf 1396180759362289686) (lf 16712016101) (lf 138548666662936)) (node (lf 117110136348821) (lf 954875284611965060) (lf 974903) (lf 117110136348821)) (node (lf 12819095703) (lf 48933972287513) (lf 3162383) (lf 12819095703)) (node (lf 127554490237064) (lf 53332690051105) (lf 3424597) (lf 127554490237064))) (node (node (lf 112710479093893) (lf 136901614297241) (lf 8389501029) (lf 123157382692916)) (node (lf 48930482233367) (lf 8560262142083443753096) (lf 1153058409375531192) (lf 48930482233367)) (node (lf 123705863905425) (lf 1008925627771322520) (lf 3195163) (lf 123705863905425)) (node (lf 15906349221) (lf 6778806307) (lf 3424613) (lf 15906349221))) (node (node (lf 14161240211) (lf 103916399665309) (lf 16040902830) (lf 1523770)) (node (lf 7969822190145161560200) (lf 15906611405) (lf 208915598884956) (lf 7969822190145161560200)) (node (lf 12148056227) (lf 68725987057741) (lf 3473717) (lf 12148056227)) (node (lf 3557187619) (lf 1062977070778040516) (lf 3375481) (lf 3557187619)))) (node (node (node (lf 2483101701) (lf 169328347742228) (lf 66527500755017) (lf 3539327)) (node (lf 117108257235091) (lf 55530236715013) (lf 2056419) (lf 2031736)) (node (lf 8117414157133615939724) (lf 119311307415701) (lf 3227907) (lf 8117414157133615939724)) (node (lf 15503515811) (lf 139103322218653) (lf 3227975) (lf 15503515811))) (node (node (lf 145140366778372) (lf 105015642742935) (lf 7315742763) (lf 109961632350236)) (node (lf 1237015) (lf 21878325319) (lf 2039929) (lf 1237015)) (node (lf 2214846489) (lf 66526963769369) (lf 3293455) (lf 2214846489)) (node (lf 1400875) (lf 12986944728738600517664) (lf 3244381) (lf 1400875))) (node (node (lf 1433759) (lf 16711622809) (lf 139104127639781) (lf 138550545711156)) (node (lf 10330573015638421438472) (lf 15705260236) (lf 8389615675) (lf 10330573015638421438472)) (node (lf 2885984291) (lf 6241869851) (lf 3522845) (lf 2885984291)) (node (lf 129754989936780) (lf 15772459235) (lf 3424615) (lf 129754989936780))) (node (node (lf 46730922074131) (lf 139100906021021) (lf 893033) (lf 138550948364346)) (node (lf 87421711769747) (lf 123159329734800) (lf 1153060609606910140) (lf 87421711769747)) (node (lf 125906229436579) (lf 51132995575837) (lf 3408183) (lf 125906229436579)) (node (lf 3691405331) (lf 1062977070777794724) (lf 3506553) (lf 3691405331)))) (node (node (node (lf 4630814725) (lf 103915996881045) (lf 8121032777) (lf 102264782405656)) (node (lf 86321931657349) (lf 112713432342661) (lf 1859763) (lf 136354475212896)) (node (lf 2214846487) (lf 972894631594852500) (lf 3318163) (lf 2214846487)) (node (lf 127005875364007) (lf 139103053652125) (lf 3490121) (lf 127005875364007))) (node (node (lf 13490004101) (lf 9076653869361651925142) (lf 15906726115) (lf 125354795368476)) (node (lf 1252030385236402194) (lf 1646665) (lf 1693419988264484952) (lf 1252030385236402194)) (node (lf 6509830169) (lf 123709622493337) (lf 3211543) (lf 6509830169)) (node (lf 12550758563) (lf 141302345474209) (lf 3342687) (lf 12550758563))) (node (node (lf 14026940553) (lf 11585104749883086422042) (lf 16980484325) (lf 1490998)) (node (lf 119307817394327) (lf 6241755205) (lf 16980599019) (lf 119307817394327)) (node (lf 11208532131) (lf 53332555817045) (lf 3309861) (lf 11208532131)) (node (lf 16040452267) (lf 15772442787) (lf 3375473) (lf 16040452267))) (node (node (lf 29139004497941) (lf 16980091037) (lf 974899) (lf 126457259802696)) (node (lf 102815008776339) (lf 14698586323) (lf 8255299679) (lf 102815008776339)) (node (lf 12148056197) (lf 105181121531399715726917660) (lf 3522871) (lf 12148056197)) (node (lf 12148170915) (lf 108203214782563847118798886) (lf 3375485) (lf 12148170915)))) (node (node (node (lf 10000375941) (lf 846776247694688404) (lf 136904835915977) (lf 123155503644696)) (node (lf 117108257235077) (lf 125908377247941) (lf 991351) (lf 138553766936676)) (node (lf 10805829787) (lf 53332287332425) (lf 3514795) (lf 10805829787)) (node (lf 12416491657) (lf 1576312652513886238) (lf 3342667) (lf 12416491657))) (node (node (lf 900803498022609028) (lf 101717107974297) (lf 1941613) (lf 100067638165556)) (node (lf 86871620378770) (lf 8560262142083443769540) (lf 1153058410315186392) (lf 86871620378770)) (node (lf 123705863954585) (lf 136904298930377) (lf 3408153) (lf 123705863954585)) (node (lf 129204361715875) (lf 9445746397716005191840) (lf 3490145) (lf 129204361715875))) (node (node (lf 1812127763) (lf 9224227824150620029098) (lf 909419) (lf 136351656640566)) (node (lf 6789122479188201341064) (lf 15906513101) (lf 16846119099) (lf 6789122479188201341064)) (node (lf 55528894275589) (lf 68725718605853) (lf 3195179) (lf 55528894275589)) (node (lf 1071961176664260774) (lf 13134568226422340206660) (lf 3359091) (lf 1071961176664260774))) (node (node (lf 46732801155093) (lf 105015844192414) (lf 811091) (lf 123159530176596)) (node (lf 18143888236565) (lf 1744981) (lf 210014909087838) (lf 18143888236565)) (node (lf 15369412773) (lf 139103053766869) (lf 3522875) (lf 15369412773)) (node (lf 12282388627) (lf 9076843046387410583718) (lf 3473789) (lf 12282388627))))))
set_option maxRecDepth 524288 in
private def p2478241 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12041f045098006058c28485f30aa5143e303852484ff137412f427d81da000c2878548809f09fc027827c90331c0c2f3455f84b6072a2a3c5f50a8e157c076800103651696194861c8ad717c42f4858d0bf615ac2d287e18fc208223c7c78f09cd205e0fd84dd0376097a25cc4a10971149e02585270be6154240ac17507dd201e04288068bab1324273452d8baa14b2409c3210652187a408c3210d11203e021810a901b01fc30841d1808a05cc0e8480b846e08d405e87708acb13242b24809881a105c33b480180d608223d3c0370f4d1e5e40084770f2d201e2b28208900312d435e8800900b132424f851b8a36139a3cbc20908e615962b2879709cd200e0b281b7039520063c587b48fff132427e47fd8086050408947fb8be6142400147f9832a1fde01e81aa8feb092c11040db80aa006406d803e8fe71bbc182459f896a17a42fd85a5010a1f843da42c98b3e0b223f8c24b09891fbe0fa8265043d1cf61ca83148bf308e411b81d90e79146e28d85f88f53104422387a909751fb636a84b48fd7087424c83168d8b0d0c215803d05850f2e1e483cb0d891fa61b183048fcf11ec18247e583c6081a3f1c0b301621b423ebc28d0fad1f8624183048f1f1e3c18247df831a02fa2a1c44709c915062f685408a4314842a145298a52012a36cc24f0db112de3d884b68dcf1b9c10447dd883e12fa3dfc45b0f7d1f6e0bf821e8fb30bb41d9459b8b360b223ebc3c307bd1f56191813701951f4e04287cf86ca1f3a3e8c3e308fe0c1a3e7c31f051a0c2a3e6c17507d11f2e19f8425097d1f2612387c78682130a3e2c07f060d1f0e2508325081e12da3dac7b509691f060c682348b3b16c4289c2c90a2616723dfc04903a51ef624783cf0d8e13b23ddc26d037607423dcc7a502f606a41f483eb05c600741534531827e14c23dbc32b096d1ed635d82088f670f8423c84e48f631aec10347af80fe083a3d6c439059d1eae208844709621ea635e84e48f4f05ec0d445338006022428485f30a65106e1e6829908360faa3d2c17b05460faa0edc3f907fe076c23247a382560a12302c6050c0e158221dc43b09351e8604f83168f3f127c259479d83ca081a3cdc5f50a151e6615a842305611e5e2f685fc83af10d423281dd03ae097a280c07f064e0824241830689ff140423984fe8f2b1354129479388ee11f427e4791893e12d23c7c5fd0b4f17b42d3474982421d223c6c4a7044d1e2e23e84e68f131e04028878781e209ec1304781836a1e023c2c29907cd1c8e07987228b3316641644783899213923c0c27904bd1dfe0bc821c8efb141c278477b836e098a3b3c26104c6048c3b3477984de13c23bbc19104f208ca3b5c24f08561daa3bac49506291b96048821a8b17162c37284b48a1b03b428685468ee71c0c2fb41578356055c0d64771832201423b7c6ef060d1db625584c48ed70d0c263476984060804005476783aa01423b2c16903511d8e35d84b28ec30f341f3475f84e605ae0b5821e8ebb115c1f4475582d61d5228dc51b0bd212d23adc2e305c213b23acc19503511d5e0b8875584e608623a9c3410e511d461b8874f899e139a3a6c4c50e9712a415a4749877605223a3c29907d51d160c681fd04711d0e0c681a28e83078c10546cf8d9e0f8a11dc48d04751cfe0c681fd04651cf609180508a9f14842a745d98bb217162fd85c48e7705a400546a984921aa239cc167043114f60fb82188a2f0bdc18a42dd8a2e14f2155c2c505860b741554725892a0f4439283168ab7156c289853b01691cde0fc808d04351436286853701691cd622b84ee8e67158c2c247318bea157a397c49507d51cb620484b28973103425c472b849e092432647298a06131a393c40d09651c96047800a8e470be403445c78bda171a390c0a10676038a38fc3430d1d1c76214824902f206a238dc5d50ab51c662548419097d1c5e1258427098d1c5638185b88adb012c16485290bea166205fc2350472049c05f45238ada148c2c182848e270e2418a4711872a13c2387c5890b7f17042df470d867a1312385c1330509175e38185d68e1307e404a821a8de71bcc30245cf8bda173a2bbc5210aed1c1e09a82848e0b0d9409a83ae8e07181c30245eb8bda17aa380c3cd083a0fea37fc1f90dfb07dc00546fb82de060c00546f9872a13ca37bc60b0ae317b42b846f587a6077423246f38c0e160a378c5210ad51bbe28f85688ddb023c17c83148dd70fac2ef83e88dd30dc427345df85c60a9a298c14700a114962ef8484805f012c01785270be6149228cc04b0a3214c2373c56b096e1b9629085f08b5714742fe451f8a3e16aa371c1e504111b8609b86e08dbf1b7c14246e1850a139c36fc5850dbb17ec2fc46db848e1b6619e84c28b97181c2e546d78c0e15b236ac2850da717ac2f685868da3000c025850b0bea14a2288c0030a1f144428746cf8ace17262ee85c88d9b078c10446cb8a42162a364c5fb0b491b1e1bd838b059d1b1600182c90a1e17942cd46c3870e13b228ec51d0ac91b0626784e48d7f139425986bd8bf217ec2f446bb8bd2158e2fd85628d73051409e80508d6f059c35ac17700151ace1fb848104490da6175836907651ac6344832b0ce11abe18e832b0ce219f4356c29906251aae208840d0d351aa610c821b011a0274353c1670015) (ReplayFast.packedGroup 6 0x12a411dc421098908ce11d82328997127c432879086a70bc423d886306a507660ea81d902b10bee0b7853c80c70bec0318352888b132c22284e491cb1ec425d48d1860e0eb623f83de86bf0d7c468435b86b60e6c1d646bd8d7a1e0a2cfc32106ca167a3acc2430eb1142e20884b28243039c09080e28573156428a42af855e0ae2038c15d02be176c28580710411238e0ae85108ee71dcc27d48e18de2231a2f6c44b0bd9232e10488cb09cd1c5627e8715075d237e053871291bb18242e283de80df01bc03e850a91b70d742b648d988fa139246bc09b0635235621384c491a7122c18b48d1899a139a467c4e709ca0b641ac859a87cb111c1f248cd8952106426246db89561b6a465c06b06aa0c52464c20f040e01ec2ed48c78a52145428585db00da0822292c525040d231625582450983109c26048c386c61fca460c245113d1fce03f87f30c0617f437885a70fc11fce03f878b09ce209c23d87f2917f0a6420d831b02b601ac10748bb885622e2221c443117522f62f6856d1177132c27248b98672131245bc45f0ad922d638187fe87a70f4c2324439884e05d40d241c382e601140e981cb0872070a459c4c90f0617dc458c703106910062108400915f07741404899913216ea456c835088e1dcc3c1481d880e2072455c36b0ba922a636f8782914f13cc24783e887630bb41d8489d913a21821fac83508f20fd2387c70f07610a9e41d82a707cd229626884d30ad9228e04c821a91430f4c24d401d813e0c5c00e80e28f430a6c3d042a7804e0a9a44fc4a90842130244ec7330411226e176889a8fbb12a419c87dc91370c7c1d948998d920c1244bc4f509de223e1c18397111d22561c182ce9127116c448c453059d178e03f85e2911f135c167488586fe2212446c3e907de122418784c49117092c0bc8427043a123426047c7849a1f1a440c3870a0613c23f5c21d0fd607e40fb888091130f341ff488789320c52442c391059d220e19d831691030a8c005487f82620a123f8c42b0fe11bbe37782088edf092c43b420b80f61dbc067853f0ac61b2410580170f8921f60af820a8edf003c008876e90f7080c079826090f3129c04285e290ef05c40fa826504311bce37988388a03158c36485008edf1dbc10547638ec6082243ac313062a21ce01282a890e307cc11f823890df07f40f7c1ff001507b60f681ef0a1517fe14c83eb0baf125418b454d8bae11c2217c5c90bfe1392164c25304aa10bc076854d059120a631c80a3105121b642f862a90d709c4048821e848309040f9821c8dc30d8c370486986420d8c28d4829905218e2433c2f5060d219640c84fc823b045c08e83ae822b045414241f183e20f1c2954115822a09522cec7310a5105460a8850e86eb16741ba44e386da112c271471b83f2002a224c49f0f6910c61e883ec836710c40d943c5878a1c6c2248598877f1c0c1df8863873213f2430c1370509144e16b851290bf028c00545b186ae0eba169c3a1095e141a168c2d305a20c2a16bc30505ae0c1a289c5130b620dda1a5c34b10bb14b42d9839e90b70d2c1cf4859825e0a1242bc45709e52156097811d01950d2e179834b0609214e1d0850690a301fc37145378a6e02da427c4d5023a13f2426c11909f9212e26a839d09f91c6e1e283e5052216622a5c4d5094e07ac14285830dae1524381878d044a1e5412a883909fa02c4059815306a203b40c4871b0a95212603f8842906f0cfc41b4847876211b427f43c588820f141f0484589ae113c27948438dc61ccc14245a98b5217241f1484188aa113c167483f826e04cc31a483d80ca126a41dc3cd08320fa241cc4d5106920de20f84c4906b129423084fa906716543054831873620be1ce856c905b0bd4182482b814620a6048800a904f01fc104458d84aa0824074858c8dcb07e4372482589521f72411c4f109ea135c26c882188b60b3a13ec35104f91fee26a84fc8f1312a43464607894e08922fdc26b0086072a2fac491062917ce349815d0da117b6221856c8bcb07ec0db8165031a05642448239046a02f413c80510072068a05cc08f017602e406f87770072014213fc1b704fe0b3a2f1c1e30b6a08242b1856e8bc3137c1a945dd8ce20cc430e45db83ce07a428842e785ce0b8c18c40b984060be405c80f700d103e607c85d38402098a2e0c499063116d60f182268b43078c11240f989be002c07c820304c50ff61fe8489080103e607c800a8aa706ec167444d8ff614442a9859b089a058a2c0c26b0f1115362c0854c809716d402540038b6a000a2acc5e50ab115562f285548a73179429c45358bca14d22c7c5e50b1d16662fa85988a1717d428545458be615122cac5ed0b2914ae2fd852a85b7170416d45978b82165a297c5dd0bb510ce3038432890b178c242452b8bc21212219c5d308650b6e2d082da809714bc02545158a56012a001c5150005202e121880a8f1307ec3c446af86421aba40fc4a10e4d1cb6250872c8f77114c3dd478183f61e023bbc1fb0eed1d2602c87488ebf07dc3af478d83d61e3238ec03d0e391d560fb87549023204433e481d88c20f0c1fb479b8a7614b6296804a8a6f000c3cd8536900f0dc440341df8326077a285c50b0005206e01981a28af715ec2fd86088b1b01ac086457f895a126a2bcc58d0afd152630385788a4b)) (q (ReplayFast.packedGroup 6 0x12b40fd858100a209740cb823492f3035c4bc48a189b607ec25685d30b0225a402181410ffa042c1c1839701e60bf445082ce92f7025c00545d785ee175a391c1fb01761c8a3c7c0850992201c241878e92f305042fc4177843a05dc1704977847a06540f983d502ce2472450c4d7114125d604a89738152002a15ec497032a0af44374899810a226202ec05d10c91bd624f86f492e321bc11c496f854606041f64297852e0b3a3aec1750eb925b602e853292d709b42774969812e022c00548d7872a235a4b3c385059d259622b83ec8ecb06343b2404182f601040144963809a05224b0c67d063e19c201dc03b0f4d219609888648f4f050407346f58dea0d1a3ccc4a5094e197237ac23b0d1d100e1218195003608e215ec41d0f4d08ee15e823a8567108421582b28477091424e84030842065430e823b125a0ff61ff83fd092e1bd411a4403894a1a321fdc4030f320fea00dc195003621ba4afc417082219d2130c26f04c1257614f82ce85430e4c150495b86fe0b3a163c2c7040d255e14d80a506351c3e09b870f0509222e24a843f07d10f9e14c83e7125521ce1e683e885430294150831a8ed3206c00542bd857a255a3adc313004a0c522b2c313062a1d6c43942bd857a0d1e2538656857b129434685650186127415e841f048a10840ca888a857b12742b282450842030c0ca8769057a0d1a3b4c7691115256602b81aa8477091411d4565894a129c2b2493b84da24ea2b2c68d1232195a291c565040d106626b8522854f10641534957893e1a3a4aac3950c65254e14c831a92a3115c345494f83f608e24a6c4170975252e21084a9049e1c323b6c2450ed917663eb85d908e1252613681d2928f0d04017c50309850046008802e927b09d449e4945810a1b8a0b0c0270551000e001855702c10d3e2a486cb0dba095408a84e7069e22f24a1c4111235250625086be927f053436840a3814613a6022811086e7112c1b984e881030204107493d813224ca49dc4db09e524e617c800a926f0274110493584ea228a499c1f3047e086a498c269043524960b9892486d70dac402401f82e6007c0e9460783d6181a497c28f0a6522e60f18606900704dc45447b3872e22523b4c8b9056111de09385df00a1107e19f82b087c3092c39c42298e661b32111c22908ee088a163c5670a3a17242fe87b284ff0cfc20f82c6839f182427d41c98bfa12042e383e0800f001c3b481c911261a420e4c26b036e073c003876904d601240e4827e8f63246c0f187b08d7b1af43cf46bb8d76083a2e9c92f04d6001c3b4827f0092200a22cc2e7059d07662288458839306dc003876904d608040248043059e0f5c2e984dd024a160414181d903ba072421e492f836e001c3b4826b0402059440185fb00920b3c1eb85d303b20494028445988b20b3a496c3430561227e125889e8ef7158c36e878b0411020604085da8ed309ac07a84df0ed21dea495c3390d5924a615185c0924f03d40874925808a074a2e9c4dd0ba5248e0da81ca9243137c07a8260923f0cbc3c840b78a5a14ec05b48b590c222d42c1491d824e08d40ac81d5050123c604c88f08a4f149c09c48f391e6002a3dcc4a70b69178607a81108baf03d42f043e7892a0f9a23ac78505320cec2eb42a789520a9a187c24b061d0f4e25683d286a711d41a94065895a019205cc243017100de0bd80368387001c0e145e58486179213fc20104fd1e9e3d387b89237128c25947d788161f5a48cc2450a790f4e12283d2915f093c457440189521002435c1f910d520de2548836922f122437543a5874a0c0a48ac0350359244e1558911813a05dc10e401d867a0014255848b013e00d4127801d02420302487c489084a1d1a486c1bb04c5242e246824b04391d2601e80e7058a1d24071452388a613ba1f1c5230b410a3e147815f07c5230e19188c285bf12241f4403788520a7401b82df07dd24260ca84ad1111241e22b81d28a9b153427f481b82e6206a3d3c4290f4d241605289038126002a444c41d1111222e1ff83fd092e019405f42a7879a0fe40ed82cd086a0a9a2efc1fb032209e411a44c1888e196c21f817510750c3e2138717098205e4445848900320fac1f4830f0bbd006600c81ac92030f540c783fa8fbf00243ef48ff84d603cc08848fd888a233a093c239024e08d227cc4c909f11f3e36487ce91df18dc05188ee91f70be435b849904390b8618b831505c20aa2048c1f90122087200dc1a5003606aa3efc1fd0fbd23e601988f782e606b23e0c1fd0f8100de01b829d058123d60ca8238887706541fd843b04690b7e16f82ee913304d41b288988e530cfc39447f58fea1c6e10d816702ee1c6a39cc1f70e7123ce05188e691e3099c10d48ef8016024431b48e782ee1fd215ec42b095613140ca81ab057a0ff403288e6913322641d7419982ae0662476c271044123ae1e1840707ed22be215803d03592196129814f0da110ee11c8127115d0f4e0ca8421098a10ec1e98235092e21921e9c421098a23ac0ca81dd07a6219643283fe91d70654210840107f60ac424b8343017d10ee21084c5032a10ec200886590ca06aa21dc19500cb07fc11a81dd047201941e9843b08c923a60bd873a91cf0654210840107fe125c1ea8239046a002c09381dd00660142432c2bd0561218e013800a8a7b) (ReplayFast.packedGroup 6 0x1c1a018c031001505962f385f10e061b2c27e813b87520a12077c39b0b61037e4be828481a711842e5870307e900360b281a2800b1a240e080050956090c006808d013a034c3a2800a801b05c41204005838212ac121800501a61d140358343095e0c744cf86450ce225a4319813506ca1f643f085ba800b00140e0800d0c8a036405d84ab048603bc06f87c111ee002a077c633026a0832006c6470d1a00140e080d901760d0c25584af0486267c00680df0f82002c077822d02e606a2077c4ab048623e440540df845e06aa006c671080a12f4213868b05da11842ec843f088e1a4413b8896800b0704323800d0d1a037c3228633026a03bc2578243095607fc11b82390322001419e8343005600e40cd819d00a209ec092866700d213540f2849505e21bac09d40ef848603bc0d6820d884e1a2c1a184af063a267c3388633020b0d944bf40ef868612bc0ad831d133e19c43198715010a0d94077830b060a0a24241847b041a181423c40ef8b4616b42d387030de2153c2de820d020a0ecc23e82d508f1037e12184ab03fe08dc11c8191000a0cf41a183f706ce014406f827b01de00ac0cd819d00d2125417886eb0d1a199c1a184af04560794322422b89aa04ee18e899f0ce21a2c1e1840b051a14ac28785930c12168c15d83a509f9003612181c109561d14323800b006a1a3409d8243038212ac3a280df0466096411b81e1001600340b98281063a0cf434583c30cce13541a184af133e191433882610c660e7411587d302ba168c28782f50da10a0621381ac84b3048c4b182808467090c06f81c109561d1432381fb046e17e4029800b067a0d0c0b98029035a109c15282cb059a0b8c17e83d9093609640e9422b868612bc4cf86450ce218cc345840b051a1f4c1e185a88277070425582430e8a226412181c109561d141fb80df12f204ec119822b046308c40d141c183821a2201bc29d008200da1b3c3f706cd0d161218777006a00e40058051058309ec39f41c18d1e070432383450d1a00f432382b503e6090c18e82c10cce1dc417484b108121a2c0bc876513020872174c9a70bcd0b0619d867d007a07cc121831d11e218cc09a836508c61a4426484e70bfa18042d385eb0b7e12c41d9840508120ba4160868b050e05e4382830a88c7090c13489330e722602130c4630cce09842dc470580d60872231c67d0e0a18ca1a2c1c103e6090c1a2840f814205c410e4367827601420e0c68f0382191c18e871f0ff60d9c1cd839d0d221a3433884c9081e17b44a04367896a179c38183670ffe1a8a1b3c4b50bce17c436587030d22201427c887f06ce0d64231856c92f7090c04d83f70eee1c8c4bd898384f601424bdc24307ee1cfc119813b01be226601a800a896f199c34686450ce2079420784b68e3f070438f87fb867619f238fc7fb063a1c7c31947fb8c8e0c741a2868d0c8a19c44c3840f0cce079425bc7b5096e12d402ec01303ca13542f385f10a921b2c12a805d05091c7e09a87ec87ef00e40a080de84c31c0c3fd41fd85fe26220e0c9830e3e0c744c181fd0176191c12e868c808f09bc130825f01ea06f40e082cf008e002a12ec4b90bce17c42a485cb0e061b2c37888990c8a0fdc12e866687ef00f42068243106a0fdc0c281a30bca08c60b9800a83fb260c38f82ff1312191c3468983007a090c18e81fd01be022c04b82310ee2055c00542318486260c01e81fd01be025c04585e5001507f60fe8983007a090c18e8141027608cc11884f70ee206aa27bc77700a107f64c1871f05fe13dc4c481fd03fe00f412189a912f6037a4d4c1fb007a090c323831d028204ec119822b135210140d184b102b617c437887710c961e743364771880a12c42f387031072199a119c771046526a611581aa9133179c381846109fd13de01e82ff048608e40c6898912f225a406f447989f6118c41843f788f213dc1fb471586ca04d438a847b1131269e3818838934b09c431949a3874e0a124c6c98d0d1d073e1e484630a56073a3c7c3710f1d25ae26d896a9343210c33347e18ac61b243f0499f8d1e0cf433e499d8c620dac343425d89aa079412e499b826a1b543c849898c8a18cc2cf867c930f0e5426d896d84de1df2407c0f3101e0142323c4ad130e191a497c63306d61a42496c5f10d962622478c1f311e1191e0ca892d095a0c744978647096a179c2f885490d961bc44b68635133619a407fc1e509aa0a1437180ff04a9266e121894f01b20a140d1899502b602024c9c993050924be4978644933317bc2df87d8925f24b418e84b50be21b2c383892e92db191407e892d125f0c7425a85f10de2265c2f485c50bce15240ca84af095a030c1a282b105fe222449786670d16079426a879d0dc609540ae801312d924be2568195132e0ac444482430186253c06c895f0346056c103820f0902079c0f48671125e1a2a4cbc243032a00f421181aa932b04b428a4993822a149a4c8c26d10ad263e33e898d90d21a424c5c59f10d218f24c4c7070c65020604082068da712ec3698706808f0e5c0238112875f04c41d74869899221a24c3c1f3047e065443880bb01a6261635b821c93070bfc1a24981811a0274005497f8fa6169c2de87d8925b1a3c1fec243032a12b4496842107f925f6399879c84bb0a14371879d00ea021c432419781e2))) (q (q (ReplayFast.packedGroup 6 0xd404b81210182038a16fc8d5084e115c155c17505bd0a06124875702e209cc49b86fe84b3080c24d42358ba609ac24c849105ee0be4005825f0542154a07dc25f01f6098a0e0c135038108c626485f102ca1b2c40289a3099508be45b88a509f508a627f84fd09a622da092c2f50169042e03a882c81f7049407d408b89aa181c37b84fc8077136c137808b040603cc43d8263037606d401d810b021a012444a420d840603cc48682ce83fb136c137885707060e5c02281810f760b3a0f7c6850c9a0686042819d84520a120c6c09709d1059e002865682831b541174127810a1b32091c6df0ba903c6078810c823f136c3be402180420aa2083c1f51261034626484e3116d00ee0918282806f115c4b5402b85c2009c18b400d802605342994005800a090c00681f3005612ac26187570a0900960f9824300760094018402b801a07cc1218005005600d401c803b006e12b40ca887108ee02ec4bb800a807700f401a80a1043a059c0bc8280806f00ac01c800d03e6090c0028037091600ec04680bb00d2038410d811f020e052201dc03d00761a2434782430d1607cc4b0868d0cfa19c435b8409043a12c403580990bd21f3c319403b807a07cc1218179043a0264068803b0d2e1a541a2881109720ba4334403b92c21a3c346867d0ce218cc25c813506ca266201bc02b007200340f98243000a00dc04680bb0bf2038201bc02b001a00d40f9824300161d1406889848063028410e89110d4d00ae0028243001a00940f9891100161adc3a14025811a02ec071400d800a00c448c86890c8a090c01884ab000a23540068035007200f4012870d033a06844b880bb017a034402882e10bbe125424c891d001500960028031001a00f40158243095623544b08036801b00ac01884ab000a00ec01286db0a0a049c05d80bd048612ac46a870d0d161014346800d08c20f0c04f817301ce0524029881b0052061414388eb0b9a173c2e2860b07be20e421f89490ccd009612184ab11aa0ad40128960807700ac12180310956001446a803b0e1a22ec2028127017602f434582430c661a343388141001b0034005414185da11841e18135013e05cc073814900a6206c0148185050e23ac2e685d10b8a16fc1ef83b106d20d6c220882e824f090c0718745020b023c04f800a807700ac12180310956001446a82b5007600963b5842b0d8a1d2401282aa8077090c01884ab000a235401580378d1618cc33e8671026a0412015c031000a00dc0158035007200f409389610075049e01e8039006a090c25588d50e1a026c11a82e1033a068405d84950932002c23b891c8077001412180310956235401d80bd00a2177c33384c50d161014346867d0ce20a34176883910660aea01dc4ab04861d144b480e103de17e201bc0050062090c01b80bd05fa08c4028814101ce090c4b4800d831a003201bc2430956038c3a2896880631a243478031000a00dc093898f095a090c04d8235017a07f43588645007a108c01d875901ce01440ad812b0bbe037c33341fd832a12b43488791100a179c36a8355074e1c0c3ba84f908ba0fea01bc031000a0ad412c8037125e1ac4346820d007a011c2fe868b0bd61cb201bc1fd102200dc321425980620ad4002825910221ac4348868d007a011c264868b0812097622386be84b300c400282590916097404d831506aa2014348425d8062263a12cc031048600144c78235017a096401c803d00a2177c25b4259846a02f405d809b0486039c0a08051046306440068230846b026c12180e301c20fdc01a886f0bf100de4c5899c806300dc01881270d1d077620e88e90eb1049e0ca82430c6604d436a879109661ac420287f6806f00140188195095a090c01b809b072a01643ba849907f6049c11a81dd00a200e43d340378c8a0bc413788a080631a3c01b80310d1a18cc204822c806f00dc34740d5807a011a01bc031056a001401b8367007a1a2c023c29908520b0a01bc2d5006300dc245800500b2090c322848709c20014178804705fa174c4b4803080b3026c39e40478072121c246824304de1e1c028877704f202ec06880d5008d00de01b80590d1e1a34496872c80b3016400282410d1e2044121803d05fa1a3412e867c80b301641d2419b83361e4202cc00500b2001412040598c8a0bc412181fb0bbe136c137878700a200e40a082fd01ce025c12c4037800a00dc1d282b50d1600f412184290eca0b14161829d001621bc05d80e500b217e21d2c68f06cf18cc358899a85ab26243474037800a0b543458243007a0bf421487650016025c15a803685fb02ec04580e285e31a3c33e866700ba08ba16ac2d50d150b3622b82770a0e0b3216ac0050a0e0b5404d839511ae0c542fa82f709da113c4ae42d58a0e0b5426d826f09e213bc1c1884085ab191434786710cfa1a34333805d0f850b3639a888f09e90a260dd83cf08790a0649c82e084c30a142c185850e06158c3c982068353026c0d442598ba6002a120c09b04ee0e542fa877c84671ccc107419b8be2066c11941838be212ca02ec5f10de201720b7c18302de24e418b42338be21bc4314862d00bb1b8c02e879c845f0c843c840318b0200c43d3422d826a08ae36a84b2841b1a44455863283831b7c45541ab84d20862018c581000e00c20d4c39504ee17d4279419b8d96) (ReplayFast.packedGroup 6 0xb7e31a84db03fa174c03f81fb0b02010c16f812b05d2069a0e7c4db0ba60b3c10681cf0f75073622981bb03990716215876c81f301140e280f885d30e0c49342df8956032c0578245047206140ca869508c223ac3498175120d0b5612082cd826e0c8c03f8285113a160c2c2858708fa120c0f181e703d21c0c2b186c90a8213f43e287af0faa0e7400b853685670d8417583b2854b08bc1ce8846852f0e7445b4241801a1872118c3cf07d107f61cb81a988b613ca08fc00d023e186c33f86850333090448f411f823e00340d4861f0d2e1a6403f88130f6a13243f984b509060d741b685e70be217a438186f10d921b7410787c50f06005c2ed81990b3506a60d488c30646098435241a98c4a21a4313418d895a0654380411f823e003431286850d2e04dc424866709b606341aa836512da18ea0c6c00d023e189434b8685064601fc3f0858510c1047e006818d0c3e19fc03f8813096a17c436586f110a219a42b5811f107e0a120c6c00d031a12d42f886cb035207f4006859f04c208c43084261896a09062f886cb10c108c625a800d00ba185c08fc26f023d06a6006818d096a17c436581a903fa167c406856a835300340c684b50be21b2c0d481fd90c2186a0d4c00d031a12d42b5807f00ba185c13784db0351047e1aa811e835306a43be41d1901e044c0e7c045001506a6270800709b60e5c1c181a7841a0b3c0058453037607420ccc42d09f5063619788130c3505de04c88ec80b7004c2da805b021105be14c816f0835059e04f872482cb01d4377829682771b3c3f2412188420f540904109927e1682046c4c903c6073c04685610bee1f9436687830baa004c03a835d06da11341e5814d090a15dc45c408d83c61b5c381850f11720fcc27d403b850a04b401d407189aa20e430786cb0de215e41428209022a0052026c1f9011a0872015c427049e2452006c00d0d1100560428526801b0054015800d01420924026833d12960ad4084848d0916086c0bb80710629042628286d880e31dac01e842b0e920424073404d809a01c4348409d82f21faa038c68f0492028400e813b0baa0d5402cc8fb0629013617f8691063a267c00ec2310969003600a800d129600ac15a80050d220704026824f067a141431986d9098e026c245801d084e0b82006c02b002a001432286570d1e0bfc061800d0d621a440e082310276016431984b30f061a2c04d8405087e11d202cc4c902ca04ec25987830baa0f741d583a304c100ae00a800500b201c419e824f129602740268645014200c424684990db2235418a802b09d60882018c0a100620be40bb414189aa1c1c2c188b10d1901c60b38015014209240838071000a195c0a0803d0e42039c057812b050a160c36b878d0ccd05060b3801502820e920bbc21d02f205da0b3c0590c8901c602c801505fe0cec038414184ea141c1ca809b0e2213d424884d909ae1162038c31d133e191433883a90c6604d414285870bd6253202cc01500e20cf4127894b00b21c1c2c187030b0a158c346846109fe0e7416f803b0d15016619e863300b20bdc44981a8809b093c19e803d08561b141628293009901c6347818d00e2059c00a86b1007a05041208632831b059c00a82ff0186003434740718186005417f8167063a267c006c1e3096a1ed42f385f10dae1b2c37888b90f721c1c3f2805b001900ee294851500e2020200ac67d031a00ec0cc803b0186059c4b080150d21066e282830e827717dc30187030d9604ec3ff401586c6175430085bf023a17f42d385f70dae0b34294848303da1fa400a8302833314143b5418d80762632085c72b0c760d9c326409d85661d3201dc03b0cf90136177804d0332256201dc03b02ce027409a81a104e6191204ec03b02ce042c061809c82171914060c2750c6502760cd866704de18ca01dc10b049e00ec1f0873700160274473403b82ce00ec09a81a10c8900ee0b3810b000a06343228167018618cc0d3810b000a174c01d80c1001507be01a80e2831b1914061818d034f199c0cdc4d503c60b542b085830dc61e74142887f010e01d4432857d0ae20ba43dc418d868618cc2708007007625a400581fd0549050609a870707c616142c381850ac617ac3f2891b02b610140d3410b821619f2098c3cf089e0fa2085c28102ce030c085818d0c9a0c843c881410bce17a409881350dae1b24314826f0c8213540f584cb074e0b320c6c10b02ce066c19081ef0319066e13b826d033607bc31d410b82161912166c2f5044d042e085868e831b0c7c33c863b03c6001406182cd031a1a7433382d50ac2160c3f286cd07f621fc0ae80750da10b5626a81e30dae152438187b904aa212c27e805f06a2143208ec39d075d042e0b384e1000a030c17882d5000e00ec4b4800b021605cc02283550f76044407a87bf059d042e19087910bce1b5c3dc85ef0b7e17a4364810b023a0ba21fdc08710f90fde12483f4831f13840c743f58e72260438d82208753092413a836781321b941adc6b704410d161248934860b092445142fd849205e410c42f585ea0c143cd812485eb016c174c79b01690a960b98035008a0a94014429780ea219a0c6c277007a1384003803b001605cc02287bb0f66063407a8097052e00a20f7c13503dd0a963df82a4831f001c01d800a8243063c1ff40c1849e)) (q (ReplayFast.packedGroup 6 0x15142a842d18c26192c1a0824f0a79024600180910d150aee366851d0b0e17f41a141b180fe132423088350c1e182436586dd0ef606c4142409181221a4200dc24500350ace19f81c48123095c0484297825e14a212bc4470f06180c36586f1050a04bc32287af02ef057c0ae88c6812300441d08091049e091431386130c2a132422381e30f06201c1b2409180220244313864f068214f43518177019218f20bbc5d312d2050c13580e7006a0d7400540c9810a00ec2d6860f106a11f423d84d109a6082428e8587050a04b42b6829106de0c2201dc6cb0de200ea048c065088e00441d08783012214f418e83410c261e3c1b240918992111c3c185fd0b4e00441d086230c960d041b28371100e021424181e30612197414681c50ced0196230844709921dcc3c140038006092c008876f0cce019434f81230c6e024434d84a90a7a107c09088ef052d02461a9883880cb0194348866709aa092c00881230a8617dc30185fd0dae1c0c365859509f60a1422e846b08da05c4064809108560cfc41b81a5038a0614303865c812305c412586770c5e12a4210890104e2024447940c9864e0a3416880c90575019633384d5049620e430786090d961b7438585430c7a05c4138825680071dbc333824b0022019400186210d360d0429e400380ca1354125820500220e8417f817706820acc29e86770d46111c3c1800306c905de26a824b040a00441d086270706188c1b2883700061862032c4d50496004417f88390c121b740bb806507060cfc15941778d3e18843a8817680cb20e430486dd09aa092c1c1838d0cf61d44032438d907218242e287d7088e1a421c1c5430c4d020e229808309e10df6333811f0c5d0c861c5845b09e90a9e1538718863f184408fc38f023d099e25587c8842b09c40fa85d3063e099c10a84df01ea0df408681450ecd099e31582670ba60c7c0be821500160c8447f804904190c8e0fa83230c710dde0978514832f09ac0cb436d84a6054e0a9818886cf12a44668303054f107c15343658bee180c38186cb0ffe0d8e14281190a4d0d862e98113021a0114079800a86bb03cc190810c8363138c1ae812f0bda14a439888bd0b3217dc30183c908661bc40d881e7104d0c0600b85da811b023441a860f0c121bc436e86cd0602139a1abc83506a7183c30486cb0dba0d0e26484e3050a139c221812f11b50c8e2e988290fde05f400580f3064223fc086804900861d9c26f820c86430df41c6820d841a1374167431f8c5621ac43687ee86171f942da82850d9a045c02d42fb8c7205fc138822105f620a2091c13302450c0e19f8425098901c60f2807085eb0e3408942d1888e0a3427285fd0b4e171c468408386f60b3a039c21d034600d437f40038826111c14686e906e217f416885a70b8e0f7c23f83c70612020c039800285e30eb418442ef8e6e1ada159c42b0fe200f4246874b122500661a08179115e006214bc271052d00660bc842711aa0acc00c890a856705e421382b2832f1ff40cb810c85bf0b7c00842eb89560d0446a42df8d1e0d0448c868c85a30a34223842f07c90b3641a881909710196032862e821709c408541778c6e01960b881768037065421084ab1232107c2008065003602fa159c91711a90046008868884af18f404882210e72217c31e41ab83ea06aa008c2ff00221a44006861d09921b82120c5f101f31b2c38540ef8a261f9a008c689059a090400880c106ca01e438385890b7e04dc077401184820b3400880f906ae0d8415984d510c2160c381884b05dd06be0d7825685671dbc33340f9826e1dbc33388610646160c2c487030b7e135415940ef86460ecc07785830b0a1c0c36483230fce0b4407c42a583e608f410d411d83e608f43ab401185be0a9431d8365048201e409b832305d6183c304860d0a421b242df80cf0616047444d801085d70a9416f863b06ca090403c813706460bac2c285890d9216fc3f382b381de047415982ef916e13ea175c70b0c750a96120813706460a9216fc507104610643d942d5884e115c40a42a5923e17bc2df80ef0bce1c0c15982a4859b031c32242bd84ea1ce4415429784961fd2105c3cd057a10ea0d3c45f0b3504c62138130823f136c3bc40f989f60a5c27e40c781f2047c063800d0c3619fc34384c910c222d42c1858507361c0c2b186dd09f61e0c2ea842d05b2166c464815b034d073e22685db00da22720d3c43f099220d4223868310761a02091c371024503e6063811f001a1874166800d0c3a01fc2828699099203e432c86cd0ac2147438185fd034313ec234878281f3132446288c10d2622b434a40c78cfa047c00682d50c3e031c13b80f8818f003416a861f023e03e4063866910a2212426a81e50ac204bc2a4870304aa13f41a8885c81f318d441f81a1050a19642c185850e06158c413847d106a0f4c34a40c781f20c741938673039e14742c38285034e031c2f18658839f01fc36681c50cb103e607e84db03fa073c2b785cd0a7e182407c41cf81fa01fc27085630d921f8441387af0906079c0f4815b0f8a0b5c0e78017069214442d78376834f0c740e240f98c6a136c0fe82df0cb21ee405880b3041604ac0d3838301ea0ba407c84f28417078c26d807f034e0d241c180f506a608bc42b82d7041617cc2d686f10e81069e26d85d3034d) (ReplayFast.packedGroup 6 0xa342f385f10c261c0c36586f10f02174c05f4215842a18aa105c4ad0415022e253808a857712b415d40ed894e03b2041c4c90105042e135810a80e7092403942d78dea095a105c41d04150b1637a83e2857b09ac1b04031849200c215dc41d08050106135835c806700cc0204247848e0baa0fec27703f90ade13782e8839b09b40e642af83f61e1a049c0930e450ab619d87a0841b09ac1064271884a0f9a051c27101450486254812080430b9401040bf8c220a140958527017e2134035847d04110a3611e82bd020d019e26d84e100ce0e3c003406789b61e040fd828d0c6e0e2c1bd8457059e06ec1e7826301f610f4033857f08cd001e0038581019325a43fe4017802e0424001801103560324144c4db04da0a24155c243080a1aac3fc895e854f192411fc0810c9506ae20280030c4a103420886230c4202061e6875c802f042412f84db0006004406484b30bce17c42f485ef0e061bc4364859703560214104847d106a13ec236826d0de2021410481e70906083c3658285025a012c28c89950aae164401d8163001e020400b823e81031a6c0408997055e19d20d5c26d03561912144c85702ea0e2c1bd81cd059d08be117836f05220bc2064c24309b609b41fa864d0f020a9c350846701921a7442b845707160dec14482ce854f179412181fb032a12b44a7847701761da211fc85706aa0c220d5c23f05de06aa12fc0030c4a12cc2f886cb050a04b428a825f023a184a14ec1fb09b618440918621071e09bc43d81d711d2229a146c8570c6d01d603a826783d2082212fc085096617c42f486f10d92082404084830b4a0c1a040c08106020822111c47b0445023604184fd10aa023212bc1330fd908e6179839e84530a1414b80c503da089a059c011074201e40e880b30a5a16cc42d84fd04520dbc3f34187865212d42f486c90bce172c36b8461081a0b34359847d08f6061c11387e3016601f4111c2d7114907460998079019504662f385f10dae1b2c378830a802b00441d08461081a12cc2f385f10e061b2c37884fb09fe0a1423e8119002a0822084c1090d21034e20684b30bce17c406986cb055a0a142c78994834b13fc0d0c4d3073d04262648109031b000c3474139883a21ca091c623031a188208fc83507862372085c5d31242097c43d81b50376002c35c82cf008a0bd2084c0d101e211bc27240f18bee1c0c077c46b09f5034626484b30bce1c0c27d84690d7d02fe07881d0815b18ec085864c810713442698082811b0d2c27e408388f603ba015c5e70bd21c0c36e81a080370c8c33640038056000c00882ff0036140c08f82b7054e1a3200dc6910106023403f801b0576195a00dc083018600ac00d8010811b0044001802b01060234125864f0c96109c1d08175079a20ec1f5843f05c61e0c45485f7025e1c0c28c87ff08a216dc1678349073d023617f83670d46192c09182fa810700ac001801105fe020c31380ad0d45020e17f8011000600ac046808303c6109c1d084c9100e02fc1e683650f0610fc3e640bf884e0e8431183650682093c3c188d5087e0aaa041c2d102720064041408d811a197430a80ad849e0d9a046c24505d6020e1b386228057000c21380110056018628184570f7a1d72015c0d1017e00ac12782450c4e1854264808c805700ac0088003017e08141f88427056a0e8417f81090106189c33d807106821dac01e86c50cce0b1414e83bb01ca039c030800b0ba602b2084c3f1084e0ad408486150ca60d043b5803d058a0eec07280e700c223a4457410985660bac30c402b8056034605f80d10d2100ae05f802b049e091431380830c2900ae01580bf0d22020e26488350c1e1b2c3788577061500ae15b8003084e004417f80830c2a0d0446a81750056245a05fc003002202fc084822282cb140c12581b1061d042628182b7061e191205fc109017d04ee213824b02f20692084c69109920d5a05fc00300220bfc09c864500321872041c00300220bac30e40038d16020c00180bf0212047e00885030ce20cfc412868c8213004408f813b064e01fc14685010ade195c0f185e30d9a059405985690ace147c2e484130fa2057c084413b8022140c34687890c3a10841a084be823f140c133801b80361a3205fc003010602fc008813b0a06047c3338851134e158208fc11f002104ee28183a1063e1dac03880c906f902fe001808308160a3419085010ade173405f83c30cae207409d87b9030e057c3f140bf81060a3400880030642140430485cd0186140c25582450fbe12ac1f88839103a199c0c2896b09b607ec11c80bf04ae20f2190c32100210c7e28183a100e2199c064831e8643140c1d080710cce047e064811f0c65020e041800284af10dc1ec42238c8a19c412581b188561ca2041c0110a061914125875704e60c84249808309dd04e6127824b0c2503b636b8703044613ec0c2845d0801034626481b1106a18144284091888e1e0c301803b06c9000e00180110122199c26a80ed0d3e19240f281391092214409785610a3a152438185fd04aa13ec3ff835101a104e61d0862100e20d04127853d0d3503b607682570d2103b600883a101da189c3278341049e01c429e86a281db135400883a1088e019427285f70c06152438186cb0de21ffc142811905a21b8c0f28075010a095409c835101da)))) (q (q (q (ReplayFast.packedGroup 6 0x13540f28561026604bc2a487030f2a095427d84fd06a20a5c22f85468037005c00d80070c82135400f849f065212d400882cd0bce17c42f483a10c961b5c38186cb09f613f4385845d00ce008c09780c5052e14643c6806f0b6e18fc25681950e02192411c81f08047001c027801f8036012a00bc01b002e001c038801f093e0ca425a80110be21b2c033806b00fe18a41c787a30579007e37a80710036005c00380c305fe0044001863b071e09bc26d85d3003e0104011800a8083080c079887b04c607540dd86b90506043c02081290092018c167402384de05cc02281cd0396074c0da845b0d720adc167401f871e09bc26d8581003e0514021810f022603cc12d80ab004617ea00fc26f03f6248426d887b0ba6042c40b800b1042007a027c49f06521fb2025c64d00061294253863f07a6192a00dc04b093e001c19484b50bce006c00b807100ce01ac2f886cb04e601f438185490dae004411482a5009e18ac328838f09aa20e40b8886b0ebe13ec32e821f001611740f080a30386077c07481ae80e3012c24f80070652095a00dc0170096006c033800700fa127c19484b50be21b2c2f386d700220a14035812b018a01c411381ed052d01c6083823d04d207d410f86b70c5603cc1c7810c80cf001c24f8329096a17c42f387030bd21b2429080110742005c270808c8037006c0fa804b093e001c19484b50bd21b242f885210bce1c0c0e880af0166195c11e84ad11e9006e00b826903ea0944025849f000e0ca425a85e90d9200441d0806700e208f410a801b093e061a038c21b0e7201ac41480830599019e025849f000e0ca425a85e90d9217c429085e70e0602cc025849f000e0ca425a85e90d9201e42f885210bce1c0c00b811d0cba118416684ff10aa088a02fc1710fdd012e025868f0476000a025c3470319005e37a8108800f1bd4003401587fa2462003c109002a01d400385830b0a161c36b85490e06158c2f580170966019c206805e802f000c312863b075201c4326400780ea005400883a10212000c319838f04ee001c0a1801700ce025c02580ad03c6199c26a8099010e183c2b085790b19026626a80ee8097042400180110742005403a8067002e1e7c08c804a810f1c0c36b8285010e149a025c0750212000c00883a1002a18cc00b806704ee001c04b879f0bce1c0c36b804b0c81025e1828099049207e41ad40178c6609dc0648016800f04240018625000e1034208862301021882003c0750c2e001c30a80030c4a00441d0879f0bce1b5c381804b8c0e1e34427804a80eb18740088109000e025c00a863280971c0c02585190a5a15742db853b00ea062400080b4812f050c1c7818f012e0af2043c117109a11f41134015802a063403380870b06161c36b85490e0617ac25a832501a6017e33381eb09aa1e34042884f0aba0b7412a805f0169021e00a82850cce04b4033818d03d6135404385e70966103423584fb0c1e15dc2bc878d04aa021402f855a810f1b5c2a48703132a156441c808583d613541b68606802b042400a85850b0e158c2f5818d096a12cc0338085024e1912042c41103ea09a42d282fd0d15019e0038656802b001c0338085050a04b404380150c1e1bc43668656802b00441d0801508d613fc27d84d310b900560428007021200543cf85f10de21b3432e803b0102196a043c12d010a001c00883a10212000c32f81e310f21b344ca85290a3215842b386f10a7215642db86d70e06172409288b9010e11ac27f81a109f5021e38180750d420624040814d02aa1a741e284d30909019e142812d00ce0424136864503ea1aa203ac461034a20d2033c003021209b400b84db000e004430a861303ea05c410f81cd00d61b1c42b84f30c4210fc22d894308220b3c2f385e906921c0c36485c5045d005e31283f70c99001e05f8017000e019c2c185850a921c0c2b180eb00e301d433384d503ca1b8c3ce84fd04a60954043814f00e103ae0848633127a1912040c41d0101019e00883a1002e001c03380c9850a03ac33340ad880a103420882a680cf001c00b80bf00220e840848003015a019c30585eb0c661e7c49e8405081a08fc1554067823a190426a81aa800f02fc00b81090006004400380c90b0e17ac3cf826d0822019a064c109002e03241368011000602fc00384db07420a2425985e70be21c0c3788633071e0abc3c0836300a21e4c40087fc8193004408480bf002e136c231826d0c52174c2c0838f0191001e26d84e10c760e3c137800681d7149c1b184d503ca13f42bd811480e3046c13e4017817e005c03885830b0a161c38185630bd603ac333883905bd03ae3cf8667081a104420b80eb128a1912075c68d0ce21a2c0ca871c80e302fc121801700e203ac20282ab02ea06b4105803d101103ae3cf85f10de203ac04286e30ccd03ae084811d0c8901c60848017050a04b400883a10006199c26a811d0c9a0794042807104121a842b08569095a06542a4870304aa13ec08180eb02021174234846d116e1c0416d82910d3902fe00883a10006189405f812304be169425a425f8c2e13542f385f10e061b2c0d5c36309f9048e08481ab04be042205fc0030c4a042400880170c220e3c13780bf080a1034208829d0246188413c884508c902fe08480170c2209bc008838f09b6000c31283a10f3e) (ReplayFast.packedGroup 6 0x1f743b6869100fe028c3334031805e10ac00d850500620ce4263824b0c8900c600b86430d0e1a0444f8030803700bc00d86f5000600fc031867c807f00bc19f801b0a062094002803f040a015c1c3842b056612fc245848706261b0c143843f00e6199c26a80590cb61974203811e80af006c01f86f50006001413b8631009609b4333401b8d2200fc264802f0082006c04b85f70e06180c37882b308560cfc41a817500ae17fc32e806b0d99006e348802f0566001401f807f0cce006c42c868b0b3a079426486f5088e150c2fb80f10a921c0c03082c680ff09ac319808700fe023432d40978f06175421f835504e101863ca84fb02ba06ca01fc64500de025c037803f0c89015e14c841b038e1d8201fc02f067e00fc14c80570422085c469830280af109419f890f0bfe084c181403f84ca199c348802f067e001412587f1106e122c46f803f0e1618dc00f8638807f13542c185850e061b7441c85430d3500be347809f008200fc002802f00ae018433382b10c8a02ac3448657014604dc16284a9030a2222055c2b11212028e344868d0de62182030c2d502ea008c14f813112b5015e017842700c200fa017c09f008200fc002802f00ae199c05580a301fa1a2409b854b0cad02ae26a86f505621a2443085830e0620e427d868d08ba065420040a38cae024632280870c65015e02b82b1014619c41e984210952136c34586890c8a195c09b82ed012218cc1ca826f09e610fc055843503ae125c0ed40ab85da104c21084a908020fe40c283c1117215bc2b985750b8a14bc2df83df08e20ec4145845f1061028e345867100ae104c26d86890c8a1a341768461012209b431981fd072a13cc21f84530a9a0b3c1cc85d6805f027c020803f000a140c19a802f048a02ac03980a30ccd02ae2548421097d028e1c383350cae0166281868b0c8a1a34025883900b2152c307815f02ba04bc470409f807e0104125809984e605c43aa870912e6088204bc24b02ca0cd401740918dea04dc03b807f00761c3c44e815f0b86183c1cd847d0bb60da40d384fa8117031c321407384da140c1c3882280e30b641ba403f807e1a3a032c021063100fe3488071000a00fc0488689009e066c322404f826e0d1c26488610cae160c2c281e3009e22a416287030dba2274009814d09f601b4288842d119d006e025801a80af01cc338403f80de01c4002803f00ae0194333804b084e0f343d28335056218cc090838900fb002c17c807880cb109c1e687a5056212a409081db0016137404f405780e201bc19a84270eda00fc032868c809704cc03b88428037079437a84c90b0616142a487030ac61b7412a87ff0dc61e0c3a7811b06a201b400d403f80de01c4002804b0cce191419a84270eda030c09d8179049606143f588d50152025424483eb0622002c0ab80db007e015c1de83990116195a025c097066a109c3b6863f094e012c26480990c9612a41e687a500fa160c38184fb08ba2404005809f85f2096204cc4c9106a183c365807d850a04cc314826b00f9025e19a842702f2092c0fa821d11aa223421f88b30f11012e26e84df12ce012a048c5051189013e0278860810f04cc03b819c80e301c4348407980f20c52041c0a5022501c63458075000a021c338808302be057415884c90cae111c00f80710f061a3428885f7016203b2043c075010e19c4002808302ba057c26486f50d12218445a858507361b743c188fd088a073a043c087008102360ae815f026601dc14285850ac61b741048783088a0d7c0f4844c810f0cd448c801f0d19020e22384130f060724163407f826601dc119828480eb1a4403a868a80fb174c19a838900fa0be411a800b014a05cc022855f022101f61c4871300f31d6c48140758082007c03a8645000a111c282889f10061a5203ac645066a092c29e868c80e70cb43444071888e0ddc454406f802e19f2033c29908521d1c0b385fe80871bb4005402389b6264200cc2a3013e0c6a002c68f000a187401180410086093c4a5842711aa1db424e800d0ea6019c325865d0d46006436b88b9030a10e2033c6450d22109c3b680658992195c458801880c70e1c28187cb091624aa025c49109ba137c4ae83128087010c30e80410dea0034011824f0d2200be28183870362012c017405989aa1bd43f280df0ac204ac1df404f8e661f92021c68b000a187402080430dea00341d080908087008c32486f5001a010c3278503070e093c0d886d90097122c24385648087007c16840418dea000c33e4031803e1a0a011c3410dea003200cc1e3099215842fb87e511961e0c0ad888a800b0014347824d0c3900561c983810419001600b80050c3a0054342865f0142129c006833700321a941c380588033187400b80150d0a001432f84a7001a0cdc050809d001a0cdc05088fb0d3a0064073853100ca1a840c9817100e5005630e8005002a008c006894b0f31008e050833d004623540bc890a80470cf405088fb062a006407383b70f8e1dac2468030803300f401a82e0802b005c30e80050caa129c006834107ee006429e86810d06007c1398686800b1a3c30e8017004601042558687002a251c34184a50009008e00b861d0046010619e80248047005434184a5001a091c340801f894a019200dc2d90591005e00d86f5002e001c33388511092)) (q (ReplayFast.packedGroup 6 0xa401b863301860f6c0038005004a191437a84b300aa00ec333405583ca13542f385f10a921b2c02e89928077026c049826b0ba6002c02282a102e624940e580590f5900a601b863301860f6c003809b000a00943228243063a04543c8805d0cce003404980d701b209ac2e9800b008a05cc04180c70051009601b86330dea001406181f300760d14003868b0d220094264831d0f5500de12180c3006e19140f9803b081e001a01dc087014201ba01bc005095e1bd4037803b0d1600f415880f1081a0154259831d022a03dc1b58667006e1a42006c2430eee1bd403481050e7e09ec0288039001a039405c811480d3090c3bb8069022a038c0708039016501a64bd82430172038c070803900d2049c16080ea817325ec3198005063a266a02ac6f5096603dc333806f0486034c05d808f0172038c02a806881a71bd425980f70cce17c437886cb00de090c06980bd01fe002c082803501ce003402881910bbe068c43188d281ff1bd425980f70bca199a07bc5f10de21b2c2f3854901fd034e12180eb0e7e0a1409580e501c200e403586e301a6199a075c00b020a07ba069c777130501a60ff877701a60144034827b091608da069c0f709ed02ce0918050807b00f405980d301d504f608a81110dd904ee06a83e88273214c2784037806e008c4298110809b092402640ed83ca179c2f885490d961bc412982850f3a1b8c036814f06ee004c28840eb81d602ec0764117822e0142098c4c901a3034441a404f89be03d4027412d85ee0484356410182ea001405f849f09b2135c26d8017059e199422a810101a220e205fc4d709b2257424780be809b05e40264073821e01ca094c11109e100c60878030824f0e840a44125827a1a22091c13f0d1104861bc8688823f0ee4344411d870a1a2208dc3890d1104660a18688822f05143444115866e1a22088c3870d11043e19986888063124426b84d90061042e0ba810082131b34103801302c5041e1e7807882070a6419d8724809f013c3b3810c80b7078c37a84b30f62025c2f385f10dae1b2c02d822681df0f44005407380e6025407740fb892a0fb2018c8850061019e19d806681a32064393405b81a2016a020c201037a0102004c009036e174c07d410182721a32039c0730d1903c6484868c8103020434640ef82de1a32076c1dd0d1903ae15d868c81d3106c34640df883a1a3206dc3f108cd03561e6868c81a70fc415a40d1822e0a12064c1e3012d031e186831101cd031613b86f8817f05d44b240b582d21d0a059c33b01a902c62f480af8dba17c4365808a815b00ac3c840ab899e17c40f584a30d9615dc2bc822504a6045415c81528107011404140a383b210c2031c6bf0896018a04fc377050901b60368266812f1bd43b1408b86e6022a033c06708521e9439d407985321bd43c283ed080a056c03c409183ee05aa046c49f01a100ae2648005093e00aa001c4af0005022e1af8285025a22f2043c1f3047a1dfa03fc6f50a1501e635d84b280eb0cc447240738df6106a031c4cf0966179c2f8834f0bd100360a3800c80c30cbc13040598702178202bc4510461014e0af88e2809f0444029810c80930a14239858a808f05c410f404183160562008c8ff00920832003c017000a186c0208631000e0ea43218011071e050c34083a1093e104425985e70be2046438186cb0de21954121836309fa1e4c27f84d504121184332806b032e1a0a020c0170c36010434082810c8600ee002849f082200ec0c140418d021a1c01fc005003f127c01f4011800a127c00680110c35001e002849f003e001424f80070d0e00fe264802f8822097200fc1090d01006e14c842902f20fac02c85fe800b1a3c001c02f003e12a4020801b0006015c19c87f1000a01cc34480910c8a078c1ca889d00d601fc18a401b803e12a4017804106721fc445d87dd007e0014027868900360a6420d817b02d2067c005827f05f20ed4495401b800a00fc00d83470d1601d434881e30992111c2a188a90bee180c078812f0dae1bc4163805b0d99006e00f802f008212a419c87f1007e00143308047003e12a4017804106721fc401f863f11761f7426087830c061bc400d865b0532106c45f819f076a09fa00dc01f095200bc02083390fe200fc31f84c10f06180c37886cb000a0a14097801b0a29007e030864500e6018c002813700c2007c01780410672000c048839500fe0c5403c806b0ba6268203fc39509220bdc0fe889109e501ce01f865680c700bc0018041003e015c3444061805e000c020833900c1007e020803f000a007c0318689009f1a440278644808f1964330804f0c7d007e017804106720ad4215801f0532011c15f80730916243c495819f076a131a039c299067210ac25f84c5076a067c397892a803f1a34345801f0d21018e01783390006018612583e10e121fc424686b5043101661e8897480af0cfc1c388810922135c26c803186260a4c167401b82ee2322001c031000a00fc001865704ee0242001c03f068e000c017803104d209d41258667003619f431983390a7a050200dc01b0d1100fe01781c5067201ba018c01b005e005c2828031084a23141a3803f01160ce43ee8299098e12fc15a82c3033e243a01fc02f0036141401880170e2e0ce433e4031803614140178005085600c437a80c70672) (ReplayFast.packedGroup 6 0x48420286d2801b011400680050006012c24c80170cfa01140fb81f9001600f402480348097005c33e8137009500f618e803d01d500d6002800306aa005c33e819901c204cc14285850dba139c348400380c21a4402281f50cce011400180170cfa07dc0fc800b12ea170414d892903e6018c34e865b12be00d2031c4cf008a07e40fb80170cfa002c24c875b063a1ea40024061808a07dc0fc800b002e19f44ba8929001b1384006405380c60392028c00f0c9d00e620b867b08221a7c01c801500dd00e620b867b08221a7c2068627017a003c07481790c9d00ce00386608053001424f84b30be21b2c2f387030a921b5c32088390e1608ac4ca861d0ab2001c042863e804300340108027808a1872010c00d0d16191400280070072195a006c69100a600340378021004e19c2010c04f0182255401980290252024418c831500420142014c493092200a2019c95500ca13d42fa803300a3047c078402780de013c060895500c2218430e802709e6124c24885f504360c6406e8050804f03040378955000a12bc01384910271009e0278319062a0b9c01082a901e2009c06e822080c3001424f85870bd6035c345400d80a61a44002849f12be08b4002895f04e601bc0308067059e02dc249800d0c3a03ac12084ba80cf135c229806480c301bc088800512be0b2c17b8875063a045425d82410c39014e029869080bb00140cc861c80a7014c03780550c3a092404c405583320012029c06f0d16043c0298005093e104425985f10d960444087827301f20284385861c80a7013c4d280e101f1014601080f0805b01ac4ba80cf0196052c016404b82660382022c00f0c8900c60188938805f16ac366400980b206dc004802f04c501060868632807709dc3194037808a18ca018c0a50c6500be07a8632804b03cc319401f83c60422004c201001100560568066801f003c0024011802e19f40ec896e801f066401886f5096a17c4365800f002e19f400f82d7050a18cc008812b02360054068866e802b174c1358905010600540054011802e19f406180bf005d003e37a806100a200ec0298633002e19f401880370dea12d42f886f100da17a436e801f07b6105c007844300aa012c2248041040e01ec0ad81d9004a0a8c284814b00160044333405180a601443194055888611f43c584e508960dd2029c03105ad014600b80310dea12d42f486dd01fa0d24221878308960dd4402404b80e21d3a01dc671002e19f401880370dea12d42f486dd003e043c3568953092a01ac03c8449087e236201bc355023603643cb4031803e005c33e831d065e00dc075401f80aa007c068807e803f00ec31980170cfa015400f8199023600c4028866e806301540cc80170cfa030c017804b0062257c331807f00a601d42f885e90902079c0f486cb0b8a0a3c288809e80ab00ec31980170cfa015448f805d0bd219ac36e826b0096174c34f89050f06005421f89250015015601d8633002e19f408d80550cd6014613585d3120a005400580450106029c028403b8d1601dc01d404b802e19f406184db005d00de01b81d901a6046c08e8633059e01dc083402f800a00bc1bf861d009610fc03e841100fe17c42f486f10b8a1494029c07f0be21bc403686cb00a6027a03ec02f06fe18744a8804b818a24ec0258632805f00bc03e86330c3a012e0258666805f09b405b82cf08a60194017896a816f0e440d4407d818a07f444840158406005202cc26b0c6500ee002807f0be21bc4365809f00da014c107402f85a60012007c4cd0dea00bc345803b0a3612d42f3800f00f617c437886cb069a0a140978377118e23242ed8150801f133437a802f0d1600ec25a85f10de201b42908449041e1b340f38509001e033c066812f016d00ee07580590c6600ec266834900fa139421f842902ea0fbc14a8057059d01f6075831d002e1bd42fe85eb0966207c20280d50cfa1d1c08d895702d201f202cc05906bd00ee37a832f007501c603886c080ab1bd4002805501cd024624c809081f30c54443809081ef0bdc08a8121062903c6089863281db0e0431940eb81861772069c6ad0146125406940e78966104434540e580061932053c1731245013e0538632802b005402740a3853200dc05140e3823218ca04dc09b0c65023e080885680cf0a64033808f05f2220a070c11b0c65036603b863281af10543db40d392de24e202ac05501a3135407640a382da028a054c0a912de125c3ed409583f202543ed40c7800e195a05ec0170d0d02ee1eb81b9087902e60bf89648123024410f817d1271013e0278010816b0f5c0c581bf02b102ce03580c8801b0284139875f001a087a056c495055a040a055c87f0a29015607b80548127001437a8130810f1bd40684069815a0012032c11109e5018e01a840d0155016607c860280a3049408b404180d6025a01ec29b01520c5a01dc4cd06b2146a012c0fb004900e6208805a806f043c0964035899e07ac251806280671244018810100c900b601687e280530c641738161043d009637a8319062601ac18e86e6801b045409e811110c60c6a003c2430186001437a80370c66009432280070d1601bc01e82b101e2103425980550cce024c00680bd0052002c0b483d10082014401c80b48053026c1218035054605ec01980510322068a003c0050822))) (q (q (ReplayFast.packedGroup 4 0x18c027802b00e1003e030800e8057018c025827300ea13cc00583110ebd007637a801c804b00ac00280250cc200e402d4025801e00ac01b8065004a00140238653082e1af421f8056804b01140f18049008600fc01280f7087e01ac0178782808b01a400240378cae003c01581e3000a01140ad803d00da24e401b40458382026c0028049008a00fc034c405011901160768517063a01a2007c02b001e1872021c15b022a00f4036852306aa010a01fc03f008a010201bc2070a46158c1aa85e9006e1e42010c0ef004101de054802080eb02540104015802a0082039c0a3004101c605c802080db06040104067813a0082032c1750041018e22b802080c30204010405782160082027c96f0041008e0118020809b023c010404b82020082012c13b0041007e012801e80930354010404781d20082022c0570041006e00d802080330064010404192ba008201fc3eb004100f60b48020806f1abc010403585320082015c64500561874010817f0142035406f87a50492013437e821c80571a4400286450056008448f879100e603aa012c3db004100262fa800901e2010401b802500150086345803f0041004611e8876801b269402780468013080400440038932005c33e804503ee07e40058005007a000c24b817d001a0a8c00883eb01da) (ReplayFast.packedGroup 3 0x1c09a840d094208aa007c0c700050006001801505fe003c3278033000e004440f85f10d961bc420687b1019202ac00985350aaa0224000801e802b001400e832b0ce2005400140118186000e00380030c3a04cc002806f081a009c012801109760c7400d80ea8023001c02a806f004200142f385f10e06148441c866f0022017c330897500e603ac016867a804b024c003400d800e001423e8086800701bc30e802500060032012c0070c3a003c02884c9000a017401280eb059900861398063005601d403b8020804b00d408780e100e60c6c0188312800f001c037400f92aa00ec026400780c2003c00380248057)) (q (ReplayFast.packedGroup 2 0x2c05980330006001c40f85e9001202bc04d400b8116193a004c009000e000c000811101ee045418d8041110e224c09e80190016012c01e80b501b602ea004c00f000e103425084b300b6000c00081150c9e014c058864101c2038c02c8008800300040108010802709240334011802a1a42000c0050002) (q (ReplayFast.packedGroup 1 0x4540094007800e0024035840d0016003404b400b8016000c003840d0012026c0008111004600a2005c003000e002404d840d103e17c42f486cb0dba) (ReplayFast.packedGroup 0 0xb867d000a001c00180a10002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478241 : (runProg 6 (evenMask 217) (s2478241,get4 s2478241 0) p2478241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h28 h30 h31 h32 h43 h56 h58 h63 h107 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3923 u43 43) u107 107)
  have u67 := (R (R Z3924 u43 43) u107 107)
  have u84 := (R (R (R Z3991 u20 20) u43 43) u107 107)
  have u86 := (R (R (R Z4009 u22 22) u43 43) u107 107)
  have u33 := (R (R Z4087 u43 43) u107 107)
  have u97 := (R (R Z4088 u43 43) u107 107)
  have u39 := (R (R Z4116 u43 43) u107 107)
  have u103 := (R (R Z4117 u43 43) u107 107)
  have good : Claims4 f s2478241 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z1279 121),Z2645,Z3878⟩,⟨Z457,(R (R Z1603 u96 96) u127 127),(R u57 Z2927 57),Z4134⟩,⟨Z654,Z2124,(R (R u63 (R Z3236 u31 31) 63) u64 64),Z654⟩,⟨(R u86 Z909 86),Z2362,Z3613,(R u86 Z909 86)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1340 u122 122),(R u84 Z2682 84),Z3954⟩,⟨Z482,Z1756,(R u57 Z3001 57),Z4159⟩,⟨(R u71 Z736 71),Z2235,Z3339,(R u71 Z736 71)⟩,⟨(R u84 Z1012 84),Z2435,Z3677,(R u84 Z1012 84)⟩⟩,⟨⟨Z284,Z1424,(R u56 Z2754 56),Z4018⟩,⟨(R (R Z545 u67 67) u107 107),Z1867,(R Z3100 u122 122),(R (R Z545 u67 67) u107 107)⟩,⟨Z795,Z2268,Z3434,Z795⟩,⟨Z1064,Z2488,Z3763,Z1064⟩⟩,⟨⟨(R u65 Z415 65),Z1496,(R u63 (R u56 Z2811 56) 63),Z4048⟩,⟨Z595,(R u101 Z1936 101),Z3158,Z595⟩,⟨(R (R Z885 u20 20) u22 22),Z2340,Z3563,(R (R Z885 u20 20) u22 22)⟩,⟨Z1235,(R Z2563 u58 58),Z3835,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2649,Z3882⟩,⟨Z462,Z1723,(R u121 Z2936 121),(R (R Z4140 u43 43) u107 107)⟩,⟨Z694,(R Z2142 u58 58),Z3317,Z694⟩,⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z2368,Z3618,(R (R (R Z940 u3 3) u20 20) u23 23)⟩⟩,⟨⟨Z87,(R (R Z1366 u28 28) u31 31),(R u84 Z2689 84),Z3962⟩,⟨Z486,(R Z1761 u97 97),(R u121 Z3027 121),Z486⟩,⟨(R u71 Z751 71),Z2239,Z3384,(R u71 Z751 71)⟩,⟨(R u84 Z1020 84),Z2442,Z3712,(R u84 Z1020 84)⟩⟩,⟨⟨(R u86 Z293 86),(R u84 Z1434 84),(R u56 Z2765 56),Z4028⟩,⟨Z557,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u63 (R u57 Z3106 57) 63),Z557⟩,⟨(R Z808 u96 96),Z2276,Z3445,(R Z808 u96 96)⟩,⟨(R u86 Z1121 86),(R u57 Z2499 57),Z3780,(R u86 Z1121 86)⟩⟩,⟨⟨Z436,Z1533,(R u56 (R u24 Z2863 24) 56),Z4058⟩,⟨Z599,Z2011,(R (R (R Z3184 u30 30) u58 58) u64 64),Z599⟩,⟨(R u84 Z894 84),Z2344,Z3569,(R u84 Z894 84)⟩,⟨(R u57 Z1245 57),(R Z2589 u122 122),Z3859,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1325,(R u56 Z2658 56),Z3939⟩,⟨Z472,Z1729,(R u121 Z2940 121),(R (R Z4145 u43 43) u107 107)⟩,⟨Z703,Z2161,Z3322,Z703⟩,⟨(R u84 Z948 84),Z2372,Z3651,(R u84 Z948 84)⟩⟩,⟨⟨Z178,Z1385,(R u37 Z2716 37),Z3971⟩,⟨Z496,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),(R (R Z3073 u58 58) u64 64),Z496⟩,⟨(R u32 Z768 32),Z2243,Z3390,(R u32 Z768 32)⟩,⟨(R (R (R Z1044 u5 5) u22 22) u23 23),(R Z2460 u64 64),Z3746,(R (R (R Z1044 u5 5) u22 22) u23 23)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1447,(R u86 Z2786 86),Z4034⟩,⟨Z574,(R u37 Z1906 37),(R u63 (R u57 Z3116 57) 63),Z574⟩,⟨(R u1 Z821 1),(R u37 Z2291 37),Z3469,(R u1 Z821 1)⟩,⟨(R u86 Z1127 86),(R u121 Z2523 121),Z3791,(R u86 Z1127 86)⟩⟩,⟨⟨Z446,(R u86 Z1543 86),(R (R u56 Z2880 56) u64 64),(R (R Z4106 u43 43) u107 107)⟩,⟨Z628,Z2064,(R Z3207 u122 122),Z628⟩,⟨(R u86 (R u84 Z901 84) 86),Z2348,Z3575,(R u86 (R u84 Z901 84) 86)⟩,⟨(R u57 Z1253 57),Z2594,Z3864,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1336 u122 122),Z2675,Z3948⟩,⟨Z478,Z1752,(R u121 Z2944 121),Z4151⟩,⟨(R u7 Z714 7),(R Z2168 u122 122),Z3328,(R u7 Z714 7)⟩,⟨(R Z969 u67 67),Z2382,Z3663,(R Z969 u67 67)⟩⟩,⟨⟨(R u84 Z184 84),Z1391,(R u101 Z2736 101),Z3975⟩,⟨Z520,Z1841,(R (R Z3077 u28 28) u64 64),Z520⟩,⟨(R Z780 u8 8),Z2263,Z3425,(R Z780 u8 8)⟩,⟨(R u86 Z1056 86),Z2480,Z3758,(R u86 Z1056 86)⟩⟩,⟨⟨(R u71 Z369 71),Z1477,(R u86 Z2798 86),Z4043⟩,⟨Z581,(R u37 Z1913 37),(R u121 Z3137 121),Z581⟩,⟨Z859,Z2332,Z3501,Z859⟩,⟨(R u71 Z1172 71),(R Z2537 u97 97),Z3827,(R u71 Z1172 71)⟩⟩,⟨⟨Z453,Z1590,(R u57 Z2923 57),Z4111⟩,⟨Z644,(R u121 Z2100 121),(R (R u63 Z3232 63) u64 64),Z644⟩,⟨(R u84 Z905 84),Z2356,Z3589,(R u84 Z905 84)⟩,⟨(R u121 Z1271 121),Z2641,Z3874,(R u121 Z1271 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u121 Z1280 121),Z2646,Z3879⟩,⟨Z458,(R (R Z1604 u96 96) u127 127),(R u57 Z2928 57),Z4135⟩,⟨Z656,(R Z2138 u58 58),Z3302,Z656⟩,⟨Z910,Z2365,Z3614,Z910⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1362 u28 28) u31 31),(R u84 Z2683 84),Z3955⟩,⟨Z483,Z1758,(R u57 Z3003 57),Z4160⟩,⟨(R u71 Z739 71),Z2236,Z3341,(R u71 Z739 71)⟩,⟨(R (R u84 Z1017 84) u88 88),Z2436,Z3707,(R (R u84 Z1017 84) u88 88)⟩⟩,⟨⟨(R u86 Z287 86),(R u84 Z1428 84),(R u56 Z2755 56),Z4025⟩,⟨Z546,Z1868,(R Z3101 u122 122),Z546⟩,⟨Z797,Z2269,Z3439,Z797⟩,⟨(R Z1075 u69 69),(R u57 Z2490 57),Z3764,(R Z1075 u69 69)⟩⟩,⟨⟨(R u65 Z418 65),Z1498,(R u63 Z2817 63),Z4053⟩,⟨Z596,(R u101 Z1937 101),(R (R Z3179 u58 58) u64 64),Z596⟩,⟨(R (R Z887 u20 20) u22 22),Z2341,Z3564,(R (R Z887 u20 20) u22 22)⟩,⟨(R u57 Z1239 57),(R Z2565 u58 58),Z3841,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z1312 u28 28) u58 58),Z2650,Z3883⟩,⟨Z467,Z1724,(R u121 Z2937 121),(R (R Z4141 u43 43) u107 107)⟩,⟨Z699,(R Z2143 u58 58),Z3319,Z699⟩,⟨(R u84 Z944 84),Z2369,Z3619,(R u84 Z944 84)⟩⟩,⟨⟨Z141,Z1378,(R u84 Z2693 84),Z3963⟩,⟨Z490,(R Z1763 u97 97),(R u121 Z3029 121),Z490⟩,⟨Z758,Z2240,Z3385,Z758⟩,⟨(R (R u84 Z1021 84) u88 88),Z2448,Z3713,(R (R u84 Z1021 84) u88 88)⟩⟩,⟨⟨(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u23 23) u39 39),(R u84 Z1435 84),(R u56 Z2767 56),Z4029⟩,⟨(R Z569 u28 28),(R u101 Z1891 101),(R u57 Z3110 57),(R Z569 u28 28)⟩,⟨Z811,(R u37 Z2278 37),Z3446,Z811⟩,⟨(R (R u86 Z1123 86) u88 88),(R u57 Z2503 57),Z3784,(R (R u86 Z1123 86) u88 88)⟩⟩,⟨⟨Z440,(R u86 Z1534 86),(R u56 (R u24 Z2866 24) 56),Z4059⟩,⟨Z609,(R u56 Z2025 56),Z3200,Z609⟩,⟨(R u86 Z895 86),Z2345,Z3570,(R u86 Z895 86)⟩,⟨(R u57 Z1248 57),(R Z2591 u122 122),Z3860,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1326,(R u56 Z2659 56),Z3942⟩,⟨Z473,Z1749,(R u121 Z2941 121),Z4147⟩,⟨Z704,(R Z2164 u122 122),Z3324,Z704⟩,⟨(R u84 Z950 84),Z2373,Z3653,(R u84 Z950 84)⟩⟩,⟨⟨(R u84 Z179 84),Z1388,Z2722,(R (R Z3972 u43 43) u107 107)⟩,⟨Z499,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z3074 u28 28) u58 58) u64 64),Z499⟩,⟨(R u32 Z770 32),Z2260,Z3412,(R u32 Z770 32)⟩,⟨(R (R (R Z1046 u5 5) u22 22) u23 23),(R Z2461 u64 64),Z3754,(R (R (R Z1046 u5 5) u22 22) u23 23)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z1469 u30 30) u31 31),(R u86 Z2788 86),Z4038⟩,⟨Z576,(R u37 Z1907 37),(R u63 (R u57 Z3117 57) 63),Z576⟩,⟨(R u1 Z823 1),Z2325,Z3488,(R u1 Z823 1)⟩,⟨(R (R u86 Z1128 86) u88 88),(R u121 Z2525 121),Z3801,(R (R u86 Z1128 86) u88 88)⟩⟩,⟨⟨Z447,(R u86 Z1544 86),(R u57 Z2919 57),Z4107⟩,⟨Z631,(R u57 Z2070 57),(R Z3209 u122 122),Z631⟩,⟨(R u86 (R u84 Z902 84) 86),Z2349,Z3577,(R u86 (R u84 Z902 84) 86)⟩,⟨(R u121 Z1265 121),Z2607,Z3866,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1337 u122 122),Z2676,Z3951⟩,⟨Z479,Z1753,(R (R u121 Z2945 121) u122 122),Z4153⟩,⟨(R u7 Z720 7),(R Z2169 u122 122),Z3331,(R u7 Z720 7)⟩,⟨(R u84 Z999 84),(R u63 Z2385 63),Z3665,(R u84 Z999 84)⟩⟩,⟨⟨Z185,Z1392,(R u101 Z2740 101),Z3977⟩,⟨Z522,Z1844,(R (R (R Z3078 u28 28) u58 58) u64 64),Z522⟩,⟨Z785,Z2264,Z3427,Z785⟩,⟨(R u86 Z1058 86),Z2481,Z3759,(R u86 Z1058 86)⟩⟩,⟨⟨(R u1 Z389 1),Z1487,(R u86 Z2799 86),Z4044⟩,⟨Z583,Z1931,(R u121 Z3138 121),Z583⟩,⟨Z864,Z2333,Z3503,Z864⟩,⟨(R u71 Z1174 71),Z2541,Z3829,(R u71 Z1174 71)⟩⟩,⟨⟨Z454,Z1591,(R u57 Z2924 57),Z4112⟩,⟨(R Z647 u69 69),(R u121 Z2109 121),(R (R u63 (R Z3233 u31 31) 63) u64 64),(R Z647 u69 69)⟩,⟨(R u84 Z906 84),Z2358,Z3591,(R u84 Z906 84)⟩,⟨(R u121 Z1274 121),Z2642,Z3875,(R u121 Z1274 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1288,Z2647,Z3880⟩,⟨Z459,(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),(R (R u57 Z2929 57) u58 58),Z4137⟩,⟨(R Z678 u30 30),(R Z2140 u58 58),(R (R (R Z3314 u96 96) u120 120) u127 127),(R Z678 u30 30)⟩,⟨Z917,Z2366,Z3615,Z917⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1363 u28 28) u31 31),Z2687,Z3957⟩,⟨Z484,(R Z1759 u97 97),(R u63 (R u57 Z3010 57) 63),Z4165⟩,⟨(R u71 Z745 71),Z2237,Z3351,(R u71 Z745 71)⟩,⟨(R (R u84 Z1018 84) u88 88),Z2437,Z3708,(R (R u84 Z1018 84) u88 88)⟩⟩,⟨⟨(R u86 Z290 86),(R u84 Z1429 84),Z2758,(R (R Z4026 u43 43) u107 107)⟩,⟨Z547,Z1869,(R Z3102 u122 122),Z547⟩,⟨Z799,(R Z2270 u107 107),Z3441,Z799⟩,⟨(R u86 Z1112 86),(R u57 Z2493 57),Z3776,(R u86 Z1112 86)⟩⟩,⟨⟨(R u65 Z428 65),(R u86 Z1531 86),(R (R (R Z2856 u103 103) u120 120) u127 127),Z4056⟩,⟨Z597,(R u101 Z1938 101),(R (R (R Z3180 u30 30) u58 58) u64 64),Z597⟩,⟨(R u86 (R u84 Z891 84) 86),Z2342,Z3566,(R u86 (R u84 Z891 84) 86)⟩,⟨(R u57 Z1242 57),(R Z2567 u58 58),Z3854,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1313 u30 30) u58 58),(R u56 Z2652 56),Z3885⟩,⟨Z469,Z1726,(R u121 Z2938 121),(R (R Z4142 u43 43) u107 107)⟩,⟨Z701,Z2154,Z3320,Z701⟩,⟨(R u84 Z945 84),Z2370,Z3620,(R u84 Z945 84)⟩⟩,⟨⟨Z156,Z1381,(R u37 Z2703 37),Z3964⟩,⟨Z491,(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),(R u121 Z3040 121),Z491⟩,⟨(R u32 Z761 32),Z2241,Z3386,(R u32 Z761 32)⟩,⟨(R (R u84 Z1022 84) u88 88),(R Z2456 u64 64),Z3715,(R (R u84 Z1022 84) u88 88)⟩⟩,⟨⟨(R u71 Z321 71),Z1436,Z2770,Z4031⟩,⟨(R Z570 u28 28),(R u101 Z1892 101),(R u57 Z3111 57),(R Z570 u28 28)⟩,⟨(R u1 Z814 1),(R u37 Z2281 37),Z3449,(R u1 Z814 1)⟩,⟨(R (R u86 Z1124 86) u88 88),(R u121 Z2516 121),Z3786,(R (R u86 Z1124 86) u88 88)⟩⟩,⟨⟨Z443,(R u86 Z1535 86),(R u56 (R u24 Z2869 24) 56),Z4060⟩,⟨(R Z621 u5 5),(R u56 Z2028 56),(R Z3205 u122 122),(R Z621 u5 5)⟩,⟨(R u86 Z897 86),Z2346,Z3572,(R u86 Z897 86)⟩,⟨(R u57 Z1250 57),(R Z2592 u122 122),Z3861,(R u57 Z1250 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1328,Z2661,Z3943⟩,⟨Z476,Z1750,(R u121 Z2942 121),Z4148⟩,⟨(R u7 Z707 7),(R Z2166 u122 122),Z3325,(R u7 Z707 7)⟩,⟨(R u84 Z952 84),Z2374,Z3654,(R u84 Z952 84)⟩⟩,⟨⟨(R u84 Z181 84),Z1389,(R u101 Z2729 101),Z3973⟩,⟨(R (R Z515 u3 3) u43 43),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),(R (R (R Z3075 u28 28) u58 58) u64 64),(R (R Z515 u3 3) u43 43)⟩,⟨(R u32 Z774 32),Z2261,Z3415,(R u32 Z774 32)⟩,⟨(R u86 Z1051 86),Z2475,Z3756,(R u86 Z1051 86)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1470 u30 30) u31 31),Z2796,Z4041⟩,⟨Z577,(R u37 Z1909 37),(R u63 (R u57 Z3118 57) 63),Z577⟩,⟨(R u1 Z827 1),Z2329,Z3491,(R u1 Z827 1)⟩,⟨(R u71 Z1169 71),(R u121 Z2529 121),Z3823,(R u71 Z1169 71)⟩⟩,⟨⟨Z450,Z1545,(R u57 Z2921 57),Z4108⟩,⟨Z635,(R u57 Z2074 57),(R Z3210 u122 122),Z635⟩,⟨(R u86 (R u84 Z903 84) 86),Z2351,Z3578,(R u86 (R u84 Z903 84) 86)⟩,⟨(R u121 Z1268 121),Z2615,Z3868,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1338 u122 122),(R u84 Z2677 84),(R (R Z3952 u43 43) u107 107)⟩,⟨Z480,Z1754,Z2999,Z4155⟩,⟨(R u7 Z723 7),Z2223,Z3333,(R u7 Z723 7)⟩,⟨(R u84 Z1006 84),(R u63 Z2392 63),Z3666,(R u84 Z1006 84)⟩⟩,⟨⟨(R u84 Z187 84),(R u84 Z1422 84),Z2748,Z3978⟩,⟨Z525,Z1853,Z3095,Z525⟩,⟨Z788,Z2265,Z3428,Z788⟩,⟨Z1060,Z2483,Z3760,Z1060⟩⟩,⟨⟨(R u1 Z392 1),Z1489,Z2806,Z4045⟩,⟨Z591,(R u101 Z1932 101),(R u121 Z3149 121),Z591⟩,⟨Z873,Z2335,Z3505,Z873⟩,⟨(R u71 Z1175 71),Z2554,Z3830,(R u71 Z1175 71)⟩⟩,⟨⟨Z455,(R (R Z1601 u96 96) u127 127),(R u57 Z2925 57),(R (R Z4132 u43 43) u107 107)⟩,⟨Z652,(R (R Z2112 u97 97) u107 107),(R (R u63 (R Z3234 u31 31) 63) u64 64),Z652⟩,⟨(R u86 Z907 86),Z2359,Z3593,(R u86 Z907 86)⟩,⟨(R u121 Z1276 121),Z2643,Z3876,(R u121 Z1276 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u56 Z2648 56),Z3881⟩,⟨Z460,Z1712,(R u121 Z2935 121),Z4138⟩,⟨Z681,(R Z2141 u58 58),(R (R (R Z3315 u96 96) u120 120) u127 127),Z681⟩,⟨Z932,Z2367,Z3616,Z932⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1364 u28 28) u31 31),(R u84 Z2688 84),Z3958⟩,⟨Z485,(R Z1760 u97 97),(R u63 (R u57 Z3012 57) 63),Z485⟩,⟨(R u71 Z748 71),Z2238,Z3382,(R u71 Z748 71)⟩,⟨(R (R u84 Z1019 84) u88 88),Z2439,Z3710,(R (R u84 Z1019 84) u88 88)⟩⟩,⟨⟨Z291,Z1430,(R u56 Z2764 56),Z4027⟩,⟨Z553,Z1870,(R Z3104 u122 122),Z553⟩,⟨Z802,(R Z2271 u107 107),Z3443,Z802⟩,⟨(R u86 Z1120 86),(R u57 Z2497 57),Z3778,(R u86 Z1120 86)⟩⟩,⟨⟨(R u65 Z431 65),Z1532,(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R Z4057 u43 43) u107 107)⟩,⟨Z598,(R u101 Z1939 101),(R (R (R Z3181 u30 30) u58 58) u64 64),Z598⟩,⟨(R u84 Z892 84),Z2343,Z3568,(R u84 Z892 84)⟩,⟨(R u57 Z1244 57),(R Z2588 u122 122),Z3858,(R u57 Z1244 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2655,Z3886⟩,⟨Z470,Z1728,(R u121 Z2939 121),(R (R Z4144 u43 43) u107 107)⟩,⟨Z702,Z2158,Z3321,Z702⟩,⟨(R u84 Z947 84),Z2371,Z3645,(R u84 Z947 84)⟩⟩,⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z1384,(R u37 Z2710 37),Z3968⟩,⟨Z493,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),Z3052,Z493⟩,⟨(R u32 Z764 32),Z2242,Z3388,(R u32 Z764 32)⟩,⟨Z1023,(R Z2458 u64 64),Z3745,Z1023⟩⟩,⟨⟨(R u71 Z330 71),(R u84 Z1440 84),Z2784,Z4032⟩,⟨(R Z572 u28 28),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z3112 57),(R Z572 u28 28)⟩,⟨(R u1 Z817 1),(R u37 Z2285 37),Z3458,(R u1 Z817 1)⟩,⟨(R (R u86 Z1126 86) u88 88),(R u121 Z2519 121),Z3787,(R (R u86 Z1126 86) u88 88)⟩⟩,⟨⟨Z444,Z1536,(R u56 (R u24 Z2872 24) 56),Z4063⟩,⟨Z626,(R (R Z2061 u103 103) u120 120),(R Z3206 u122 122),Z626⟩,⟨Z899,Z2347,Z3574,Z899⟩,⟨(R u57 Z1251 57),(R Z2593 u122 122),Z3863,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1331,(R u56 Z2664 56),Z3944⟩,⟨Z477,Z1751,(R u121 Z2943 121),Z4150⟩,⟨(R u7 Z710 7),(R Z2167 u122 122),Z3326,(R u7 Z710 7)⟩,⟨Z961,Z2375,Z3658,Z961⟩⟩,⟨⟨(R u84 Z183 84),Z1390,(R u101 Z2732 101),Z3974⟩,⟨(R (R Z519 u3 3) u43 43),Z1818,(R (R Z3076 u28 28) u58 58),(R (R Z519 u3 3) u43 43)⟩,⟨(R u32 Z777 32),Z2262,Z3424,(R u32 Z777 32)⟩,⟨(R u86 Z1054 86),Z2477,Z3757,(R u86 Z1054 86)⟩⟩,⟨⟨(R u71 Z367 71),(R Z1473 u31 31),(R u86 Z2797 86),(R (R Z4042 u43 43) u107 107)⟩,⟨Z579,(R u37 Z1910 37),(R u121 Z3136 121),Z579⟩,⟨(R u65 Z840 65),Z2330,Z3495,(R u65 Z840 65)⟩,⟨(R u71 Z1171 71),(R u121 Z2532 121),Z3826,(R u71 Z1171 71)⟩⟩,⟨⟨Z452,(R u86 Z1546 86),(R u57 Z2922 57),Z4109⟩,⟨Z637,(R u121 Z2096 121),(R u63 Z3225 63),Z637⟩,⟨(R u84 Z904 84),Z2353,Z3579,(R u84 Z904 84)⟩,⟨(R u121 Z1270 121),Z2616,Z3873,(R u121 Z1270 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1339 u122 122),Z2681,Z3953⟩,⟨Z481,Z1755,(R u63 (R u57 Z3000 57) 63),Z4156⟩,⟨(R u71 Z733 71),Z2234,Z3337,(R u71 Z733 71)⟩,⟨(R u84 Z1010 84),(R (R Z2404 u39 39) u43 43),Z3670,(R u84 Z1010 84)⟩⟩,⟨⟨(R Z189 u67 67),Z1423,Z2753,Z4017⟩,⟨(R (R Z541 u67 67) u107 107),Z1865,(R Z3099 u122 122),(R (R Z541 u67 67) u107 107)⟩,⟨Z791,Z2266,Z3433,Z791⟩,⟨Z1062,Z2484,Z3762,Z1062⟩⟩,⟨⟨(R u1 Z398 1),Z1495,(R u63 (R u56 Z2808 56) 63),Z4047⟩,⟨Z593,(R u101 Z1934 101),(R u121 Z3150 121),Z593⟩,⟨Z884,Z2339,Z3519,Z884⟩,⟨(R Z1177 u88 88),(R Z2562 u58 58),Z3833,(R Z1177 u88 88)⟩⟩,⟨⟨Z456,(R (R Z1602 u96 96) u127 127),(R u57 Z2926 57),Z4133⟩,⟨Z653,Z2117,(R (R u63 (R Z3235 u31 31) 63) u64 64),Z653⟩,⟨(R u86 Z908 86),Z2361,Z3596,(R u86 Z908 86)⟩,⟨(R u121 Z1277 121),Z2644,Z3877,(R u121 Z1277 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478241 ok2478241)
