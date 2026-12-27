import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2263817 : Store4 := (node (node (node (node (node (lf 17314365458) (lf 864795044787617948) (lf 3227907) (lf 17314365458)) (node (lf 2214797321) (lf 181426532859980) (lf 3211601) (lf 2214797321)) (node (lf 2751766563) (lf 140202833862875) (lf 2751766563) (lf 2751766563)) (node (lf 35737416622125) (lf 69826572574823) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 11342651529) (lf 17114341567) (lf 3293455) (lf 11342651529)) (node (lf 1286173) (lf 62128917192721) (lf 3424615) (lf 1286173)) (node (lf 26940786663461) (lf 1603340847951921220) (lf 26940786663461) (lf 26940786663461)) (node (lf 132504104607919) (lf 13577312605488510992432) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 253969) (lf 11806208975238779568160) (lf 3309863) (lf 253969)) (node (lf 14966579355) (lf 794711) (lf 3187075) (lf 14966579355)) (node (lf 1400875) (lf 62129454243881) (lf 1400875) (lf 1400875)) (node (lf 1556646) (lf 13651140118577370775602) (lf 1556646) (lf 1556646))) (node (node (lf 7674638256168252833928) (lf 13691846853) (lf 3350935) (lf 7674638256168252833928)) (node (lf 106113677910169) (lf 761947) (lf 1376296) (lf 106113677910169)) (node (lf 8707655931444491223180) (lf 7315742765) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 33539064438813) (lf 69826438225983) (lf 33539064438813) (lf 33539064438813)))) (node (node (node (lf 1220749) (lf 69823350956079) (lf 3514795) (lf 1220749)) (node (lf 87971199107220) (lf 15705260236) (lf 3490133) (lf 87971199107220)) (node (lf 1384613) (lf 140202699579551) (lf 1384613) (lf 1384613)) (node (lf 26941055115281) (lf 69826438291503) (lf 26941055115281) (lf 26941055115281))) (node (node (lf 110511187435657) (lf 17114325167) (lf 3408153) (lf 110511187435657)) (node (lf 8117414155484147122316) (lf 123709085524113) (lf 3211631) (lf 8117414155484147122316)) (node (lf 26940786647049) (lf 108203214782563847118798918) (lf 26940786647049) (lf 26940786647049)) (node (lf 132504104607917) (lf 8892402629997261095088) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 11678236816) (lf 106115691421873) (lf 3522857) (lf 11678236816)) (node (lf 1318945) (lf 794697) (lf 3416479) (lf 1318945)) (node (lf 10994736874783114616866) (lf 132506789404873) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 35737953443865) (lf 1040507) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 1677893651) (lf 14362935495) (lf 3473729) (lf 1677893651)) (node (lf 106113677893785) (lf 761933) (lf 1409068) (lf 106113677893785)) (node (lf 7449468971) (lf 7584194605) (lf 7449468971) (lf 7449468971)) (node (lf 4362575917) (lf 140754603065534) (lf 4362575917) (lf 4362575917)))) (node (node (node (lf 882795696851353736) (lf 11732696719620923834398) (lf 3178765) (lf 882795696851353736)) (node (lf 1269787) (lf 5167947789) (lf 3342687) (lf 1269787)) (node (lf 56628003282983) (lf 1153045214564942032) (lf 56628003282983) (lf 56628003282983)) (node (lf 62125695672337) (lf 140203907735783) (lf 62125695672337) (lf 62125695672337))) (node (node (lf 24740957921293) (lf 35738356260921) (lf 3391773) (lf 24740957921293)) (node (lf 6375612447) (lf 679955) (lf 3408241) (lf 6375612447)) (node (lf 89464347826477860678582280) (lf 130857454854310) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 132503030800529) (lf 974947) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 5435957261) (lf 1153027620231151792) (lf 3391789) (lf 5435957261)) (node (lf 35736342732825) (lf 6376087579) (lf 3359103) (lf 35736342732825)) (node (lf 128654538801323) (lf 16040960235) (lf 128654538801323) (lf 128654538801323)) (node (lf 94905178124558541550665754) (lf 8523833435) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 1286293) (lf 5436416009) (lf 3342663) (lf 1286293)) (node (lf 123708011454621) (lf 121510666272924) (lf 1638472) (lf 123708011454621)) (node (lf 11879702695) (lf 7315497005) (lf 11879702695) (lf 11879702695)) (node (lf 106115557187757) (lf 141304358904033) (lf 106115557187757) (lf 106115557187757)))) (node (node (node (lf 1188989885655154697) (lf 106115691405471) (lf 3162383) (lf 1188989885655154697)) (node (lf 50029859659795) (lf 15906611405) (lf 3506533) (lf 50029859659795)) (node (lf 15503532199) (lf 1153045214430625952) (lf 15503532199) (lf 15503532199)) (node (lf 62126769446929) (lf 140203773452463) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 95118293082253) (lf 35738356162593) (lf 3277089) (lf 95118293082253)) (node (lf 4228112407) (lf 122609976533143) (lf 3359091) (lf 4228112407)) (node (lf 1044931881915957412) (lf 1908841) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 3959840787) (lf 1007699) (lf 3959840787) (lf 3959840787))) (node (node (lf 11879456909) (lf 1613893) (lf 3309881) (lf 11879456909)) (node (lf 87046200935750735069642768) (lf 14967070875) (lf 94568469331996) (lf 87046200935750735069642768)) (node (lf 90673421238059478307651620) (lf 7584194667) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 104466222637210) (lf 208915397312572) (lf 104466222637210) (lf 104466222637210))) (node (node (lf 14429659287) (lf 936859236700815496) (lf 3260747) (lf 14429659287)) (node (lf 123708011454609) (lf 69825498701855) (lf 1884262) (lf 123708011454609)) (node (lf 12819226791) (lf 130307833036972) (lf 12819226791) (lf 12819226791)) (node (lf 103916399599773) (lf 141304291786976) (lf 103916399599773) (lf 103916399599773))))) (node (node (node (node (lf 1220745) (lf 1564735) (lf 3252619) (lf 1220745)) (node (lf 84626873552489231146975240) (lf 1794253) (lf 3293521) (lf 84626873552489231146975240)) (node (lf 3020234789) (lf 140202833862871) (lf 3020234789) (lf 3020234789)) (node (lf 35737416622121) (lf 62129856897071) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 13490135177) (lf 12819325103) (lf 3326223) (lf 13490135177)) (node (lf 85837127663781805736280084) (lf 12396644407632368042000) (lf 3539303) (lf 85837127663781805736280084)) (node (lf 31338833174565) (lf 1603340847951921188) (lf 31338833174565) (lf 31338833174565)) (node (lf 97318390276241) (lf 13577312605488510795824) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 385041) (lf 11806208975238779502624) (lf 3326247) (lf 385041)) (node (lf 12819095703) (lf 712777) (lf 3219847) (lf 12819095703)) (node (lf 32438747504683) (lf 7584161865) (lf 32438747504683) (lf 32438747504683)) (node (lf 1556630) (lf 8523800679) (lf 1556630) (lf 1556630))) (node (node (lf 1812127763) (lf 1630279) (lf 3375425) (lf 1812127763)) (node (lf 123705863954585) (lf 6241869853) (lf 117659287601196) (lf 123705863954585)) (node (lf 8707709976289488437388) (lf 925805) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 4094124077) (lf 14093884496544902529086) (lf 4094124077) (lf 4094124077)))) (node (node (node (lf 1613965) (lf 69823350956063) (lf 3547567) (lf 1613965)) (node (lf 84122707067016) (lf 1679437) (lf 3359067) (lf 84122707067016)) (node (lf 1417381) (lf 1008928926708973726) (lf 1417381) (lf 1417381)) (node (lf 62125695672361) (lf 13503584176538450182190) (lf 62125695672361) (lf 62125695672361))) (node (node (lf 110512261177481) (lf 17114325151) (lf 3424537) (lf 110512261177481)) (node (lf 8117414157133615890572) (lf 132505178546321) (lf 3285391) (lf 8117414157133615890572)) (node (lf 89462576903014139050622984) (lf 108203214782563847118798886) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 132503030833297) (lf 9445818464106941382832) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 1187857) (lf 141300197744817) (lf 3195179) (lf 1187857)) (node (lf 18144022470681) (lf 794649) (lf 3441021) (lf 18144022470681)) (node (lf 10994736881380318601250) (lf 128108608430249) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 171527639466008) (lf 1007723) (lf 171527639466008) (lf 171527639466008))) (node (node (lf 1946361877) (lf 15436677319) (lf 3522881) (lf 1946361877)) (node (lf 123705863938201) (lf 761885) (lf 139649520484396) (lf 123705863938201)) (node (lf 4228243495) (lf 893005) (lf 4228243495) (lf 4228243495)) (node (lf 4362575901) (lf 140754602934462) (lf 4362575901) (lf 4362575901)))) (node (node (node (lf 1122313) (lf 11732696719070832476190) (lf 3195149) (lf 1122313)) (node (lf 32437673631771) (lf 7315496973) (lf 3391845) (lf 32437673631771)) (node (lf 1324083581899038754) (lf 1013431976714698912) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 35737416572945) (lf 132507192058031) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 1207006483456327693) (lf 35738356260897) (lf 3440925) (lf 1207006483456327693)) (node (lf 2080595991) (lf 761925) (lf 3441009) (lf 2080595991)) (node (lf 89464347826477860678565896) (lf 127558852591782) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 132504104607889) (lf 974931) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 2214731785) (lf 1153027620231151776) (lf 3457325) (lf 2214731785)) (node (lf 35736342732817) (lf 104576584825608357357961242) (lf 3383707) (lf 35736342732817)) (node (lf 128655344124075) (lf 15906726059) (lf 128655344124075) (lf 128655344124075)) (node (lf 94905178124558541550600218) (lf 8523833403) (lf 94905178124558541550600218) (lf 94905178124558541550600218))) (node (node (lf 1237015) (lf 114912455614661) (lf 3162443) (lf 1237015)) (node (lf 106113677861009) (lf 1826911) (lf 1753174) (lf 106113677861009)) (node (lf 12819243183) (lf 132507057873069) (lf 12819243183) (lf 12819243183)) (node (lf 106115557187741) (lf 141304358904001) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 1188989886728896521) (lf 140200686117051) (lf 3211535) (lf 1188989886728896521)) (node (lf 102815008792731) (lf 1712209) (lf 3539301) (lf 102815008792731)) (node (lf 15503581351) (lf 843875) (lf 15503581351) (lf 15503581351)) (node (lf 106114751783085) (lf 1080995317913796782) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 112711552868493) (lf 35738222010417) (lf 3359011) (lf 112711552868493)) (node (lf 10805829783) (lf 14899929286) (lf 3391859) (lf 10805829783)) (node (lf 1044928033423917192) (lf 7584161895) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12617810068) (lf 1007667) (lf 12617810068) (lf 12617810068))) (node (node (lf 10805715081) (lf 598085) (lf 3359035) (lf 10805715081)) (node (lf 87046201075363972919787536) (lf 1810525) (lf 1277980) (lf 87046201075363972919787536)) (node (lf 90673421184014633310388236) (lf 7584194667) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 104466155389082) (lf 1711434935858593852) (lf 104466155389082) (lf 104466155389082))) (node (node (lf 14429708439) (lf 8560226109437932765320) (lf 3293515) (lf 14429708439)) (node (lf 2617548835) (lf 69825364451415) (lf 1966192) (lf 2617548835)) (node (lf 16040452263) (lf 1957999) (lf 16040452263) (lf 16040452263)) (node (lf 12953559213) (lf 141303352131776) (lf 12953559213) (lf 12953559213))))) (node (node (node (node (lf 1351817) (lf 35738356244511) (lf 3285391) (lf 1351817)) (node (lf 88520954929289) (lf 1925325) (lf 3424597) (lf 88520954929289)) (node (lf 11611218085) (lf 140202833862815) (lf 11611218085) (lf 11611218085)) (node (lf 62126769446959) (lf 69826572574767) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 13490266249) (lf 12819325087) (lf 3358995) (lf 13490266249)) (node (lf 85837127663781805736230924) (lf 132506252353741) (lf 3359083) (lf 85837127663781805736230924)) (node (lf 26940786663433) (lf 1603340847951675428) (lf 26940786663433) (lf 26940786663433)) (node (lf 132503030833321) (lf 13577312604388730732592) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 148437157003280) (lf 11806208975238511067168) (lf 3408169) (lf 148437157003280)) (node (lf 14966579351) (lf 712729) (lf 3375485) (lf 14966579351)) (node (lf 32438613270563) (lf 7584161833) (lf 32438613270563) (lf 32438613270563)) (node (lf 1360022) (lf 8523800663) (lf 1360022) (lf 1360022))) (node (node (lf 82814444134824463330082835) (lf 179226167279687) (lf 3408193) (lf 82814444134824463330082835)) (node (lf 123708011454623) (lf 794717) (lf 123156845821996) (lf 123708011454623)) (node (lf 4228259887) (lf 7584194605) (lf 4228259887) (lf 4228259887)) (node (lf 4094124061) (lf 14093884496544902398014) (lf 4094124061) (lf 4094124061)))) (node (node (node (lf 1613973) (lf 69823216705583) (lf 3227913) (lf 1613973)) (node (lf 87971199107208) (lf 5436448781) (lf 3277151) (lf 87971199107208)) (node (lf 1368103) (lf 1144036915530088606) (lf 1368103) (lf 1368103)) (node (lf 35737416605713) (lf 132507192090855) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 110512261243017) (lf 9371810785588751483038) (lf 3522841) (lf 110512261243017)) (node (lf 1302559) (lf 132506252353681) (lf 3342703) (lf 1302559)) (node (lf 89464347826477860678582308) (lf 108203214755541699262988326) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 106114751733905) (lf 9445818463007429755056) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 2214731789) (lf 141300197744801) (lf 3244331) (lf 2214731789)) (node (lf 35736342749213) (lf 598041) (lf 3473789) (lf 35736342749213)) (node (lf 102816082665643) (lf 132506789159081) (lf 102816082665643) (lf 102816082665643)) (node (lf 1531963) (lf 1007707) (lf 1531963) (lf 1531963))) (node (node (lf 10537345173) (lf 15436792007) (lf 3547567) (lf 10537345173)) (node (lf 106113677893777) (lf 123709890977949) (lf 1523770) (lf 106113677893777)) (node (lf 7449468967) (lf 892973) (lf 7449468967) (lf 7449468967)) (node (lf 4094009373) (lf 1153061708313116862) (lf 4094009373) (lf 4094009373)))) (node (node (node (lf 22541666230281) (lf 12953575611) (lf 3244301) (lf 22541666230281)) (node (lf 32437539397651) (lf 14832738501) (lf 3424613) (lf 32437539397651)) (node (lf 1324114368627269666) (lf 9445746397716005126304) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 62126769446953) (lf 140203907735727) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 1207006484530069517) (lf 35738356228145) (lf 3522845) (lf 1207006484530069517)) (node (lf 4228112411) (lf 1531274456344330260) (lf 3457393) (lf 4228112411)) (node (lf 97318121824393) (lf 1071984270166769830) (lf 97318121824393) (lf 97318121824393)) (node (lf 8855234388183685070992) (lf 974899) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 5436088337) (lf 1153027620231053472) (lf 3522861) (lf 5436088337)) (node (lf 35736342700049) (lf 14967087323) (lf 3539327) (lf 35736342700049)) (node (lf 1417261) (lf 16040943787) (lf 1417261) (lf 1417261)) (node (lf 94905178124557991190806554) (lf 208915397443676) (lf 94905178124557991190806554) (lf 94905178124557991190806554))) (node (node (lf 1252047977422446610) (lf 128106595147913) (lf 3195211) (lf 1252047977422446610)) (node (lf 123705863905425) (lf 69825498701915) (lf 1835104) (lf 123705863905425)) (node (lf 11745452199) (lf 132507057627309) (lf 11745452199) (lf 11745452199)) (node (lf 12685107373) (lf 141304358772929) (lf 12685107373) (lf 12685107373)))) (node (node (node (lf 11342585993) (lf 12953575599) (lf 3244303) (lf 11342585993)) (node (lf 120409073885339) (lf 62128917192781) (lf 3359079) (lf 120409073885339)) (node (lf 126455515512999) (lf 876643) (lf 126455515512999) (lf 126455515512999)) (node (lf 106114751783081) (lf 1974385) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 11611119757) (lf 96716463925156082222497824) (lf 3211559) (lf 11611119757)) (node (lf 12819112095) (lf 122060220711062) (lf 3252619) (lf 12819112095)) (node (lf 1044931881915957384) (lf 7047274569) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 12819161239) (lf 811091) (lf 12819161239) (lf 12819161239))) (node (node (lf 11879456905) (lf 630853) (lf 3277119) (lf 11879456905)) (node (lf 106113677910173) (lf 6510321755) (lf 126455112319016) (lf 106113677910173)) (node (lf 90673421238059478307651596) (lf 893035) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1548349) (lf 208914457788476) (lf 1548349) (lf 1548349))) (node (node (lf 117658348617879) (lf 1044949476249747592) (lf 3342667) (lf 117658348617879)) (node (lf 87650737709102135901454371) (lf 69825364418591) (lf 2080894) (lf 87650737709102135901454371)) (node (lf 16040583343) (lf 62129856929895) (lf 16040583343) (lf 16040583343)) (node (lf 12953559197) (lf 3187075) (lf 12953559197) (lf 12953559197))))) (node (node (node (node (lf 1613961) (lf 69823350956091) (lf 3350935) (lf 1613961)) (node (lf 720660063086346376) (lf 1925339) (lf 3473749) (lf 720660063086346376)) (node (lf 11611218085) (lf 140202699612375) (lf 11611218085) (lf 11611218085)) (node (lf 35737416605737) (lf 69826438324327) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 92919001391241) (lf 17114325179) (lf 3277079) (lf 92919001391241)) (node (lf 6936696433977169445004) (lf 132506252353737) (lf 3162479) (lf 6936696433977169445004)) (node (lf 31339370061861) (lf 1892455) (lf 31339370061861) (lf 31339370061861)) (node (lf 106114751766673) (lf 9445818464107210014928) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 1302673) (lf 11806208974138999439392) (lf 3424553) (lf 1302673)) (node (lf 14966841503) (lf 6510272537) (lf 3391869) (lf 14966841503)) (node (lf 10994520702001000833058) (lf 7047028777) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 12752044182) (lf 7986798679) (lf 12752044182) (lf 12752044182))) (node (node (lf 1220629) (lf 127008023060679) (lf 3440961) (lf 1220629)) (node (lf 88521223381137) (lf 6510321693) (lf 131952938975276) (lf 88521223381137)) (node (lf 4228243499) (lf 7584194637) (lf 4228243499) (lf 4228243499)) (node (lf 35738221912093) (lf 140754603065566) (lf 35738221912093) (lf 35738221912093)))) (node (node (node (lf 1613989) (lf 69823216705567) (lf 3326217) (lf 1613989)) (node (lf 87971199090824) (lf 7315497029) (lf 3318163) (lf 87971199090824)) (node (lf 56627600613411) (lf 1843297) (lf 56627600613411) (lf 56627600613411)) (node (lf 62126769446957) (lf 140203907735787) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 1155085) (lf 1581121) (lf 3375389) (lf 1155085)) (node (lf 4228128799) (lf 745555) (lf 3375473) (lf 4228128799)) (node (lf 89464347790445215167578120) (lf 130857454854342) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 132504104607913) (lf 1007735) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 3288473613) (lf 869299194305052832) (lf 3309867) (lf 3288473613)) (node (lf 35736342749209) (lf 1794139) (lf 3539325) (lf 35736342749209)) (node (lf 129205167038635) (lf 109412288176133265261609002) (lf 129205167038635) (lf 129205167038635)) (node (lf 94905178124558541550665770) (lf 1007675) (lf 94905178124558541550665770) (lf 94905178124558541550665770))) (node (node (lf 1253525) (lf 1646665) (lf 3227975) (lf 1253525)) (node (lf 123705863938193) (lf 123709890863261) (lf 1572928) (lf 123705863938193)) (node (lf 7449600047) (lf 7315497005) (lf 7449600047) (lf 7449600047)) (node (lf 12953559227) (lf 140203706269886) (lf 12953559227) (lf 12953559227)))) (node (node (node (lf 40134926082057) (lf 106115691405487) (lf 3326221) (lf 40134926082057)) (node (lf 50031738724379) (lf 15906480325) (lf 3457381) (lf 50031738724379)) (node (lf 11745435815) (lf 1153045214564843680) (lf 11745435815) (lf 11745435815)) (node (lf 62125695639569) (lf 140203773485287) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 11611021453) (lf 35738356228129) (lf 3178785) (lf 11611021453)) (node (lf 6375596059) (lf 1761367) (lf 3482023) (lf 6375596059)) (node (lf 792726454291169416) (lf 130857387475110) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 3959840803) (lf 1007715) (lf 3959840803) (lf 3959840803))) (node (node (lf 10805715085) (lf 1153027620096835744) (lf 3277113) (lf 10805715085)) (node (lf 53330676293657) (lf 14832853147) (lf 1245208) (lf 53330676293657)) (node (lf 59926672416781) (lf 1941613) (lf 59926672416781) (lf 59926672416781)) (node (lf 104466222637226) (lf 208915397443644) (lf 104466222637226) (lf 104466222637226))) (node (node (lf 10671562903) (lf 1044949476249747652) (lf 3244363) (lf 10671562903)) (node (lf 123708011454617) (lf 53332690034719) (lf 131956831289446) (lf 123708011454617)) (node (lf 16040452267) (lf 131957302051020) (lf 16040452267) (lf 16040452267)) (node (lf 12685107357) (lf 141303419248833) (lf 12685107357) (lf 12685107357)))) (node (node (node (lf 13490069641) (lf 12953575583) (lf 3260687) (lf 13490069641)) (node (lf 119857371906203) (lf 62127843385361) (lf 3408231) (lf 119857371906203)) (node (lf 1384489) (lf 811043) (lf 1384489) (lf 1384489)) (node (lf 132503030849705) (lf 62129856946257) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 112711552966797) (lf 11806208975238779568176) (lf 3227943) (lf 112711552966797)) (node (lf 10671579287) (lf 14899929238) (lf 3449251) (lf 10671579287)) (node (lf 1044931881915941000) (lf 7047274537) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 12752044182) (lf 811059) (lf 12752044182) (lf 12752044182))) (node (node (lf 11879587985) (lf 13758963909) (lf 3326271) (lf 11879587985)) (node (lf 123705863954589) (lf 6510321755) (lf 131952670539816) (lf 123705863954589)) (node (lf 90673421238059478307602444) (lf 7315742765) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 4362575931) (lf 2089087) (lf 4362575931) (lf 4362575931))) (node (node (lf 1253401) (lf 1044949476249731208) (lf 3178833) (lf 1253401)) (node (lf 1351717) (lf 12913153249393756520478) (lf 1351717) (lf 1351717)) (node (lf 1450033) (lf 69826572574827) (lf 1450033) (lf 1450033)) (node (lf 12684992669) (lf 3195139) (lf 12684992669) (lf 12684992669))))))
set_option maxRecDepth 524288 in
private def p2263817 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xcec19145d786c60f241ea85d38786174a2eac1ff0375174e1c084c5093a174618d833b0655173e016813e8b9b00ac09f45cb817e01f22e4c08900060232245c3c907860e0429a8593098a08d424545c78272017409d43358696099c19a45c587960d741eb45c380ee0232076c43f0839037607680dc871b0e3420f45c1871a0cc206ec0dd009116fe03881ba8b7b0c0c1f883e68b770e441f380c707d108ae03b822a8b730ee41ed45b787960d841eb45b5867612922d9c4970a69132626483e288470d8c211406980d200022d8c2e10a31129625283810991156e2ad83dc8b5f0edc1ea45ad8412082c28c435b830a0d6c28c83cb07ad16ae1c2837f0a3116a61ae85188aef0cec2bb45a784f2096419045a583d208fa2d1c1090271106620c84110065051e08081468b430d941d0459f80de06ea2abc4cf0192155a2cec18f06d2090c28383d682f705e40bd83e88b3705d40a8419f8362067a211c4a70641044619583290222108c1324599854e09fa2cbc51d0b2b07040e1811b08e50f061af83c08a2b14541ee45938a6a164628983a08b1f16341b685058a0a13341eb41a9835207ec12b458d86da12da2c5c36903161572287c1950a1d032e04980cb01451426172850887830c7425b41b983720ac41e04589879e07942864587871e0f9a2c2c183041208fa2c1c44b083516060c980d5048d15fe12785750a4915f611081c289b307f40fd84d8863f0ba41b383d482030c7c080451b84ae146c129457b802a04540984579806605722b3c3a1074a05b417ac5590545056e019815a820304041914205819e081412042dd855e0b7417a82d2841b0f4c106838507c515460dc80008a9f042c0dd451b843e0682288c43f02290d661ac831d0645134e1bf835907410f161e284f2899314441d044c3859a13c2260c2cb09e912f616284f289770824105841c896f040c19144b586a20e6a253c51b074112961e1838107c50be617a82f90a3106260c4803102bd123e1b28550891713441f144038286100a241c18b074911ee081854e865f0e5c197435b830a0d6c28c4475844e076a230c0290556018204dc1f90135117e230845e88871184221441788c2105a207c461081d0a062478280808b123c022446f891e120a21fc4bd087d11b625e846e88ab130c23a400189860002209c4c308251066260841888931304253443b88da1122212c46d08a90f0626483c0884312dc25a434f89a60d3a169c4d305a503f626980fc80cb134c03243c189760f021a7c4a5069d0b4e24582d2850311ec14040fd887603f2032c42500c90116210804488331064022441d883a011220ac1e1082900e60fc80388acb0d342b2417782ee159a2bbc38106360caa20fc267065d0ffe20f804480130024030400187fe000200ec01d026d116e269845a8a47017c2914313854e0c4a2b4c0270ad20024047457580f6070a2b9c30307dd0af603c82bc8ae3027c0ec42fd85fa0bec28c4437808a1064260843689570f241ec441f8956107a2b7c0a105e115b613382ba8a5b070c0e080770a5915ae08b81c0875b0eac1d6829906a20a2228ec21f043a01220d6c1ad0a39140611485008ad3009c0304005800a021a2b3c35502a115960d8813d805604f22b1c3c907c9103625e840c8ac3089c1f4447d88fa0a02290c1c5038605e429043bb87760efc1ed84970645154e12d85528abf043c196455d87ae156e28983a48a4b069c0cd8048897f0c8424bc525092d10b61b183d6885712fc215440b881610b220dc41b00891566022847f098210622abc46b0485155608c81c0888f12fc223447788ee0a022a9c31b0641154612d83430649153e18d8365064511e603c81c2807f00fc0554085810a04da202c281080a11e22a6c10d0659152e0ba81528a930f6c1db83228913038c244454780f20712298c53107ad1516283823e8a870c8c1db83d68a8308540ec42d785ae027a29fc0f3035a095229ec0450426107c255845c84fb09dc003c00704f911ce03b8048833f067c02442b9857209e20d0c1b3034201221fec3fd08e60a0229dc2a1074914e6136834b04d114d61e483d6839f0f4c0e740398072026a242c4bf090908961dd83d8813714d4024809b044a076229ac14d0a6911d623a82808a6f07d40ec45358446075a10cc30307d5085e10b82188a67089c0e1453187ca1344262452f842a070a296c117009110c626484308a5704140d2813e845708ac0e14529823204ea293c3c906da0f5a229c15f08a60f5a292c4b70999086610c8048890f125c25b84868a3f045c28f452382e6148605e80488a3f08740df4435881610d2229c4cd096e114a28ec19d0091146e25884938992124a228c4c908a1112e261844a892b12fc24a40c18182027a28cc0450502106c26184748a2f07040e280c300f9145628382468a27131c258451189a212ba250c4bf0941134626984d08a1f034412344b987820f6425c84d30989143617583d8891303d4024442388e2101e02284070845102620484888a13035c284450b8a0e0902284c24107b2141e23284c78992131a18ac2ad06291276269849c882b028c04a80930807000402283ff0986106a01ac0a5014600d404a84150803000420184008a0b12dc24b4503847a11ae205846a8a0308ac02444ff80020a0420084bd08ed037e07780df0091) (ReplayFast.packedGroup 6 0x115422184810af60a8a00ac345032a003426784cb08d610ec24a82450202033c06a808101da04c2000c345099e132c000840b092a043408081c7022a01cc21e844100d2011400a808280030d1426784cb099a10ec2428495084204c408083a5002a005c20d82e904ba01a400082b1056909c61b1819507920f5c267846b048e0f442658495087608241a28101010213dc098423780de023a0a3c2090416106c2258207032a16b42d584d3063a12bc258834f0926051a118c36307aa133c266843b084204c41d28271003105d615183a2802f005400b82f48163161412080b102e9067e068850a82270c6c2f8407983d6143c28384a4804b10fc089400d80f208c427d81c909c21224278834d004a01e40068607046213ec27882a7039213841a683c909d216cc26284cf09a210d411b83e505e60b5c09c82c509e601ec15f4139869a067c11d8117027108ee1a6819f0b9a012211bc4e903d207242708203040e08dc0e084ed0476136c0fb835385ae06ea11dc06b05d6028c162809109e6076c2ba859b02ee067c1a983a8801b01e411884fb03921384278834d001a181a118c079091213c41ce807f0392138426f823109f20464199851684630cec11d82310915072e1a181ca89130b3403c44598b660db426584950679114e013808e84eb063c2d0407989ae01e4093827505f7184427c81190382178c29c817d009213c4084834b0b8d09d61e4803109ae01e4093860709f2138403784f1057a046c0e0822302fa13b4198833703be0d2413a84fb09be023c0ca855707ad0af62448089011e01dc2ff426b8c2213ca0e5c25b06c6141425341278c22048a03cc4d7006208ec03c8127027f13c427d802d069a0424229813e824f01e408f83c909ae00c40e58459024e12942d981c589b613a40ff8510824f0c9c137826b0792131426584d1092a158c1f1833d05e60e1c1b582bd05020bec2794079806201e426b4123858613ca03cc079067e138203cc3c900f212942d9852a80f30c6c1e484c5099e132c24e84d108d612542b183e307120bcc1c384e10c1a13a403c84f30246186426d412383d6048c093836b05f9049e06985ee82470bcc18d8321064609740918127065a090c13180d3057a0bf4279407980f20af40e282630a9914ae26d861909d108ee19d8363047514360f485d0894b07ac286423b8792122c11d84a4804b0094295445785c20f62213c3810676177a189c2870ae108d60818365084d00c626b8627006208d216bc10909c108d61018231046a081c276859f01fe149c1b684cf084a05640a081d68063081c27684d70c4e07dc018820309ae082c10484e1039614b422b804b07fd00c610183c9046208d41058209040e181c26d82eb07b2133c2658425092a070c0e08077020607641b68159006205042c181db068e0d1419f82d7013e13c427d84f905b2046c24483128b07040c1e0810102b2160c0a5400d800600342cc46278c4e081c276862983ea13a2313c4d70c4b121c2cf46078c0e13d2311c0d50835181e16586068c43072426b461f80e2136a30ec04b0135186e16584d68c0f181c26b45e58b6e1792285c2eb0a15186608585d580da175230bc25f0021144628884da8c2b04140dd4511820a14422a7c06f0a9d142e0f5850b0955184e23585208b870f2418f85aa8a43061c2d240d980aa0362229c19f036201dc29085c2809b0f240c385b306da114c2a984cf041608242358247009a0362308c06f0115183e04584f28c0f182c27a441d8b0a10741208607048d183618d833f0b19182e037808b0c130b04279408b80f2022c044805b0a4118160f5860509b504760eb811d038105d611f824103260362029c05301b104760ba811c8293160c0a44607832612ea20ec0cd01a61072302c06d03ba07a4301c4870375001605e8004890f042c27443c5878a13f21bac0f301c201221b9c4e906ea0dcc1444307860e0f9a1d9c3b307620c8424382b48c03012428085748bef140429644bf897e17da2cac5010b2917fe01480488b2316441eb44bf84b612fa29cc3370a720cc22b0c37b0ac117f61c885bc861314041f583e9061217ee1ca80488bf309ac15d45f7875e10b2199c1190696099c199447f876211fa25bc345064511fe1b28345096d1126224847e887f10fc25d45f58212167a1b3c36707b902a6038803d015117ce1b483d681db03b408a45f183d2163a2f7c193048517960c685188b3b0c8415983d48b03178c2f280488aa707a42d285070a4d109e21385d88a2301b40dd44f78a2212ea26fc36309f5137626e833f068a13da26ec4df06761372253c363064910de27e84f507e213ea213c381094d07661b6810308a5027604e81d880eb0ffc213807481b310dc06c435b83d216720eac19906b506de0db81d487a307242c0401d8346007219ec33d0aa50b761e882dc871b0d241c641d5879e05140ea45ed85aa0c322f5c49707b5143e0e4850e8bd308540e0401d820e00720a9c15302c1179e28e85750091179608b82230381178e0e280c30381178608b8229038117461b485348b6b0f0c1c08363067616d41d08203095e070424e810d0ba10e261e1820907120f8a2dac3c906c616d22edc0710bb5177e1b185928bb704240dd45b383d2149a0f9c3630b66176a06ec1f301ba093a2eec21504a1176e1b185d98636)) (q (ReplayFast.packedGroup 6 0x642db807500e60da4000824708ca1144101804d03ae05040ae81cd08fa105c22f80410065020627e807989ea15cc2794073858a01ca03ac2e906e21452020c0430082084a039c2cb0406000427a84fd00d310dc032c21909e50186006818f02aa00041658203007313f402681d702ee00e2027c0190bca0dc41ee404d83ee136a01cc43707d10036101806100d60bac01c81c909d2003426784350146024429b400d83ea0bac1ee81d7029a0b1416684f309c213c426f8575001900e61018061009a119401c8165048d013603580688073073403082eb00d6080c000806908ca091c01c84cf086a028c05280b5009e14f201cc0010406018403581cd05960b140348465048e10a416682eb094a08941ee83b707720f2c0398193032a14f401c80b5017207d4051808303ae10bc2198129024a05040328485009a0a3c15a407385d60f7400c806b039a0dac202847708ba103410980410172006e00d808280d30bac21880810145018610182cb002d013600c822501fa13fa00bc01709e900e627584e509ce138c1f88218804b0ba41b34019879a115a006c1090475000600c84c1024e009405982b7000213ec153801900c213e41e1831b001a067c26d803909c2030c276804d00d213a2026c1df001a0f2400c85270aa6060426284cf08b6134423585630482045403982e1055e0b4425c81b70aa100e600c83c3001a067c18d830f000213ec1e480b304de013419f803909da077c03a846308ca127426381b901da12ac2e282e108ee11b420082650abd01d60ef833f0786003418d801907a2161411f820500ea13142e280fa80eb02cc137840708e2099424881df07860f2422d849d09a204441968563070e043c17f80a905a2074a012c0b3056e000427d82a70406081c10484ed00c213e401284e10aea01d2012c31b078602c41e480b304de00640e4833f00f2005c06884a500d60bac26284cf093a11ac205843507a2091c20e80a308da00941328083024a0cb2030c267069209f201cc4e909b60a9c01c809b01de06ac00f806081f70f2400c80ed01f5049e27982c5003104761e4842c822b0f242848241047e033c06a818107fe101c246811305fe14c2059c0b309e1044e1b8836108f9030e0fb801481670b3400c40b183d207ac00bc4e909b6187c00b40a9830e064c0a44079867e044a03ac109027100661ef80190186135a018c2ed0511006626b80310032000427d860707be08bc09384f1069201d40e085e3045a05f41984075823601e200cc4d704d613e401884ed07a6135c000801900ea02a409f8459038902a627683d300ea077c26b8607001a138405483e509aa11ac290852a8153138426b84f9061e02c4232852b0926183203ac4f909ae0034000850b094a01d406984c509961384268849507c60f941c4838705fa0c6c19f825d06d60c82018c4d70c0e00640188223024e13c403cc06f0579018e16184f080630f24006800100c600c42aa84e1009b061c2a9403188f213cc031803109b607dc2fa811c8063129403a84cf0c26138200cc031040e13b4303830f09ae018c00c81e909b607dc2cf80ff009a0b5a00cc203040e13b426b806308f213cc1e481eb094a133c2358425087601e42aa84e1038210740c3836d02060434206818902560b0c00c4079840e13b426b83c9094a132c24a820300c611e4279800109f201d430684e080eb0b0c09f406389d207d4312405586720c6c19440258166018c03a401580e20d4a000c39d002a0f0c1d880a907be08bc1e284f90002138408c81c10bc6042401284ed045a077c0be8173066a168c26f84f1067212fa012c1190b02171c1a584c280030e7400a83af076a02a40ca81c900f2136c00084ed040e077c02a823f09d2118c232845b098e07441ec809105b60092000c39d002a02a41d7807909b607240ca83b100020154274861f09be0d14085803d0136012c16684f1003e004412c83210936125423584cb096609141ea83a1019e0b842e14001815207241ce80150786137c16580008153135c05483df018718441e240a9873a005201fc18b007d005e0fc8016807f0cfc11a400581860012012c1ff0151005627d800d007e00940cf8055002a13a403484da81b307fc2df4017813a075c0a6814f01be005c1444025807e005410382030792047c00684ed01b2155427c811503d2009208ac4db03ee13a430f861481b3034403581eb05d61294267846b086a091c051818f0103024429b84e880ab07a40c785450a1900fe00a811f09ae184427985f503ba0b0c01282fa802f0bbc01f401589f6138402a8081032a0f240068607061e137c1a28001002e0052000c345079201e426d81950406081c104820b04e213b40f4823309d2000418f83d505c218740a3405589c20034303830f09be135c3028345032a0f242ef85350aba0e14267846b047e091c101820b00aa070406c84bb021a0bac206823081f70f442d884aa8103020427d40ed85d20dac1ea4081864e1374270836306360e041e48195074212c424984c70b3901ce0678622804b0e041b183c90a6a07cc21384c50332061424e84d10aee0f8c07d802480d307fc2ed4015899209141c280cf01aa00542e182e107a9005e0ca834508d210841d28465092604042338447079213241c2801507aa0b8418f837f001a181c18782cd08fa) (q (ReplayFast.packedGroup 6 0x164c1df83bd00a2083401885ab0832012c04a82e307c20b4a0b5c51d01f2006a04ac095012e13fa0b3c29505e101ce10a81f500e60944082852482cb039407c804882af0f3c02040078252024c052800702ad028e08880f901ca028a08cc119027d058e07c851c81af035c28d416184a6095c10f852482bf179c28e856a82bb04ac07c814682af029413b41538a36039407c81a10a3a0942051c0490342028c1d5415181ee04fa018c3d30061041605e8104829f0c3c1fc414d861e0fea0a4c30f0615051e18b84f4827f0c6427a40f581ea13d207cc0f909e9038e07184f481cb039427a413b85da13d207bc0f709e904c615684f482570aa427a4129854e13d2093c30509e9049618084f482370c0c27a4119854a13d208ac2ef09e9044e1f884f481d703ac27a411187ee13d2087c3f509e903c607884f4821707ec2a7408586ea045c042851e820b02ec0e140ff869a173a07ec54b02c103ee079845281df02041f440ed80ee1722070c25b068e0c9424c84950812132c2dc82b481bf040c24740d781ae03840d040d981020f9a06bc51b04a208741ba40d58a3a0952068c24b035a033e03b81be805b0274016405f84a605c405d805f0091012e0f0804a802f0c9c00b402d805a13e2021c04309f1032e2ca84f8818714e427c40c1883e13e205fc38d09f102e62e084f8816f14a427c40b58b7613e2059c59709f102c619784f88153046c27c40a584ce13e2051c39309f1027e1cb84f8813b046427c409b869613e2049c34909f1024619b84f881070cc427c4081872213e203ec32704d901e624b842c80c30f3c03040758542065c1d2407384ae094c0d3821680e30f3416f83d480cb0da4241406183c617ca00dc25704a6087c0d640178aea06b42a081d70626027c00d8151050617e400b816280b710ec235823f025a04cc057816b00a5006626384930206006202ac493098e1522016c02d069604ea026c2e700650106020860c80970f4c0e881cf01260254201404186da17aa01ec36f02be0a441924039818a0ae403e4035892e1832019c36903da0f72018c20f03a202dc1f2402f85060a1c1bc401f8316010200cc36d0a850036000800d09f9005e11d8376801b00340ee81eb03d2077c26d84e909da089c00b400d800213f426082c5061e006400f84fb09be072427085e1001a000427986010606012c0178031044e13b41e7842d059a132c26684f1092a108419982bf09f206f418d833b003a0c84274804d04ba0d6c13a83a50546033c1c185588063011c27d85e100f215541bd8033073612d4084828706aa00c427683cf0b2205fc01e804c806311d40eb81f7013d00be1818019039213842f08601003e13ec10c83e7044e13b41e7842d099a1084017837b09f6138419d82bf04ea06f402a401f803213040e482c509c2007c01884f306060afc0de8565098500c61f88064803312f42608303003200be27c856d0985006601784fb0032137c006831b0676176419080ff05660f74267846b048208fc068818f09b603642744019801a126c24a846b09960062017c4c107e2086411385bd072a0dec18185870bfa003427c84ed0612012c156802f09b6034403582cd05760afc18b831109e2098c0de852300b6015c2b284e1067e00c401a818700c2183201ac4ed09d2042c01a835702a500d617583cf07b60ecc26784cb04ba10d424a8101006900c619f82eb00d603441e7831b001a00e419482890946127c167846b086a131c11e80a501960f6c0c182930b5100be06f802f00620c52034c3630a290186281849a80ab00742744043809214041cc83e8803f140400f4039879e0bac03580d1001a0a0c14a83ad04f20d3413184e100aa128c24f846b086a131c11e80cb00860f6c0c1809706ba00e2027c34108f5009611381c08033090411f80cf004a00640ea404d89d2063c21b404381a201ac0514041868a040c096403d806e058201cc28905161462017c0df05de0c5200fc3f107d60fa418285fa801b003400ac00109f90036006820309da0f3c0ef8001002a136c068806b0b120bac267846b086a0294162802f098213cc1878069007201e41ce850f09c204142aa85e10c020e6c0d1835106aa058200ac4c109da0f3c0ef803d097a07fc1878001056e086400a806907e2065426f83d70a26007a01ec3cf03be000425e803989d20c3c15b807900d20dec1b4818f07ae133421083a100660d1427040338aaa0cec27c401f856e01e41bd83a1068a005200dc2d90181005e0eb814f013a01c40858289007a026c16684f1003e185a006c2cb040600340f481eb002d003600680d701a2080c00b800d0472035c06a80cf01a20004101815500720da40e6853d02ce00cc00c85b7004a11541fe8481082215e422884b1003500ce0b3816f06d2133c2668425084205741d1828d0066104c240801b859a0102006c2cb0002003400d81c900860b14175806b01420554101804d06d20f742678435014602440ed81770101013627e8533038201e402681db017e027c16c843707d501361aa859a8087013430f83528083010c0b7817480370104175800d00360db428a401b801a061c0b2818d00820bac03581cd0002018400c83dd009e055c08980b9014a103c21982cd0856006a030c16505d601ac2678435014602d429e4041801a01841238465098e) (ReplayFast.packedGroup 6 0x392061c0ab0185044e14c856f09ae13840e484ef021f03640a9410b8252024c13f400580da00140dd40ff89e60b1426b409f812605d2047c0670181008e011806d011d024604f80c50122017c13440a7814e136a079c11509b503be09d84da81d303a426d40d983fa136a036c06d09b5035e1ef814e81ab0f7c18640cb87de13f2062c3e709f9030e1f584fc81830fa427e40bf87da13f205ec12709f902ee08784fc813f027c27e40b5845213f2058c21b09f902ae11084fc814b0e5427e40a3871e13f2040c08109f902861f984fc812b0d1406a4085824a13f201bc1c1006e070a033c22709f9018e08984fc80bf046c27e404b859213c2023c187021611942d2400b867e002c0aa403b814a09e2008c06f002100a608e84cb092a16d401d85d880230044014813909fa032c30782c1002a018a021c0ab09b50046008802981ca180a008c48701fe06ec26d81dd0c520bac27683cf0c1e004426583d88023018c15b807d078e128424a8011027213f424380ff09b60bac0dd81dd09de01dc19f831b05820054024805f021a05ec011832b086e0d8c0ca80950ab5005601480848017005419c800b008e031c00580810672030402580b50085012e27980670015011e040839d07be097c023804b086e0b0406084f28097020402583070c11011e04080a102ce0a2405f80b109e609cc033804701de0eac291813e80cf0e741ef82c1086d00561a284fa80170d1427d800b029a058430584d680170054277816109ae035c26d834509f60cfc0aa84fd06720bac08484ed03ca002c05284f30582028c09480d9017602f40a3810306da02dc09a83ad099e02b4062817f086a109404481590312019c0a1814501861052005c01509de0d1427d816109ae0cfc0aa833901660aac079802903661184005827a81af005427781fd02c2135c1a284fb01ae182c0a640d782c2135c00a84ef068a035c27d416185960d1427d833f02aa001c25e41538222054a0afc1e309d905561a384f082a307bc129414d873a044409c8436806307040e180a900610526033808a827b0c741af8322827300042774137834205ba075c0eb09b504d609f85ed028d03c607884da820b07a40824121898e124c2c6836d0b5d042e0f4801880ab040c1b681ed00a904260f780d6808f0a1c0234069832a01a201dc121007501ce03984e8820f0584274402f82aa00ba07fc5d509d103f62bf84e881f7066c27440f582aa0de2073c155036903960fd84e881bb08542f4852f03de00da06dc10b09d1036606c84e881ab062c2d040a38252024c05140d181260302067c1ed0031031e155802904fd026e094809a81870ffc21c80da817b04a405180bb05aa051a05dc12902a102de1e4836d07b502761b480650a260f7204dc0e3028d021e17283d480f707c4274405f8a020702023c38f008e161a02bc1910a75011e1f480c7029100b60888253005a094201bc05f04a100c605d8048805b03940d0402b88f2151c03b8078803b078c08e84c5099e132c21284950061005e2708109005a1384015808700f613f4086801d0022135c16284f3002e13b404d803702d600ec27d403781360b14279815f008e13f40fd81fd09d2136c2c484cb092a00ec1b684fb067a04e4278401789c200b40af802b022e00dc00e821503de037412782d700ae005a04dc1dd03ca187c0dd407b805a138411080370056045c03d80878022186a03dc10f02ca095201dc5d3023900ae16b802d09c200dc00884d7026e0704166851d005613c201bc01109ae00842708011003a135c01b84fd035a15f410f807b018a13cc1f582c7021d00de0d784fb02fe16d2016c011004b008426b401d8022135c00e8021801a13ba00ec4e1004200742784021813a026c0e0821f0a3a06b409e401d80220b3426b401189c2004427d801d09e2006c277800109fa08ac16b8138803b138400882c909f6006c277800109fa17dc0d88131010d004616b84e1003613bc00084fd0bee138400e84e9003613bc0c7801106ca008405b8339013a006c277800109fa09ac15b806f037600940ee80c309da0f3c1bd85908023138400e802d0022009a016c0f509c2009e010823680230cec18d801b09de0084274818f073a000427e80e700ae01bc00881bb0402053412c8561084500762708107003a00b401384fa805b069407f4027820e0074016801b09de000427e85f70a9e009c0ee81f504b200dc276401d820e006c277800109fa17dc00e81a30a9e009c0fa803a80f306f40bc80490bfe01e2046c023011d01de03b81c3017a03b2043c0f50ad101e607a808c807709841428297007603f201bc33b06360d8c1e780790641009e0138107006e01bc008408581ea023a00dc1090036021406780868037006c04280d1004e04d406a40cf8036045c06880fa80370344042801b02fa06b412480ce81f701dc0de853f009102160b9808481a3034408b806f06ea03ec239808881a303440c04183822213ea043c06f010d0606010813682fb04dc042802701a9038e07a80e3009105de094813e82eb04a41d34173833a0dd20b7c11101ee09520b5c1af02d60444128416b822205aa082c36d07b9036608881a8812b0a6c1cf85a680a307bc28d85dd020a0682025c12501b100c6268845b03c60f241b2810303160d142c5858f03b211fc1e08101007a)))) (q (q (ReplayFast.packedGroup 5 0x6b405e80c2804b07bc0eb4015804a003405d84e105d60054035802702060db40f680e109e202ac06e81c109da0f3c162804109e602a402f815d0bcd009e00680bb01ca00da00ac2eb001a02ec00c84d702060db40f680f70016009c27683cf07b601042658495064a096c27880b300de0052013c0b102a1009600680bb003f036401b40198022135a006c4ef003e003400c80e3004d006608b80c0801b1384277800d09ae13bc00c802b002201dc0f3803309f610dc30882eb09e60b0c2788129004a021401680a3014a020414480e30bfe01f408c829504f100b60948011011e13b41e780410126027c1d58083005a05c40718176806713bc00c801106ca0d140f3818702060bac02a809d096209d408284cf0996109424a818902b200f41e080df009e05a41518449071500ae27780190056018c27d8033002100ae277801903d600440c3803309f6002c02384f300a600ac278405385d600441b6810303d6052407040478022040c1758055088a04b4099810d00260b0c278804700820f3c03384ec808f0204049810b0172027c14b80f480670db40c3810305d607ac1a280690066048406980cd099e132c22284b1084a1254096803d01be159a012c09b014a009200cc4e109de0064310806d011613cc07582c3004613c2012c0b5017d006600c8024803f003426b4019802213bc270804700fe00640a68187020607a40758129027e03bc07980790512028c04f860d067e007c24d404780da13c40458122803f11ac02d82468033061c08181e906da13ec1a28019008e119422284b1048e007c09983a1015e05b4029406780ce070206ac0ab0ad60592062c10702c6031201bc0ab006d0316128825301f60592060c0b50381024627d834309e1022605580bb04a901e614c814d01aa0a241a88113011e03541b9811509de07a4089829905120d440a682db09da0f3c04480170082024c06280c1010602f403c802481130d5c16d80d506e6045427781e9079e0f6c267843b02260a64144814d0112005c0f4804102aa040c0c3812d021a024206ac0d50227045409c40d585aa044c06a411b8082005a08ac29902360a1c08a411b853203d407641158ade043a089c11305320d4407a411381da004401240ed81ca054a06ac06301890226016802f823e005a016c11305320b6c0a684e1005a13bc09c8077002207a4017828901aa0d44075806d0182019c05a84ed009202241e78015037a010404840d5853215ba016c0d50225001607b80d9005a095c00281a081ab03dc0a680ed0a3a04c40a380ed0156087c16a861101a903b607b80ed026d044e08984d709c207242778153005e) (ReplayFast.packedGroup 4 0x25409e829d09da0e1417c85630406186c0748150800b13ec00384f1059a0012003c013000a01fc00683c9001607b417580ff0236001a005c013021e0052002c01509ae004c088801b000a138400581030212057c00683c906da0bac05b804109961254192825904b613c404980c70165005609c800c8027182c30d400d804a006400b802103160d141b28103003e0054117800d002607b4173804d019e0eec2ad84c5099e132c258829d08b6109424a809502b212dc1ac810102d20edc1de838b095212b4225845508be052c04b81d105a60bdc1084013802a0364010800d002e062c1a28103003e0b94164812109e211142588065004e0a6c01580ab0382070c086861f025e06ec009800f0072032a015c00d002a0b2427880e900450096165800c804313ec00f800d00960084304401f802a003400f801702060cfc26f84fb0c1a00ac0c5849b092a109426584b300c201c404a8057074a13b41be829d0162009423e8141082e056a015c0350099007e00a800d0142005c00f802b00a213b200fc0a1003d00ae0f082e702ad005601780148043020406840158042138427780190056135c00682e5020a07a40648187099e11ac00a82428057135c006804b00de0232013c37b0102025427d4015840611e4304400d801a02ec00a80d50112)) (q (ReplayFast.packedGroup 3 0xd941e482c9002e00fc08180df003a072c24a84ed03ba07b426584b301e20c7c1ea8065012a0b6c170829f0b5602b42f482150152093c30f804900b2010a003c00d0792001400381ed085a133421084cb092a133c21284c504de0d9400b810303160d1400e858b0312040404a8159007a04f41c2814b089a113c200846f008a0a0404c82dd0545001e006800109de001c0788005073a036400b811f007e0074276800b0bd2085429780a9049e187c073805900ba06ec09580a7001e00ec2e5400b81e2008a003c005073a003406b83c9000213bc1b28087098a132c26684d1092a108400b8103068a019400e847f00ea) (q (ReplayFast.packedGroup 2 0x85426b82eb000a01ec03981830bd20b1408684f30bae002a001c4ed03ca005c006800109de001400c80e5001e0b1416684f309e203b427d80c50052002c243824d049614740dd812b00060022007c005001a000427780e502a6137a005c0fd01f200c2003c0db000b001c2788005073a0244006800109de) (ReplayFast.packedGroup 1 0x430d800280030034000800709dd000e0028011001a00042778003000a136430f86028007000c006800109de)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2263817 : (runProg 5 (evenMask 217) (s2263817,get4 s2263817 0) p2263817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h60 h64 h66 h90 h91 h92 h122
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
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
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u42 := (R (R (R Z4137 u60 60) u106 106) u124 124)
  have u50 := (R (R (R Z4155 u60 60) u114 114) u124 124)
  have u62 := (R (R (R Z4165 u60 60) u124 124) u126 126)
  have good : Claims4 f s2263817 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R Z1550 u126 126),Z3321,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33)⟩,⟨(R u44 Z564 44),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3690,(R u44 Z564 44)⟩,⟨(R u50 Z868 50),Z2411,(R u50 Z868 50),(R u50 Z868 50)⟩,⟨Z1184,Z2811,Z1184,Z1184⟩⟩,⟨⟨(R u66 Z181 66),(R u91 Z1586 91),Z3388,(R u66 Z181 66)⟩,⟨Z652,Z2031,Z3787,Z652⟩,⟨Z971,(R (R u50 Z2562 50) u58 58),Z971,Z971⟩,⟨Z1217,(R Z2881 u64 64),Z1217,Z1217⟩⟩,⟨⟨(R u7 Z304 7),(R Z1629 u64 64),Z3505,(R u7 Z304 7)⟩,⟨(R u71 Z746 71),(R u44 (R u42 Z2224 42) 44),Z3866,(R u71 Z746 71)⟩,⟨Z1023,Z2654,Z1023,Z1023⟩,⟨(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),(R (R u57 Z2929 57) u58 58),(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123)⟩⟩,⟨⟨Z386,(R (R (R Z1759 u97 97) u106 106) u114 114),Z3613,Z386⟩,⟨Z790,(R u62 (R u42 Z2335 42) 62),(R (R Z3996 u60 60) u124 124),Z790⟩,⟨Z1125,(R u62 Z2762 62),Z1125,Z1125⟩,⟨Z1508,Z3231,Z1508,Z1508⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z1562,Z3337,(R u66 (R u65 Z66 65) 66)⟩,⟨(R (R Z595 u92 92) u108 108),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3713,(R (R Z595 u92 92) u108 108)⟩,⟨(R u90 (R u66 Z904 66) 90),Z2427,(R u90 (R u66 Z904 66) 90),(R u90 (R u66 Z904 66) 90)⟩,⟨Z1194,Z2824,Z1194,Z1194⟩⟩,⟨⟨Z185,(R u91 Z1597 91),Z3433,Z185⟩,⟨Z703,Z2055,Z3820,Z703⟩,⟨Z982,Z2615,Z982,Z982⟩,⟨Z1223,Z2908,Z1223,Z1223⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1634,Z3515,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z758,(R u44 (R u42 Z2234 42) 44),Z3875,Z758⟩,⟨(R Z1046 u5 5),Z2679,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z1411,(R u62 (R u57 Z3106 57) 62),Z1411,Z1411⟩⟩,⟨⟨(R u42 Z444 42),(R (R (R Z1813 u67 67) u97 97) u103 103),Z3617,(R u42 Z444 42)⟩,⟨Z796,(R u62 (R u42 Z2346 42) 62),(R (R Z4014 u60 60) u124 124),Z796⟩,⟨(R u7 Z1145 7),(R u62 Z2768 62),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u62 Z1515 62),(R (R Z3259 u123 123) u125 125),(R u62 Z1515 62),(R u62 Z1515 62)⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),(R Z1578 u27 27),Z3372,(R u66 Z87 66)⟩,⟨Z599,(R u37 Z1912 37),Z3757,Z599⟩,⟨Z924,(R Z2482 u108 108),Z924,Z924⟩,⟨Z1198,Z2837,Z1198,Z1198⟩⟩,⟨⟨Z261,Z1607,Z3452,Z261⟩,⟨(R u7 Z714 7),(R u57 (R u42 Z2074 42) 57),Z3827,(R u7 Z714 7)⟩,⟨Z995,(R (R Z2642 u113 113) u123 123),Z995,Z995⟩,⟨Z1227,(R u57 Z2920 57),Z1227,Z1227⟩⟩,⟨⟨(R u7 Z338 7),(R Z1654 u92 92),Z3528,(R u7 Z338 7)⟩,⟨Z770,(R u37 Z2291 37),Z3880,Z770⟩,⟨(R (R Z1072 u69 69) u81 81),(R u101 Z2729 101),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z1470,(R u57 Z3117 57),Z1470,Z1470⟩⟩,⟨⟨(R u90 (R u66 Z483 66) 90),(R u44 Z1836 44),Z3651,(R u90 (R u66 Z483 66) 90)⟩,⟨Z800,(R (R Z2380 u106 106) u126 126),(R (R Z4111 u60 60) u124 124),Z800⟩,⟨(R u71 Z1161 71),(R u62 Z2773 62),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1528,Z3298,Z1528,Z1528⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z1582,Z3382,(R (R Z163 u2 2) u3 3)⟩,⟨Z612,(R u101 Z1939 101),Z3782,Z612⟩,⟨(R u91 Z952 91),(R Z2487 u108 108),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1202,Z2850,Z1202,Z1202⟩⟩,⟨⟨Z287,Z1614,Z3472,Z287⟩,⟨(R u7 Z722 7),Z2214,Z3833,(R u7 Z722 7)⟩,⟨(R Z1018 u92 92),Z2647,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u57 Z1254 57),(R u57 Z2924 57),(R u57 Z1254 57),(R u57 Z1254 57)⟩⟩,⟨⟨(R u71 Z363 71),Z1712,Z3586,(R u71 Z363 71)⟩,⟨Z780,(R u101 Z2317 101),Z3961,Z780⟩,⟨Z1098,(R u50 Z2754 50),Z1098,Z1098⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R u62 (R Z3181 u58 58) 62) u64 64),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨(R u91 Z529 91),(R Z1866 u108 108),Z3666,(R u91 Z529 91)⟩,⟨Z804,Z2392,(R (R Z4159 u60 60) u124 124),Z804⟩,⟨(R u71 Z1172 71),(R (R Z2804 u114 114) u126 126),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1534,(R (R Z3311 u124 124) u126 126),Z1534,Z1534⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z1553,Z3322,(R u66 (R u65 Z63 65) 66)⟩,⟨Z567,(R u101 Z1891 101),Z3694,Z567⟩,⟨(R u50 Z877 50),Z2414,(R u50 Z877 50),(R u50 Z877 50)⟩,⟨Z1187,Z2813,Z1187,Z1187⟩⟩,⟨⟨(R u66 Z182 66),(R u91 Z1590 91),Z3390,(R u66 Z182 66)⟩,⟨Z675,(R Z2033 u39 39),Z3792,Z675⟩,⟨Z972,(R (R u50 Z2563 50) u58 58),Z972,Z972⟩,⟨Z1220,(R Z2883 u64 64),Z1220,Z1220⟩⟩,⟨⟨(R u7 Z305 7),(R Z1630 u64 64),Z3506,(R u7 Z305 7)⟩,⟨(R u71 Z748 71),(R u44 (R u42 Z2225 42) 44),Z3868,(R u71 Z748 71)⟩,⟨Z1025,(R u50 Z2659 50),Z1025,Z1025⟩,⟨(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),(R u57 Z3010 57),(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123)⟩⟩,⟨⟨(R u1 Z398 1),Z1765,Z3614,(R u1 Z398 1)⟩,⟨Z791,(R u62 Z2339 62),Z4009,Z791⟩,⟨Z1128,(R u62 (R u50 Z2764 50) 62),Z1128,Z1128⟩,⟨(R u62 Z1509 62),(R Z3233 u64 64),(R u62 Z1509 62),(R u62 Z1509 62)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z1563,Z3339,(R u66 (R u65 Z68 65) 66)⟩,⟨(R (R Z596 u92 92) u108 108),Z1905,Z3733,(R (R Z596 u92 92) u108 108)⟩,⟨(R u90 (R u66 Z907 66) 90),(R Z2430 u103 103),(R u90 (R u66 Z907 66) 90),(R u90 (R u66 Z907 66) 90)⟩,⟨Z1195,(R Z2832 u39 39),Z1195,Z1195⟩⟩,⟨⟨Z186,(R u91 Z1598 91),Z3434,Z186⟩,⟨Z704,Z2056,Z3823,Z704⟩,⟨Z991,Z2616,Z991,Z991⟩,⟨Z1224,Z2910,Z1224,Z1224⟩⟩,⟨⟨Z334,Z1641,Z3519,Z334⟩,⟨Z759,(R u44 (R u42 Z2236 42) 44),Z3876,Z759⟩,⟨(R Z1049 u5 5),Z2683,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R (R (R Z1418 u26 26) u27 27) u60 60),(R u62 (R u57 Z3110 57) 62),(R (R (R Z1418 u26 26) u27 27) u60 60),(R (R (R Z1418 u26 26) u27 27) u60 60)⟩⟩,⟨⟨(R u42 Z453 42),(R (R (R Z1814 u67 67) u97 97) u103 103),Z3619,(R u42 Z453 42)⟩,⟨Z797,(R u62 (R u42 Z2348 42) 62),Z4016,Z797⟩,⟨(R u7 Z1146 7),(R u62 (R u50 Z2770 50) 62),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u62 Z1516 62),(R (R Z3260 u123 123) u125 125),(R u62 Z1516 62),(R u62 Z1516 62)⟩⟩⟩,⟨⟨⟨Z141,(R Z1579 u27 27),Z3373,Z141⟩,⟨Z602,(R u37 Z1915 37),Z3776,Z602⟩,⟨(R (R Z938 u3 3) u27 27),(R Z2483 u108 108),(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨Z1199,Z2839,Z1199,Z1199⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z1609,Z3454,(R (R Z269 u2 2) u5 5)⟩,⟨(R u7 Z716 7),(R u44 (R u42 Z2128 42) 44),Z3828,(R u7 Z716 7)⟩,⟨Z996,(R (R Z2644 u113 113) u123 123),Z996,Z996⟩,⟨Z1228,(R u57 Z2921 57),Z1228,Z1228⟩⟩,⟨⟨(R u7 Z339 7),(R Z1655 u92 92),Z3531,(R u7 Z339 7)⟩,⟨Z772,Z2299,Z3881,Z772⟩,⟨(R (R Z1075 u69 69) u81 81),(R u101 Z2736 101),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨Z1471,(R u57 Z3118 57),Z1471,Z1471⟩⟩,⟨⟨Z493,Z1845,Z3661,Z493⟩,⟨Z801,Z2382,(R (R Z4144 u60 60) u124 124),Z801⟩,⟨(R u71 Z1163 71),Z2783,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1529,Z3299,Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z1583,Z3384,(R (R Z164 u2 2) u3 3)⟩,⟨Z628,Z2011,Z3783,Z628⟩,⟨(R u91 Z961 91),(R u57 (R u50 Z2490 50) 57),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1210,(R Z2855 u103 103),Z1210,Z1210⟩⟩,⟨⟨Z289,Z1617,Z3477,Z289⟩,⟨(R u71 Z736 71),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3835,(R u71 Z736 71)⟩,⟨(R Z1020 u92 92),(R u50 Z2648 50),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R (R u90 (R Z1335 u89 89) 90) u92 92),(R u57 Z2925 57),(R (R u90 (R Z1335 u89 89) 90) u92 92),(R (R u90 (R Z1335 u89 89) 90) u92 92)⟩⟩,⟨⟨(R u71 Z365 71),(R u50 (R u42 Z1726 42) 50),Z3589,(R u71 Z365 71)⟩,⟨Z783,Z2329,(R (R Z3977 u60 60) u124 124),Z783⟩,⟨Z1099,(R u62 Z2755 62),Z1099,Z1099⟩,⟨(R (R Z1499 u89 89) u125 125),(R u62 (R Z3183 u58 58) 62),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩⟩,⟨⟨(R u91 Z538 91),Z1867,Z3668,(R u91 Z538 91)⟩,⟨(R u1 Z814 1),Z2394,(R (R Z4162 u60 60) u124 124),(R u1 Z814 1)⟩,⟨(R u71 Z1174 71),Z2806,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u90 Z1537 90),(R (R Z3316 u124 124) u126 126),(R u90 Z1537 90),(R u90 Z1537 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z1556,Z3324,(R u66 (R u65 Z64 65) 66)⟩,⟨Z577,(R u101 Z1892 101),Z3710,Z577⟩,⟨(R u90 Z901 90),Z2418,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1191,Z2815,Z1191,Z1191⟩⟩,⟨⟨(R u66 Z183 66),(R u91 Z1591 91),Z3401,(R u66 Z183 66)⟩,⟨Z678,Z2051,Z3801,Z678⟩,⟨Z976,(R (R u50 Z2567 50) u58 58),Z976,Z976⟩,⟨Z1221,(R Z2885 u64 64),Z1221,Z1221⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1631 u64 64),Z3509,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u71 Z749 71),(R u44 (R u42 Z2227 42) 44),Z3873,(R u71 Z749 71)⟩,⟨Z1028,(R u50 Z2660 50),Z1028,Z1028⟩,⟨(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),(R u57 Z3011 57),(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123)⟩⟩,⟨⟨Z410,(R (R (R Z1787 u3 3) u33 33) u39 39),Z3615,Z410⟩,⟨Z794,(R u62 (R u42 Z2341 42) 62),Z4010,Z794⟩,⟨(R u7 Z1137 7),(R u50 Z2766 50),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u62 Z1510 62),(R Z3234 u64 64),(R u62 Z1510 62),(R u62 Z1510 62)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z1568,Z3353,(R u66 (R u65 Z70 65) 66)⟩,⟨(R (R Z597 u92 92) u108 108),(R u37 Z1909 37),Z3754,(R (R Z597 u92 92) u108 108)⟩,⟨Z917,(R Z2434 u103 103),Z917,Z917⟩,⟨Z1196,Z2833,Z1196,Z1196⟩⟩,⟨⟨Z187,Z1603,Z3439,Z187⟩,⟨Z705,Z2057,Z3825,Z705⟩,⟨Z992,Z2618,Z992,Z992⟩,⟨Z1225,Z2911,Z1225,Z1225⟩⟩,⟨⟨(R u7 Z336 7),Z1642,Z3521,(R u7 Z336 7)⟩,⟨Z761,(R u44 (R u42 Z2238 42) 44),Z3877,Z761⟩,⟨Z1051,Z2692,Z1051,Z1051⟩,⟨Z1447,(R u62 (R u57 Z3111 57) 62),Z1447,Z1447⟩⟩,⟨⟨(R u90 Z478 90),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3620,(R u90 Z478 90)⟩,⟨Z798,Z2359,(R (R Z4062 u60 60) u124 124),Z798⟩,⟨(R u7 Z1148 7),(R u62 (R u50 Z2771 50) 62),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 Z1520 62),(R Z3262 u123 123),(R u62 Z1520 62),(R u62 Z1520 62)⟩⟩⟩,⟨⟨⟨Z158,(R u91 Z1580 91),Z3375,Z158⟩,⟨Z605,(R u101 Z1936 101),Z3778,Z605⟩,⟨(R (R Z943 u3 3) u27 27),Z2485,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨Z1200,Z2841,Z1200,Z1200⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z1611,Z3458,(R (R Z270 u2 2) u5 5)⟩,⟨(R u7 Z719 7),(R (R u42 Z2142 42) u58 58),Z3829,(R u7 Z719 7)⟩,⟨Z1002,(R Z2645 u123 123),Z1002,Z1002⟩,⟨Z1231,(R u57 Z2922 57),Z1231,Z1231⟩⟩,⟨⟨(R u7 Z343 7),(R Z1657 u92 92),Z3534,(R u7 Z343 7)⟩,⟨Z775,(R u101 Z2304 101),Z3886,Z775⟩,⟨Z1076,(R u101 Z2742 101),Z1076,Z1076⟩,⟨Z1473,(R (R u62 (R Z3179 u58 58) 62) u64 64),Z1473,Z1473⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),Z1854,Z3663,(R (R Z519 u3 3) u27 27)⟩,⟨Z802,Z2385,(R (R Z4150 u60 60) u124 124),Z802⟩,⟨(R u71 Z1167 71),Z2795,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u90 Z1531 90),Z3300,(R u90 Z1531 90),(R u90 Z1531 90)⟩⟩⟩,⟨⟨⟨(R u66 Z179 66),(R u91 Z1584 91),Z3385,(R u66 Z179 66)⟩,⟨Z635,Z2025,Z3784,Z635⟩,⟨(R (R Z966 u67 67) u81 81),(R u57 (R u50 Z2493 50) 57),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨Z1213,Z2859,Z1213,Z1213⟩⟩,⟨⟨(R u66 Z290 66),Z1627,Z3500,(R u66 Z290 66)⟩,⟨(R u71 Z739 71),(R (R Z2218 u105 105) u108 108),Z3854,(R u71 Z739 71)⟩,⟨(R Z1021 u92 92),(R u50 Z2650 50),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u91 Z1384 91),(R u57 Z2926 57),(R u91 Z1384 91),(R u91 Z1384 91)⟩⟩,⟨⟨(R u71 Z366 71),(R u50 (R u42 Z1729 42) 50),Z3610,(R u71 Z366 71)⟩,⟨Z787,(R u42 Z2330 42),Z3994,Z787⟩,⟨Z1100,(R u62 (R u50 Z2758 50) 62),Z1100,Z1100⟩,⟨Z1500,(R (R u62 (R Z3184 u58 58) 62) u64 64),Z1500,Z1500⟩⟩,⟨⟨(R (R Z541 u67 67) u73 73),(R Z1869 u108 108),Z3670,(R (R Z541 u67 67) u73 73)⟩,⟨Z833,Z2401,(R (R Z4166 u60 60) u124 124),Z833⟩,⟨(R u71 Z1175 71),Z2807,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u90 Z1538 90),Z3318,(R u90 Z1538 90),(R u90 Z1538 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z1557,Z3328,(R u66 (R u65 Z65 65) 66)⟩,⟨(R Z593 u92 92),(R u101 Z1901 101),Z3712,(R Z593 u92 92)⟩,⟨(R u66 Z902 66),Z2420,(R u66 Z902 66),(R u66 Z902 66)⟩,⟨Z1193,Z2817,Z1193,Z1193⟩⟩,⟨⟨Z184,(R u91 Z1592 91),Z3427,Z184⟩,⟨Z699,Z2054,Z3818,Z699⟩,⟨Z981,Z2594,Z981,Z981⟩,⟨Z1222,Z2906,Z1222,Z1222⟩⟩,⟨⟨(R u71 Z320 71),(R Z1632 u64 64),Z3510,(R u71 Z320 71)⟩,⟨(R u71 Z751 71),(R u44 Z2230 44),Z3874,(R u71 Z751 71)⟩,⟨(R Z1044 u5 5),(R u50 Z2663 50),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u57 Z3013 57),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩⟩,⟨⟨Z440,Z1799,Z3616,Z440⟩,⟨Z795,(R u62 Z2345 62),Z4013,Z795⟩,⟨(R u7 Z1143 7),(R u62 Z2767 62),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1514,(R (R Z3258 u123 123) u125 125),Z1514,Z1514⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z1569,Z3359,(R u66 (R u65 Z71 65) 66)⟩,⟨(R (R Z598 u92 92) u108 108),(R u37 Z1911 37),Z3756,(R (R Z598 u92 92) u108 108)⟩,⟨Z921,Z2435,Z921,Z921⟩,⟨Z1197,Z2834,Z1197,Z1197⟩⟩,⟨⟨Z247,Z1606,Z3451,Z247⟩,⟨(R u7 Z713 7),(R u57 (R u42 Z2070 42) 57),Z3826,(R u7 Z713 7)⟩,⟨Z993,(R (R Z2641 u113 113) u123 123),Z993,Z993⟩,⟨Z1226,(R u57 Z2919 57),Z1226,Z1226⟩⟩,⟨⟨(R u7 Z337 7),(R Z1653 u92 92),Z3524,(R u7 Z337 7)⟩,⟨Z764,Z2276,Z3879,Z764⟩,⟨Z1058,Z2722,Z1058,Z1058⟩,⟨Z1469,(R u62 (R u57 Z3112 57) 62),Z1469,Z1469⟩⟩,⟨⟨(R u90 (R u66 Z480 66) 90),Z1818,Z3645,(R u90 (R u66 Z480 66) 90)⟩,⟨Z799,Z2370,(R (R Z4076 u60 60) u124 124),Z799⟩,⟨(R u7 Z1149 7),(R u50 Z2772 50),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u90 Z1527 90),(R (R Z3263 u123 123) u125 125),(R u90 Z1527 90),(R u90 Z1527 90)⟩⟩⟩,⟨⟨⟨Z161,Z1581,Z3380,Z161⟩,⟨Z609,(R u101 Z1937 101),Z3780,Z609⟩,⟨(R u91 Z948 91),(R Z2486 u108 108),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1201,Z2843,Z1201,Z1201⟩⟩,⟨⟨(R u66 Z285 66),Z1612,Z3469,(R u66 Z285 66)⟩,⟨(R u7 Z720 7),Z2170,Z3830,(R u7 Z720 7)⟩,⟨(R Z1017 u92 92),(R (R Z2646 u113 113) u123 123),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u57 Z1253 57),(R u57 Z2923 57),(R u57 Z1253 57),(R u57 Z1253 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z1658 u92 92),Z3585,(R u71 Z362 71)⟩,⟨Z777,(R u101 Z2311 101),(R (R Z3957 u60 60) u124 124),Z777⟩,⟨Z1092,Z2753,Z1092,Z1092⟩,⟨(R (R Z1495 u89 89) u125 125),(R (R u62 (R Z3180 u58 58) 62) u64 64),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩⟩,⟨⟨(R u91 Z525 91),(R Z1865 u108 108),Z3665,(R u91 Z525 91)⟩,⟨Z803,Z2386,Z4158,Z803⟩,⟨(R u71 Z1171 71),(R (R Z2800 u114 114) u126 126),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u90 Z1532 90),Z3310,(R u90 Z1532 90),(R u90 Z1532 90)⟩⟩⟩,⟨⟨⟨(R u66 Z180 66),(R u91 Z1585 91),Z3386,(R u66 Z180 66)⟩,⟨(R (R Z647 u69 69) u73 73),Z2030,Z3786,(R (R Z647 u69 69) u73 73)⟩,⟨Z970,(R u57 (R u50 Z2497 50) 57),Z970,Z970⟩,⟨Z1215,Z2862,Z1215,Z1215⟩⟩,⟨⟨Z293,(R Z1628 u64 64),Z3501,Z293⟩,⟨(R u71 Z742 71),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3861,(R u71 Z742 71)⟩,⟨(R Z1022 u92 92),(R u50 Z2651 50),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R (R u91 (R Z1388 u89 89) 91) u92 92),(R u57 Z2927 57),(R (R u91 (R Z1388 u89 89) 91) u92 92),(R (R u91 (R Z1388 u89 89) 91) u92 92)⟩⟩,⟨⟨(R u71 Z368 71),(R u66 Z1751 66),Z3612,(R u71 Z368 71)⟩,⟨Z788,(R u62 Z2332 62),Z3995,Z788⟩,⟨Z1102,(R u50 Z2760 50),Z1102,Z1102⟩,⟨(R u62 Z1504 62),Z3211,(R u62 Z1504 62),(R u62 Z1504 62)⟩⟩,⟨⟨Z546,(R Z1870 u108 108),Z3689,Z546⟩,⟨Z864,(R Z2404 u39 39),Z864,Z864⟩,⟨Z1182,Z2808,Z1182,Z1182⟩,⟨(R u90 Z1543 90),Z3319,(R u90 Z1543 90),(R u90 Z1543 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2263817 ok2263817)
