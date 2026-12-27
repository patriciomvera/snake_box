import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2364902 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 14362402902) (lf 286725) (lf 286725)) (lf 15503581351) (lf 12175328519692063703106) (lf 8855513644349823500462)) (node (node (lf 647185) (lf 126455380754476) (lf 647185) (lf 647185)) (lf 16040452267) (lf 122609976533143) (lf 140754603065534)) (node (node (lf 84023517546408279781031942) (lf 138551351017536) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 855787295844155546) (lf 53332690034719) (lf 3178789)) (node (node (lf 10671579287) (lf 138552827412566) (lf 10671579287) (lf 10671579287)) (lf 9371806279240076607646) (lf 66528037642313) (lf 3408225))) (node (node (node (lf 2483101701) (lf 102264782405656) (lf 2483101701) (lf 2483101701)) (lf 58827831894059) (lf 14027432133) (lf 8892402629997261095088)) (node (node (lf 5436219409) (lf 125356405981236) (lf 5436219409) (lf 5436219409)) (lf 132503030849709) (lf 123709622493385) (lf 141304224686273)) (node (node (lf 1261025489527668744) (lf 16643981379) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 68723839311925) (lf 1843297) (lf 3473717)) (node (node (lf 53330676293657) (lf 139653412798566) (lf 53330676293657) (lf 53330676293657)) (lf 1614019) (lf 16712016073) (lf 3342703))) (node (node (node (lf 73735) (lf 94568469331996) (lf 73735) (lf 73735)) (lf 59926672416781) (lf 1695943) (lf 991335)) (node (node (lf 10134659219) (lf 125356540198966) (lf 10134659219) (lf 10134659219)) (lf 169328817643556) (lf 68725987057755) (lf 3514795)) (node (node (lf 981886983952621714) (lf 139651399532616) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557073053) (lf 59930430971973) (lf 3506497)) (node (lf 8265006124671624741008) (lf 8412634141899923931268) (lf 68727060930637) (lf 3187075))) (node (node (node (lf 10268844169) (lf 136349911810076) (lf 10268844169) (lf 10268844169)) (lf 8707709976289488486564) (lf 123709085524113) (lf 17249018073)) (node (node (lf 86321931657363) (lf 126456320278586) (lf 86321931657363) (lf 86321931657363)) (lf 2039991) (lf 139103053766813) (lf 3391763)) (node (node (lf 8117414157133615939724) (lf 16913129596) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115691405487) (lf 130857454854342) (lf 3178833)) (node (lf 11611185315) (lf 12101532526851584983048) (lf 139104127393965) (lf 11543830572)))) (node (node (node (node (lf 1204357) (lf 15435874311) (lf 1204357) (lf 1204357)) (lf 1368229) (lf 1925325) (lf 62129722499121)) (node (node (lf 647215) (lf 139649520484396) (lf 647215) (lf 647215)) (lf 8781505959783715651750) (lf 118761685827734) (lf 141304359002361)) (node (node (lf 118209782161559) (lf 1695939) (lf 118209782161559) (lf 118209782161559)) (lf 103366643761306) (lf 105785658223678075989245982) (lf 3309863)) (node (node (lf 14966579351) (lf 131956428636256) (lf 14966579351) (lf 14966579351)) (lf 35738356162593) (lf 128108608659657) (lf 3539297))) (node (node (node (lf 2483200005) (lf 109961363914776) (lf 2483200005) (lf 2483200005)) (lf 129204361732267) (lf 14832738501) (lf 2072825)) (node (node (lf 10805715081) (lf 138550545711156) (lf 10805715081) (lf 10805715081)) (lf 12953460909) (lf 9150593986187708924056) (lf 3162371)) (node (node (lf 50031738724379) (lf 17046683715) (lf 50031738724379) (lf 50031738724379)) (lf 68723570810925) (lf 12986944728738600452128) (lf 3408183)) (node (node (lf 123705863954585) (lf 138555109113976) (lf 123705863954585) (lf 123705863954585)) (lf 55531042054213) (lf 16040960235) (lf 3482023))) (node (node (node (lf 1122439) (lf 105563585773596) (lf 1122439) (lf 1122439)) (lf 90673421238059478307602444) (lf 62128917192781) (lf 1040471)) (node (node (lf 1220629) (lf 138550679928886) (lf 1220629) (lf 1220629)) (lf 1482917) (lf 53332555767837) (lf 3227913)) (node (node (lf 85837127663781805736280076) (lf 14362992726) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 139100905906333) (lf 1603340847951945796) (lf 3342661)) (node (lf 1306066984232058915) (lf 98530627489893313900199942) (lf 68726792233005) (lf 3416479))) (node (node (node (lf 9887797112474236461060) (lf 100067101294636) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8707709976289488437388) (lf 1744981) (lf 208915598639164)) (node (node (lf 117108525703317) (lf 139650460008506) (lf 117108525703317) (lf 117108525703317)) (lf 2039989) (lf 123709890863261) (lf 3277079)) (node (node (lf 2214846487) (lf 123159530176596) (lf 2214846487) (lf 2214846487)) (lf 140200686117039) (lf 1071984270166769830) (lf 3473749)) (node (lf 11611185285) (lf 119310502125765) (lf 1957999) (lf 12214919222)))) (node (node (node (node (lf 1335431) (lf 16644104312) (lf 1335431) (lf 1335431)) (lf 1368201) (lf 1925339) (lf 111225344864161882050265136)) (node (node (lf 1695889) (lf 12080144436) (lf 1695889) (lf 1695889)) (lf 62126769446959) (lf 119311441764553) (lf 141304358969585)) (node (node (lf 7895918115861830975622) (lf 14362894422) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35738222026781) (lf 123710025162911) (lf 3522861)) (node (node (lf 18144022470681) (lf 126459138850916) (lf 18144022470681) (lf 18144022470681)) (lf 1441187619047702560) (lf 16175145191) (lf 3359079))) (node (node (node (lf 11074084997) (lf 117657945423896) (lf 11074084997) (lf 11074084997)) (lf 129205167055019) (lf 15906480269) (lf 2072805)) (node (node (lf 14027071633) (lf 12214362166) (lf 14027071633) (lf 14027071633)) (lf 132504104607917) (lf 6376087579) (lf 3252619)) (node (node (lf 120407194837147) (lf 116561655005256) (lf 120407194837147) (lf 120407194837147)) (lf 106115557187741) (lf 141302345490653) (lf 3211583)) (node (lf 123705863938201) (lf 46734412128261) (lf 1941613) (lf 3342711))) (node (node (node (lf 1122313) (lf 10469629980) (lf 1122313) (lf 1122313)) (lf 103915460059301) (lf 62128917192721) (lf 712759)) (node (node (lf 46732801122323) (lf 13087752250) (lf 46732801122323) (lf 46732801122323)) (lf 12819292311) (lf 68725718556701) (lf 3326221)) (node (node (lf 86322065875085) (lf 15302516836) (lf 86322065875085) (lf 86322065875085)) (lf 35738356244511) (lf 13134568226422339960868) (lf 3424585)) (node (lf 1351717) (lf 8486430125394151096454) (lf 130307900350637) (lf 3539325))) (node (node (node (lf 95118293082253) (lf 13087637548) (lf 95118293082253) (lf 95118293082253)) (lf 7449485359) (lf 186922681532436) (lf 17249050813)) (node (node (lf 1237015) (lf 13893107776) (lf 1237015) (lf 1237015)) (lf 2039961) (lf 139103053717661) (lf 3490073)) (node (node (lf 6375596059) (lf 136353669906516) (lf 6375596059) (lf 6375596059)) (lf 140200551866551) (lf 66527500755045) (lf 3490139)) (node (lf 125905692565637) (lf 8560262138234951729288) (lf 132507192090855) (lf 548871)))) (node (node (node (node (lf 873787397950718084) (lf 85772107743256) (lf 873787397950718084) (lf 873787397950718084)) (lf 1044931881714614408) (lf 5436448781) (lf 141303419363565)) (node (node (lf 1140957193) (lf 13893009460) (lf 1140957193) (lf 1140957193)) (lf 11215908654132681342992) (lf 136904298930391) (lf 141304358904001)) (node (node (lf 10330320810210796666888) (lf 15435874371) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 68723570860085) (lf 140202699612319) (lf 3326257)) (node (node (lf 35736342732825) (lf 139653278580836) (lf 35736342732825) (lf 35736342732825)) (lf 17248559295) (lf 16712016101) (lf 3211631))) (node (node (node (lf 13221666949) (lf 131951596797976) (lf 13221666949) (lf 13221666949)) (lf 1417261) (lf 647239) (lf 1876149)) (node (node (lf 1543675923) (lf 13893025846) (lf 1543675923) (lf 1543675923)) (lf 16174686353) (lf 14967070875) (lf 3326211)) (node (node (lf 102815008776339) (lf 126457259802696) (lf 102815008776339) (lf 102815008776339)) (lf 139100906021045) (lf 9445746397716005126304) (lf 3375425)) (node (lf 123705863905425) (lf 112713432342661) (lf 68726792478765) (lf 3449251))) (node (node (node (lf 9740205138888510980100) (lf 123155772080156) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 103915728511141) (lf 132506252353741) (lf 17249018073)) (node (node (lf 46730922074117) (lf 116560715481146) (lf 46730922074117) (lf 46730922074117)) (lf 1499317) (lf 139103322218715) (lf 3260687)) (node (node (lf 121508719730829) (lf 16107823216) (lf 121508719730829) (lf 121508719730829)) (lf 69823350956087) (lf 7449944167) (lf 3244363)) (node (lf 55528894341157) (lf 44535120437257) (lf 139104396091597) (lf 10201653272))) (node (node (node (lf 112711552835717) (lf 116559775957036) (lf 112711552835717) (lf 112711552835717)) (lf 12819243183) (lf 1761367) (lf 1720444884026638398)) (node (node (lf 30238650343447) (lf 125357211287616) (lf 30238650343447) (lf 30238650343447)) (lf 1414164371881811994) (lf 9298154428528259072156) (lf 3490077)) (node (node (lf 10805829787) (lf 125358687682646) (lf 10805829787) (lf 10805829787)) (lf 140200551833759) (lf 66527500755017) (lf 3277151)) (node (lf 10847144907794593103878) (lf 745549) (lf 132507192058031) (lf 1695879))))) (node (node (node (node (node (lf 286739) (lf 15033171975) (lf 286739) (lf 286739)) (lf 15503646887) (lf 1695949) (lf 9372022478413690945710)) (node (node (lf 253959) (lf 131952938975276) (lf 253959) (lf 253959)) (lf 12819226791) (lf 122060287959238) (lf 140754602934462)) (node (node (lf 118207768879251) (lf 139650862661696) (lf 118207768879251) (lf 118207768879251)) (lf 104466222637226) (lf 53332690001951) (lf 3195173)) (node (node (lf 12819095707) (lf 139652339056726) (lf 12819095707) (lf 12819095707)) (lf 1581121) (lf 13282160193960349040712) (lf 3440993))) (node (node (node (lf 4630585349) (lf 105563317338136) (lf 4630585349) (lf 4630585349)) (lf 10994736874783114616866) (lf 14832771277) (lf 9445818464107209818288)) (node (node (lf 9731940489) (lf 126455917625396) (lf 9731940489) (lf 9731940489)) (lf 12953460911) (lf 136904298930389) (lf 141303956250849)) (node (node (lf 7969714099905612644488) (lf 16644595832) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35738221912093) (lf 1585320401457348688) (lf 3506485)) (node (node (lf 53330676293649) (lf 136355548954736) (lf 53330676293649) (lf 53330676293649)) (lf 1630403) (lf 1925227) (lf 3408241))) (node (node (node (lf 188423) (lf 98966515908636) (lf 188423) (lf 188423)) (lf 90673421238059478307651620) (lf 1827023) (lf 991319)) (node (node (lf 10403094675) (lf 126456051843126) (lf 10403094675) (lf 10403094675)) (lf 169328817643540) (lf 68725718605909) (lf 3547567)) (node (node (lf 1286173) (lf 14227767375) (lf 1286173) (lf 1286173)) (lf 139101174472877) (lf 59930430971941) (lf 3522881)) (node (lf 1335331) (lf 8412670170696942895236) (lf 68727060930605) (lf 3219847))) (node (node (node (lf 13490069641) (lf 138548935098396) (lf 13490069641) (lf 13490069641)) (lf 8707655931444491223180) (lf 132505178546321) (lf 2072701)) (node (node (lf 99516339626131) (lf 131953878499386) (lf 99516339626131) (lf 99516339626131)) (lf 16711606425) (lf 123709890928845) (lf 3162391)) (node (node (lf 8117414155484147122316) (lf 17046683727) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115691405471) (lf 130857454854310) (lf 3342673)) (node (lf 15369281699) (lf 12101532530700077023240) (lf 9298240007368016167116) (lf 12080021511)))) (node (node (node (node (lf 1335429) (lf 15436144742) (lf 1335429) (lf 1335429)) (lf 15637733541) (lf 1794255) (lf 62129454063665)) (node (node (lf 9961593105864873607174) (lf 100067638165556) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1450033) (lf 999917878962077846) (lf 141304359002353)) (node (node (lf 118209782145171) (lf 14227767363) (lf 118209782145171) (lf 118209782145171)) (lf 1548349) (lf 123710025195735) (lf 3326247)) (node (node (lf 14966841503) (lf 136354475212896) (lf 14966841503) (lf 14966841503)) (lf 35738221944865) (lf 15638257893) (lf 3391845))) (node (node (node (lf 4630814725) (lf 10201194520) (lf 4630814725) (lf 4630814725)) (lf 102815948431523) (lf 15906480325) (lf 2040037)) (node (node (lf 11879456905) (lf 139650057355316) (lf 11879456905) (lf 11879456905)) (lf 11879686289) (lf 1794139) (lf 3187075)) (node (node (lf 10404368998033204142098) (lf 17047249022) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570810909) (lf 1585320401457250336) (lf 3359035)) (node (node (lf 123708011454623) (lf 139654620758136) (lf 123708011454623) (lf 123708011454623)) (lf 46734143692805) (lf 15906726059) (lf 3506545))) (node (node (node (lf 1237127) (lf 10469531676) (lf 1237127) (lf 1237127)) (lf 97318390292645) (lf 62128917192777) (lf 1040439)) (node (node (lf 29138736029715) (lf 139650191573046) (lf 29138736029715) (lf 29138736029715)) (lf 1499191) (lf 68725987057741) (lf 3326217)) (node (node (lf 85837127663781805736230924) (lf 15033172047) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1564735) (lf 1603340847951945764) (lf 3227975)) (node (lf 11476967587) (lf 98531217821735768159698950) (lf 132507057873125) (lf 3441021))) (node (node (node (lf 9887797121270329483268) (lf 102266124582956) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1433647) (lf 51132995510293) (lf 1711436585126035516)) (node (node (lf 99516339626117) (lf 13087801408) (lf 99516339626117) (lf 99516339626117)) (lf 1581209) (lf 139103322218653) (lf 3375385)) (node (node (lf 4228128799) (lf 125358553464916) (lf 4228128799) (lf 4228128799)) (lf 140200686117023) (lf 130857387475110) (lf 3490133)) (node (lf 15369347237) (lf 128107668906183) (lf 62129856929895) (lf 12482723847)))) (node (node (node (node (lf 1335443) (lf 16912539772) (lf 1335443) (lf 1335443)) (lf 1908903) (lf 1053962173398220994) (lf 13577312605488510795824)) (node (node (lf 1695903) (lf 13087703092) (lf 1695903) (lf 1695903)) (lf 35737416605713) (lf 136903762043093) (lf 141304358969569)) (node (node (lf 7896026205551489900678) (lf 15033172035) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 68723839311931) (lf 140202833862815) (lf 3178801)) (node (node (lf 35736342749209) (lf 131956697071716) (lf 35736342749209) (lf 35736342749209)) (lf 1441187619047604256) (lf 16712016103) (lf 3309929))) (node (node (node (lf 13221568645) (lf 123155503644696) (lf 13221568645) (lf 13221568645)) (lf 129205167022243) (lf 8707854109071898083468) (lf 2072789)) (node (node (lf 14027202705) (lf 13087719478) (lf 14027202705) (lf 14027202705)) (lf 132503030833297) (lf 1558297154291458074) (lf 3260675)) (node (node (lf 102814874558611) (lf 117661166649416) (lf 102814874558611) (lf 102814874558611)) (lf 139101174472891) (lf 9445746397716005191888) (lf 3277119)) (node (lf 106113677893777) (lf 55531042021381) (lf 62129722712165) (lf 3375481))) (node (node (node (lf 40133852209157) (lf 13892812828) (lf 40133852209157) (lf 40133852209157)) (lf 95119232770189) (lf 101553901283135817486237712) (lf 13798732086665336766518)) (node (node (lf 29139004497941) (lf 109963645616186) (lf 29139004497941) (lf 29139004497941)) (lf 12282290327) (lf 105180088500219139439820828) (lf 3162383)) (node (node (lf 121506572230805) (lf 15435874383) (lf 121506572230805) (lf 121506572230805)) (lf 69823350956091) (lf 15906676933) (lf 3490121)) (node (lf 29140078338083) (lf 8486466157489704943750) (lf 139104127639725) (lf 3359103))) (node (node (node (lf 112710479126669) (lf 109962706092076) (lf 112710479126669) (lf 112710479126669)) (lf 4228243499) (lf 1531274456545656852) (lf 1153060608667254972)) (node (node (lf 17044108140563) (lf 116561118134336) (lf 17044108140563) (lf 17044108140563)) (lf 1116998272919437464) (lf 139103053652125) (lf 3522841)) (node (node (lf 4228112407) (lf 138552693194836) (lf 4228112407) (lf 4228112407)) (lf 140200551866543) (lf 57731273498697) (lf 3244381)) (node (lf 8412526040113556504708) (lf 8560262142083443769480) (lf 140203907735787) (lf 1597447)))) (node (node (node (node (lf 1089541) (lf 94568200896536) (lf 1089541) (lf 1089541)) (lf 1400875) (lf 6241755205) (lf 141303419363505)) (node (node (lf 2214731785) (lf 116560312827956) (lf 2214731785) (lf 2214731785)) (lf 11216124826914795126800) (lf 123709622509721) (lf 141304358772929)) (node (node (lf 1261025489527685140) (lf 15436636262) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 68723570860077) (lf 140202699579551) (lf 3375413)) (node (node (lf 53330676293661) (lf 131956831289446) (lf 53330676293661) (lf 53330676293661)) (lf 9445602264933595480224) (lf 136905372803273) (lf 3244399))) (node (node (node (lf 13221798021) (lf 136349643374616) (lf 13221798021) (lf 13221798021)) (lf 26941055131661) (lf 778319) (lf 1745077)) (node (node (lf 1812111379) (lf 116560447045686) (lf 1812111379) (lf 1812111379)) (lf 132504104607889) (lf 122060556427418) (lf 3350935)) (node (node (lf 120409073901723) (lf 131954818023496) (lf 120409073901723) (lf 120409073901723)) (lf 103916399599773) (lf 9445746397715736690848) (lf 3408193)) (node (lf 123708011454617) (lf 117111478853765) (lf 68727060930661) (lf 3473785))) (node (node (node (lf 9731907717) (lf 125354795368476) (lf 9731907717) (lf 9731907717)) (lf 97318390243469) (lf 123709085556881) (lf 2105593)) (node (node (lf 46732801155093) (lf 117660227125306) (lf 46732801155093) (lf 46732801155093)) (lf 12282405017) (lf 123709890977949) (lf 3293455)) (node (node (lf 6936696433977169445004) (lf 16643981391) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 69823350956079) (lf 13208364209916567142438) (lf 3260747)) (node (lf 55528894275589) (lf 57729259970569) (lf 139104396091565) (lf 10469212167))) (node (node (node (lf 112711552966797) (lf 117659287601196) (lf 112711552966797) (lf 112711552966797)) (lf 16040468655) (lf 6376054807) (lf 141304358887647)) (node (node (lf 47830836387863) (lf 126456722931776) (lf 47830836387863) (lf 47830836387863)) (lf 1414163272302936090) (lf 9298167940976408625308) (lf 3522845)) (node (node (lf 10805829783) (lf 126458199326806) (lf 10805829783) (lf 10805829783)) (lf 7084410014100092207262) (lf 66528037642341) (lf 3318163)) (node (lf 10847144912193109417990) (lf 876621) (lf 140203907735727) (lf 14227767303))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15033491552) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875298467) (lf 1679555) (lf 1974385)) (node (node (lf 385031) (lf 136350985551916) (lf 385031) (lf 385031)) (lf 16040452263) (lf 999917878962077846) (lf 1153061708313116862)) (node (node (lf 100615985504407) (lf 1695811) (lf 100615985504407) (lf 100615985504407)) (lf 104466222637210) (lf 105784551419033653416149022) (lf 3309861)) (node (node (lf 14966579355) (lf 125359358771296) (lf 14966579355) (lf 14966579355)) (lf 35738356260913) (lf 132506789404901) (lf 3490145))) (node (node (node (lf 2483134469) (lf 10201096216) (lf 2483134469) (lf 2483134469)) (lf 96218878664867) (lf 15906513101) (lf 9445818464106941382832)) (node (node (lf 10805715085) (lf 131953475846196) (lf 10805715085) (lf 10805715085)) (lf 16174686383) (lf 136904298930329) (lf 141303956250817)) (node (node (lf 1269787) (lf 16912449603) (lf 1269787) (lf 1269787)) (lf 68723839311917) (lf 12986944728738600452128) (lf 3522869)) (node (node (lf 106113677910173) (lf 138554572243056) (lf 106113677910173) (lf 106113677910173)) (lf 1613893) (lf 7315742763) (lf 3441009))) (node (node (node (lf 319495) (lf 100066027552796) (lf 319495) (lf 319495)) (lf 90673421238059478307651596) (lf 1958095) (lf 991287)) (node (node (lf 10403111059) (lf 131953610063926) (lf 10403111059) (lf 10403111059)) (lf 169328347742228) (lf 53332555767885) (lf 3178761)) (node (node (lf 85837127537679366701088780) (lf 14228774996) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 139101174472861) (lf 57731139018789) (lf 3547567)) (node (lf 2617548835) (lf 8412670172895966150788) (lf 68726792429645) (lf 3375485))) (node (node (node (lf 13490135177) (lf 139648446742556) (lf 13490135177) (lf 13490135177)) (lf 8707709976289488486540) (lf 132506252353681) (lf 208915598770268)) (node (node (lf 117108525670547) (lf 136351925076026) (lf 117108525670547) (lf 117108525670547)) (lf 1581237) (lf 123709890928797) (lf 3211543)) (node (node (lf 8117414157133615890572) (lf 17047347326) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 140200686117051) (lf 1071984270166769830) (lf 3391829)) (node (lf 125905692565667) (lf 12101532530700077006856) (lf 8855504637150434525356) (lf 12080701492)))) (node (node (node (node (lf 1597573) (lf 16107233392) (lf 1597573) (lf 1597573)) (lf 1450151) (lf 1925327) (lf 13577312605488510992464)) (node (node (lf 1302673) (lf 102266661453876) (lf 1302673) (lf 1302673)) (lf 35737416622125) (lf 122060220711062) (lf 141304359002337)) (node (node (lf 118209782210711) (lf 14228676692) (lf 118209782210711) (lf 118209782210711)) (lf 35738222026805) (lf 140202833862875) (lf 3326251)) (node (node (lf 8191210140627843104918) (lf 138553498501216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11806208975238779502624) (lf 136905372803303) (lf 3424613))) (node (node (node (lf 9463472261) (lf 13892780056) (lf 9463472261) (lf 9463472261)) (lf 129205167038635) (lf 15906611405) (lf 2040021)) (node (node (lf 14026940553) (lf 102266795671606) (lf 14026940553) (lf 14026940553)) (lf 16174686381) (lf 6376104027) (lf 3195139)) (node (node (lf 87421711769747) (lf 13422420040) (lf 87421711769747) (lf 87421711769747)) (lf 95509714816837451367415836) (lf 1585320401323032608) (lf 3440955)) (node (node (lf 88521223381137) (lf 139654889193596) (lf 88521223381137) (lf 88521223381137)) (lf 55530236715013) (lf 16040943787) (lf 3228023))) (node (node (node (lf 1368199) (lf 13087506460) (lf 1368199) (lf 1368199)) (lf 97318390292621) (lf 53331750363153) (lf 843863)) (node (node (lf 46730922074131) (lf 105565599039546) (lf 46730922074131) (lf 46730922074131)) (lf 4228309015) (lf 68725987057693) (lf 3178765)) (node (node (lf 88521223397525) (lf 15034081376) (lf 88521223397525) (lf 88521223397525)) (lf 35738356244535) (lf 1603338648727093284) (lf 3342663)) (node (lf 11476983971) (lf 127008023060679) (lf 139104396091627) (lf 3473789))) (node (node (node (lf 86321394720901) (lf 105564659515436) (lf 86321394720901) (lf 86321394720901)) (lf 3288719403) (lf 186923151433796) (lf 1711436585126035516)) (node (node (lf 117108525670533) (lf 109964048269376) (lf 117108525670533) (lf 117108525670533)) (lf 2040001) (lf 139103053717709) (lf 3408153)) (node (node (lf 2080595991) (lf 126458065109076) (lf 2080595991) (lf 2080595991)) (lf 105015911309487) (lf 1908841) (lf 3539285)) (node (lf 15369281669) (lf 8560262142083443769540) (lf 110621361578709332299202606) (lf 12483354682)))) (node (node (node (node (lf 1597587) (lf 17046683655) (lf 1597587) (lf 1597587)) (lf 11879620745) (lf 1679437) (lf 13577312605488242360368)) (node (node (lf 927837191354318982) (lf 109963242962996) (lf 927837191354318982) (lf 927837191354318982)) (lf 62126769446957) (lf 119311441764505) (lf 141304358969537)) (node (node (lf 1253401) (lf 15033983072) (lf 1253401) (lf 1253401)) (lf 33539064504365) (lf 140202699612375) (lf 3211569)) (node (node (lf 53328528793625) (lf 136354743648356) (lf 53328528793625) (lf 53328528793625)) (lf 1441187618913386528) (lf 15638257865) (lf 3359083))) (node (node (node (lf 10000375941) (lf 125354526933016) (lf 10000375941) (lf 10000375941)) (lf 1053937981860438178) (lf 1695823) (lf 2072757)) (node (node (lf 7674638256168252833928) (lf 109963377180726) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460881) (lf 14967087323) (lf 3285391)) (node (node (lf 120407060603027) (lf 123158724870216) (lf 120407060603027) (lf 120407060603027)) (lf 103916399665325) (lf 8302034753247350751392) (lf 3326271)) (node (lf 123705863938193) (lf 97926681079912863791333380) (lf 68727060930667) (lf 3408249))) (node (node (node (lf 40133852274697) (lf 116558702215196) (lf 40133852274697) (lf 40133852274697)) (lf 130303739125925) (lf 101553901350691461298487312) (lf 2039929)) (node (node (lf 46731190542357) (lf 12482895930) (lf 46731190542357) (lf 46731190542357)) (lf 104465886920854) (lf 105181121531399715726917660) (lf 3211535)) (node (node (lf 121506572230797) (lf 15436734566) (lf 121506572230797) (lf 121506572230797)) (lf 35738356211759) (lf 1062977070777794724) (lf 3162443)) (node (lf 55528357404707) (lf 1646665) (lf 139104396091621) (lf 3383707))) (node (node (node (lf 112711552868493) (lf 11543371820) (lf 112711552868493) (lf 112711552868493)) (lf 7449600047) (lf 1531274456545656852) (lf 2089087)) (node (node (lf 30238247673875) (lf 117660629778496) (lf 30238247673875) (lf 30238247673875)) (lf 1531963) (lf 9298167940976811344076) (lf 3195163)) (node (node (lf 6375596055) (lf 139652204838996) (lf 6375596055) (lf 6375596055)) (lf 140200551866527) (lf 66528037642343) (lf 3277149)) (node (lf 1368103) (lf 8560262142083443753096) (lf 132507192090799) (lf 1695751)))) (node (node (node (node (lf 872488965) (lf 98966247473176) (lf 872488965) (lf 872488965)) (lf 32438613270563) (lf 5167947789) (lf 9445818464107210014928)) (node (node (lf 3288473609) (lf 117659824472116) (lf 3288473609) (lf 3288473609)) (lf 11879702701) (lf 136903762043081) (lf 141304224751857)) (node (node (lf 1261021641035644936) (lf 16107044931) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 35738221977645) (lf 8265145767599913156766) (lf 3391797)) (node (node (lf 35736342700049) (lf 136354877866086) (lf 35736342700049) (lf 35736342700049)) (lf 565315) (lf 16712081641) (lf 3285391))) (node (node (node (lf 7231862348606289805445) (lf 138548666662936) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 59926403964965) (lf 909391) (lf 1135043460841767092)) (node (node (lf 1812127763) (lf 117659958689846) (lf 1812127763) (lf 1812127763)) (lf 1482805) (lf 1810525) (lf 3416479)) (node (node (lf 120409073868947) (lf 136352864600136) (lf 120409073868947) (lf 120409073868947)) (lf 139100906021037) (lf 9445746396616225063072) (lf 3440961)) (node (lf 123708011454609) (lf 125907571875973) (lf 62129722662989) (lf 3506553))) (node (node (node (lf 110510650499205) (lf 126454307012636) (lf 110510650499205) (lf 110510650499205)) (lf 130304007577741) (lf 132505178579089) (lf 2040025)) (node (node (lf 46732801187861) (lf 123157785346106) (lf 46732801187861) (lf 46732801187861)) (lf 1581239) (lf 139103053766869) (lf 3326223)) (node (node (lf 8117288054694580748428) (lf 16644694136) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 69823350956063) (lf 131407277777095) (lf 3293515)) (node (lf 10773132750418740527108) (lf 57729796874249) (lf 132507057627309) (lf 10470088732))) (node (node (node (lf 918828891648401540) (lf 123156845821996) (lf 918828891648401540) (lf 918828891648401540)) (lf 11745452199) (lf 1540282755446259734) (lf 140203773386943)) (node (node (lf 47832447000599) (lf 131954281152576) (lf 47832447000599) (lf 47832447000599)) (lf 1414164371814563866) (lf 1826911) (lf 3359011)) (node (node (lf 12819112095) (lf 131955757547606) (lf 12819112095) (lf 12819112095)) (lf 9371810785588751483038) (lf 62129454227529) (lf 3342687)) (node (lf 15503515811) (lf 745551) (lf 140203773485287) (lf 14228185172))))) (node (node (node (node (node (lf 1106053) (lf 15301640199) (lf 1106053) (lf 1106053)) (lf 8486322024707295297670) (lf 1794253) (lf 62129856716849)) (node (node (lf 647199) (lf 138550008840236) (lf 647199) (lf 647199)) (lf 16040583343) (lf 122060287959190) (lf 140203706269886)) (node (node (lf 118208171548823) (lf 1597519) (lf 118208171548823) (lf 118208171548823)) (lf 855787295844155546) (lf 105785658228184424395685918) (lf 3227943)) (node (node (lf 12819095703) (lf 126458870415456) (lf 12819095703) (lf 12819095703)) (lf 35738356260897) (lf 136904835916005) (lf 3514795))) (node (node (node (lf 4630618117) (lf 13087473688) (lf 4630618117) (lf 4630618117)) (lf 102816082665643) (lf 14027432077) (lf 9445818463007429755056)) (node (node (lf 14026940557) (lf 136351522422836) (lf 14026940557) (lf 14026940557)) (lf 132504104607919) (lf 136903761928345) (lf 9482761497348356702400)) (node (node (lf 32437673631771) (lf 16913031292) (lf 32437673631771) (lf 32437673631771)) (lf 68723839311901) (lf 1585320401457348640) (lf 3359031)) (node (node (lf 123705863954589) (lf 139654083887216) (lf 123705863954589) (lf 123705863954589)) (lf 55530505183301) (lf 1630363545496281130) (lf 3457393))) (node (node (node (lf 581639) (lf 102265050841116) (lf 581639) (lf 581639)) (lf 90673421238057828838834188) (lf 1712209) (lf 1040487)) (node (node (lf 84672462880915) (lf 136351656640566) (lf 84672462880915) (lf 84672462880915)) (lf 1387141674136010772) (lf 68725987057749) (lf 3211529)) (node (node (lf 85837127663781805736280084) (lf 14362001487) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100905971869) (lf 59930162274341) (lf 3227973)) (node (lf 2885984291) (lf 1630279) (lf 68726792429613) (lf 3391869))) (node (node (node (lf 7379382255801213173892) (lf 98967589650476) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8707709974640019669132) (lf 8265082710607389065360) (lf 208915598770236)) (node (node (lf 86321931657349) (lf 138550948364346) (lf 86321931657349) (lf 86321931657349)) (lf 1482905) (lf 139103322218701) (lf 3227927)) (node (node (lf 2214846491) (lf 117661971955796) (lf 2214846491) (lf 2214846491)) (lf 140200686117047) (lf 127558852591782) (lf 3424597)) (node (lf 12148121765) (lf 114912455614661) (lf 9298226494919463764140) (lf 12214255623)))) (node (node (node (node (lf 1204359) (lf 16643981319) (lf 1204359) (lf 1204359)) (lf 15637815463) (lf 1794243) (lf 13577312605488510992432)) (node (node (lf 1433745) (lf 105565196386356) (lf 1433745) (lf 1433745)) (lf 62125695688749) (lf 123709622509781) (lf 141304359002305)) (node (node (lf 6715326495144419672198) (lf 14362001475) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35738222026797) (lf 140202833862871) (lf 3457325)) (node (node (lf 1318945) (lf 139653010145376) (lf 1318945) (lf 1318945)) (lf 1441187619047702576) (lf 132506789404873) (lf 3457381))) (node (node (node (lf 10000343173) (lf 116558433779736) (lf 10000343173) (lf 10000343173)) (lf 102816082649251) (lf 14832738445) (lf 2039989)) (node (node (lf 11879587985) (lf 105565330604086) (lf 11879587985) (lf 11879587985)) (lf 106114751766673) (lf 6241869851) (lf 3227907)) (node (node (lf 102815008792731) (lf 13893173320) (lf 102815008792731) (lf 102815008792731)) (lf 106115557187757) (lf 123710025212113) (lf 3326269)) (node (lf 106113677893785) (lf 55531042086981) (lf 130857723322538) (lf 3252619))) (node (node (node (lf 1630343) (lf 109961632350236) (lf 1630343) (lf 1630343)) (lf 130304007577771) (lf 62127843385361) (lf 843831)) (node (node (lf 29139004465171) (lf 12482797626) (lf 29139004465171) (lf 29139004465171)) (lf 1396149973036613654) (lf 68725718556749) (lf 3195149)) (node (node (lf 121506840682651) (lf 15301640271) (lf 121506840682651) (lf 121506840682651)) (lf 35738356244527) (lf 1603340847750348836) (lf 3408201)) (node (lf 93469629776035) (lf 7896134315035445444742) (lf 132507057873069) (lf 3506557))) (node (node (node (lf 95117487743109) (lf 11543273516) (lf 95117487743109) (lf 95117487743109)) (lf 4228259887) (lf 186923151433748) (lf 17249050861)) (node (node (lf 7822230218758660702340) (lf 12885549120) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16711688345) (lf 121510330736797) (lf 3424537)) (node (node (lf 4228112411) (lf 131955623329876) (lf 4228112411) (lf 4228112411)) (lf 105015911309471) (lf 62129454243941) (lf 3359063)) (node (lf 99517413499013) (lf 8560226109437932765320) (lf 110621361574202983892762670) (lf 12886007872)))) (node (node (node (node (lf 1597603) (lf 17046757502) (lf 1597603) (lf 1597603)) (lf 1908913) (lf 6241787981) (lf 13577312604388730732592)) (node (node (lf 1187857) (lf 12080242740) (lf 1187857) (lf 1187857)) (lf 62126769446929) (lf 123709622509769) (lf 141304358904033)) (node (node (lf 18143619751945) (lf 15301640259) (lf 18143619751945) (lf 18143619751945)) (lf 33539064504349) (lf 122610245099679) (lf 3309873)) (node (node (lf 53330676293663) (lf 138553766936676) (lf 53330676293663) (lf 53330676293663)) (lf 12953575601) (lf 16175145189) (lf 3457387))) (node (node (node (lf 11074183301) (lf 126454038577176) (lf 11074183301) (lf 11074183301)) (lf 1053944579064422562) (lf 663631) (lf 1876181)) (node (node (lf 1204243) (lf 12214460470) (lf 1204243) (lf 1204243)) (lf 16174817457) (lf 14832853147) (lf 3293443)) (node (node (lf 120409073885339) (lf 125357748158536) (lf 120409073885339) (lf 120409073885339)) (lf 103916399665309) (lf 9445746397716005191840) (lf 3350935)) (node (lf 123708011454621) (lf 117111747322053) (lf 68726792478821) (lf 3424633))) (node (node (node (lf 9739988966106397196292) (lf 117658213859356) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 130303739125901) (lf 114912724066449) (lf 25233924200)) (node (node (lf 29138736029701) (lf 13893058618) (lf 29138736029701) (lf 29138736029701)) (lf 12953510069) (lf 123709890978005) (lf 3244303)) (node (node (lf 121506840682637) (lf 16107044943) (lf 121506840682637) (lf 121506840682637)) (lf 35738356211743) (lf 1892455) (lf 3195211)) (node (lf 55528894275619) (lf 57729796874309) (lf 132507057823917) (lf 10200743943))) (node (node (node (lf 95118293049477) (lf 13892943916) (lf 95118293049477) (lf 95118293049477)) (lf 11879702695) (lf 990910679573102740) (lf 8523604031)) (node (node (lf 47830433718291) (lf 123158187999296) (lf 47830433718291) (lf 47830433718291)) (lf 1414164371881812010) (lf 9298167940976811344028) (lf 3326235)) (node (node (lf 6375858207) (lf 123159664394326) (lf 6375858207) (lf 6375858207)) (lf 140200551833775) (lf 62129454243913) (lf 3244383)) (node (lf 10846928735012479320070) (lf 647245) (lf 140203907735783) (lf 1105999)))) (node (node (node (node (lf 1409359877) (lf 100065759117336) (lf 1409359877) (lf 1409359877)) (lf 58827831877675) (lf 7315628109) (lf 9445818464107210014896)) (node (node (lf 5435957257) (lf 123157382692916) (lf 5435957257) (lf 5435957257)) (lf 106114751783085) (lf 119311441666201) (lf 141304224686305)) (node (node (lf 1261025489527685128) (lf 16107724912) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 35738221977629) (lf 9371954918371161129118) (lf 3424565)) (node (node (lf 53328528744465) (lf 138553901154406) (lf 53328528744465) (lf 53328528744465)) (lf 581699) (lf 16175145161) (lf 3309935))) (node (node (node (lf 1105927) (lf 139648178307096) (lf 1105927) (lf 1105927)) (lf 59926672416805) (lf 1712335) (lf 1040505)) (node (node (lf 1234000593027235859) (lf 123157516910646) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 33538661720085) (lf 53332555817045) (lf 3449251)) (node (node (lf 981871590655615122) (lf 138551887888456) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100906021021) (lf 1876069) (lf 3473729)) (node (lf 7084274890716363292816) (lf 8412670172896167502018) (lf 62129722662957) (lf 3539321))) (node (node (node (lf 13490004101) (lf 131951865233436) (lf 13490004101) (lf 13490004101)) (lf 6936768500368374268044) (lf 132506252353737) (lf 17249018089)) (node (node (lf 46732801122309) (lf 125356808634426) (lf 46732801122309) (lf 46732801122309)) (lf 1499289) (lf 121510733455517) (lf 3358995)) (node (node (lf 8117414157133615939732) (lf 16912449615) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 96114251522628260181950494) (lf 131407143297191) (lf 3342667)) (node (lf 10773348923200854310916) (lf 12101532530700077023300) (lf 130307497500845) (lf 11543085063))) (node (node (node (lf 253969) (lf 125355869110316) (lf 253969) (lf 253969)) (lf 12819226795) (lf 122610110881991) (lf 140754603065566)) (node (node (lf 84023517438318590189256710) (lf 136352327729216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 105015911211163) (lf 53332690034775) (lf 3424547)) (node (node (lf 14966595743) (lf 136353804124246) (lf 14966595743) (lf 14966595743)) (lf 9371810785588483047582) (lf 66527500738633) (lf 3375457)) (node (lf 12282355879) (lf 876623) (lf 140203773452463) (lf 14362001415))))))
set_option maxRecDepth 524288 in
private def p2364902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c2458e882316470b7c590c645115d2c761758b1c963f111421f8624963b0b7458dc645103d2c0619481d916051ede58087b696331f1c3e487b50cad2c5e2e385c313252c56202840f09e92c4e3e587b90ece11b2588c6411185080610085ff0ac52c0e58182c089f7191445f44f789f6101c27b4b0f84061622586c04b009e1232585c5f70cfd2c2619480db160f0b0c25e80db15d92c161618b038e3e2c06542866895ff16b411a4afd83c208ac12f4afb83c207f411581ce95f308042fc856295ef17dc2c785628d531f0435480048e8f1ebc3a347a58f6e1ee43d246c98f5e1b22253c4a70b4201941fa4af58bee1582579c9830ca2232a578c499090d2bbe1618aed940a11ba575c62b13312ba6266866895cf0c84481475f8ebe1002572c6391331282e1618a0b02312b8e06d8ae08f171f243c54ae18242282c1614adf861a0b0a56ec21105a92b6e27284a108ed07c62bd85bb03e2195a53cca790cd12b6618c866895af0c4c3334ad586960b52569c633135928fe2258657147e1eda073c0db0241038607380e100312b4603283f08bd717ac4e74acf898e11ba566c3cd0ac103e607c80f50d612a6e1898a9a95970c641614ac987521522563c44b07c92b163338ac3943a185a3c7c78f0a912936332878f949a1e3a379c5bb0ccd1bbe3dc86ee8d871b0c3794ac1852a276236ac6d50115099e03d8266957f178455149d993b2195a55ec44b0a592aee1888ab69573191446547598eb2100255bc199072128265048764956b0ea42be85509567068408d4ab182c605060628140955f0ea42384aad89922aae1d48474955306841c84aa78c822682552c07b02c92a7606d8470949329245444775953a195a3adc7750d6b100435a875a954701ec1344aa184fa073411b41418302050254fc65702361ef4378c7870de11afe38f86bf0f9619aa0dcc33d045a099a0d4c1a9037116261e685890acd2a764e182c295370d3433389e1071d1e2e3c5854a944f068451386668edf1f543b74a9986520b0254bc42d0b56104a54ac08b06be1b643ce873283e3271c333417f82fe02bc04a41e583e2079400c4a938bee158433f850f079d213e2af82188a17142c2414579831e0e42152c2a5012915d62ba857910bd15d632b856d0aea160442e884f0c86191442b8845079a284a2bcc6570af2213c2b6863f0c82190c322886510ba215c42285f7079a080c2b445798cae15b42bc885d0c7e191443288450bee2a461018562951f0e942384a8d8b3e189a545c2bb054e02523aac463012909ee057827b01291aae355875508012a2618682c0950f0a5c2288616950b1ee43e54a83830a12e428f4a8187c2027c1ef40a381b60b0a016c21905be00b4051806694ff195c2bf863f133129f60388a7493af15344eb82c094f717ec152862494f31f2c53bc7b90ecd1446288809494eb1be404a8a73825e0dbc18246f9844e1be2530c22714c129c609980c694df08ac18047578eae1002536c33506091be61b683028d831b0437c4a6b915a0c544344a6986e60dd404a4a678d1a2996287868294c707840e74a61825e02521bfc37f06090d8e1b0836294a30c14184817d14a1297e14e809494bb18d44d4486b863a0c344354a5b86d20dac04a4a59898e14b252bca0508e12956190883c94a70c74190888694a309fc04a471d8bee1a0235ec6bd0e39287e1e6848893b327641ca46bd8d7a287a527c5c70ccd29363d487cc94970e841d183f09493275c2a6436386c60252523c27902fa025237dc6c30df51c3e3d4870e938b27143c542a385460252522c7a314871f243c54a4187e60fc421083c4947f14b435f8782947b27641c94a3b83d6086251cc3cd0acd1bd637287c30de928865108764946f28dc15482ad11f928de43682b7110528d64e0873a9467132423a4a3193a61ed2486c90d003128be17882eb11fd28b63fe894501291e363dc878c91a323443f680188dc71f043714a2b830a04fa514c08b08021b543e18756944f27841ca47418e821e163c38784944b149c511c7c714431f243c04a1f8e760e5250ec9df0f45286e09282f88fa71f543e94a198f721eda50bc58b0ac528560c080c5021d284e1018566942313a426d8412941f1b0c3924a0d823a282e38e8a098f921bb2503c5b10ccd151633487cb0d7e1c7c3b382c10a8a11b2502c9eb0e45280e2688668837306e404a4a0180a2047a4ffc08b00b21b4c3e086c493fb04bc18249fb80e209a236ec74d0d77022c35d86dc93f30ca44fbc1d9058127d60e68206837b06ac0de809493e7193449949f193961f2a4f7c66b13db1f3c23789eb8d821daa4f4c59d0c4d072e1348265039608da4f3c1a113c527964f0839093c70e4433489e18e76277e3e487c693bb119429c47918faa1e42393c7d50e4d276e1c889d98f6e1ee439e46b1800a022c35687c30da91abe00286b10d5d275e39089d58f521e3a3a1c6c30e85274e3e4876493a30234047837a939f001420086af0f5e1d624e6c41109f1272e35f871e9393119415c86248d73001435d86b8938f1f1c4e2c7c90f69270e3da89c18f921c724dfc2ad0c3d26f6045829b0da61f0438949bb86760bfc13241a7836a069c04a49b9868206dc1cd49b78bf61a024dac3a908d926ce4d989910aea264a4d9c57b0ae2266a4d8c8c10af623124d7c295071d) (q (ReplayFast.packedGroup 6 0x23ac21781d114c2271c12f822b060a04dc099814d08260064215803d015229d20c6cb2310460dbc424803716421fbc478818d119a056447b863f036a2cbc481418d831a2c8201bcb231046036c3f788f111d602ac23482bd06de21241318037119a0c6456587750e3e1c8c2b687b90f0e1f2c3b58667153a16c45a54037867606c43e3803700f6094c209813706011f1e53089c70f8d0dbe06d836d86561344582426386962c8c41180db16421fbc47880ab08d20af41b688cd06322b2c3ba871b0e3e1c8c31f87d50f721e1c481872b0f961dac59782f70cce2a74038821b0b62150413181eb11f10db61b6836f06760254070c07101c200de0b28161006e04cc07745458c7e190c599890282b32c84263854502b223f2549c849150b13445b349c78676271a3e3c33b0f8e05940b0825f026e04cc2d580ef082600bc21280b494c30cec1308269045601dc00c8a3782660c12126c33b049a0c0a150c2b305420252508c22b0605271e12b83028f8f0cec0b08a6104bd1d9e15580948ecb16244764725850e0252070c33b02c20bfc12f40ab9612038405582dd10d902ae07082dd01551afe025804d05a912164f68668815702ac42480dd06562c1c41182df01c106361b88b408157038416e80aa820b042424240ab815623c44758a110d7e06c446681051612063451b452f855614ba35fc10505561fbc47880e10a5f2cbc5a04105815623c44758a110d7e041447e818d119a06c619d8b6a831b038425e815995b21f1c3e487b5063207c432b86410c8623e42c088fb11ea2c3c47641058d7e02ac47888eb1422038425e85cf020a0c2c19d8159119a2b643e887450e4a0b040e882630b5a18fc48181558d2e1a02082c8f111d628442e784bd16ea04144668a850e3d041647888eb1422173c3f78b75119a0c6456582c101b60744411826904c206c40388155045216b404a8105031a14c429786228d7f02ac47888eb1422038425e834b0ece23f435f830b067605644668ad90f8a1f443ea87450e561c9417b82c10436074413185d103e223e235fc34b11e223ac3f784db097a1d942d88a970c7e240c1b88b2f119a01c418c825f03a21afa4e2c9c70cc91d9e1a588f111d6284425e85cf0eca0c2c19d81590cd223343e287d10faa1d14395872505ee0b0410d81d104c51d9647888eb097a2dd4466831915b21f143e887d50e8a1cac39282f70582086c0e882608157038416e80aa885f036c198caed058902ae21780ab119a12f456c87c70f921ed418c84690cc62c1432b86430c82036c2b6858111ea23ec4118b4311d9054e19d8a748157198c23480e10fde2d0419d8b35162a0dc4181830514ea2d141158a97029e054c0aa813309ea006421484230662092c055803c86630cc4134442f968223f43f7866308d2038425e842f119a151656c87cb0f721d9c3e387c90f6a0c64581865703a215b42a2846d11f20e942ebc5d70aa910be59a8b1506760dc453a8303060a2d14159807104562a5c0a7813309ea09a400c8423066300c421740e1961203845ae429f86622dcc5ac41bb80e2072a070c765163a12f423482bd01c22c8432288b50fd222e440f80db160a0c2c1958319108a22b45b6829e81c31d9458e84bd1642191445a80e1115a2b643e387c90f6a06ea197c69b16c106ee45a88b90fd222cc31f86570c82232c2b6858111861a6c54988c481c3198c23481bb097a03845b3884481c30cbc45c87e911660a7c19780e0853f22e44598a11045a2d3c5ba825f0b62173c2e881d1118a26c44608657138a2ad2070c29f055e0d8c0704b75942208b41328b4f86762d3a5b9c365066227f64fe8a8a8ecb191432088c3117e2c7445a8b6116422c2425e8765159e036c5b8c2eb103d1d963b2876b0f921e1c3da87cf0cae19942b685810b62231451b8b6f8d3217dc30f4b298bd2183258ecb21165212f43228b1d16ce06dc4224b6d855e0a7c1a081b7012a0d8c0978307045a0934508815b002a00340774381811e02341c04b6b845a0c0a58ec645165a2d843f488b916392d9e19580dd16091c0e3e1870289170f342454b2996122c845b38b2916ba198c23484f7097a0d043228b61103e036c582846f06321d943b588ad0f921e1c1b287b50f9e1c8c32b8665058a15b44d885b103a215542148b4509e9038604a812f060e08ac12680e102b51b663ce86d896d316c41344b678b3e18fc3228641165a232c4618b65879a2bd25b1c2690b6219925b0c63f15712d7e21684f4950b2a1456c4b45896e0c1259ac403081613d227ccb35168910be05a842f00e213e21e2c3a107892d76322886896b70cbc5acc36507352d5e2c78b558bee189258ec49716392d4e52d8095053e0e6a5a8c3cd09052d3e0aa8308969b040c2434b4b874a150447c8b4983d615525a3c445088215a25a2c6250c4e10b42d48412837706bc0dd84f69687127c1e68b3f09ea12d42414aa78c7e2a9a5a0c63f12052cfe214842307d92cf631f88ca963b1a6c287853b08c22c7235fc6bf05812cee2fb869b0b0a158c57a804d074611045494b398a1e120a59bc64511852cd61d083a307d90ad616e882285470ad41514b3391ea126c598c50f0212121a597c37706f20252596c6430c8a22f2595c0c905852ca61758b20964f19143f44b258c8a22e258eca5b0d05273620489cc9613) (ReplayFast.packedGroup 6 0x67455a4b67892e14da587c19d0d6d16f628785388aa32c3c2a885bd0e892d6e4b08017001a00543d64b5988b214e25a7c5db0bc22d2e4ac8017001a005400c4b49834227625a2c651113906560ca8173153d2d0e0218041023d1d1e3a383b4968314242954b35886e10ec295441b88de106c2384b33873a11c2594c19306a20e42591c19302ea046a256c4ad08dd2c8606d8ade8aa32c3c2a883af0e892a4e06d830d15252c762d88b28962b030c0774b0f8b66152a584c0f102352c1e25f846e960716cc3074aff946a0b0255dc35315752be62f4868095db03c416a491b91e2246a549cadf06a62a4a475c00d11d52b46021804102392ad656f830d0d792a5e1a98adf061a0684549ca3507212a0e1ad835d0d6d29f6521874e94eb27542a5491f9132247a530c1a10332216252fc8b9002e003400a879c94970354264846e948f1ae4520c4bf098a1d7a51fc4470a7124ae07882ce920f003448343438686249e2ed867290e3003443840bf81ea02fa491c87711061764484c00d1211247e00b8015001a1e5248dc017002a00343cb491581d6038c3d3425d80e201ec233862504ba1872488c0eb02c924362248a289213005400b8752920f005c00a88d091d7005c00a875c916713f43414893897e1422438c017002a1e9a426c6290c5e22a236ec4390dba0e7a413c5fd0ac1203619d807104bd202e14885b514511ff623286970c4d048e10881228fe70cec4fd47ef8bfa16ba3f0cb6b00291f7612b825500791f263e483048fb30dc418147d580b602d225bc4b706111f2609e840e8f872514115822d001a00543c347c1844e08ac1e580948f731aa435787010eb217140ef47b191e208b400688f1045608b400a8796853f1a6414f4019901a00623d7c8050f611eb640987ae8f531f643d647a790221ea23cec7e90f4d1e5e3f7879c8f2b1f943cb47878ffa24323bdc8010f291dc640587868ebb1f743bd4757902e1dc23a9c7e10eb91cde3fb87528e5700fc39b43a3809e0e8a209c04d0e550f4e22083d2879f11041e743d188820f421e5c7f90ead0e7e21c839e879310e41e4439f873e0f2a1e4c39f0791005e00b8412801b00342094015802a104a00cc91f00311ec648a80188f5f249c00c47ad904e00623d4c92300311e9e45980188f3b23ac00c4797912600623cac91100311e1e48d80188ef7213400c4771925600623aec87100311d5e48480188ea7241c00c47378fe60062207c40f00310e8e1d18018880b101400c43a18742006239ac7370e691cbe39b872e8e331cdc38c470d8e6e1c32385c7370e151bde39b86f68da31cdc36846cb8e6e1b2a200c77b0801022e3bd808a800b1dec00246b38f3a1aca329c7af0ca51c1e3d787068dcf1ebc373474b8f5e1d2a3a2c7c30ead0cbe3e1832e8d9f1f0c36746d38f821b4a388c7450e211b6e3dc86da8ea31ee43a846d78f921b5a259c78709651bfe3c387528dbf1ea436f46fd8f521e9a2d3c7d50b4d07263ea81c8817f1f5405f46538f5a194a370c7b10ca5169e3ca85a68dbf1e5c2d344b38ee212ca200c75d0801072637e81c88db71bfc0e440bf8dbe02fa36bc6e1017d022e36d808a8da71b4c04546b78dae022a002c6b700091ace359800489f32c7c27c40f9808603e250ac581147d27fe19d8a7c93eb292c52049c7808227fa2f6c58b169106e62e981b88ae315c42a541f7887a17b2022c04503ed07e602281f883f701140fd4453886e114a1dac39d076917be21e85ee8a1310ec28445058876141202cc04100b1015e02080568797011c1e543c9808e0f2222ac43708a9141e21d85068203010c08040ff808603fa3e3c59115f11dae1b8868684f7111413d417f888605fa033c04900cd119e21f84668223012c088410f8096043a089c04b02251cae13e89f48c0311143004207809a081a28fc4430a3d0efe1d083be87830e841e043c387420f0a28ec4430a390f4e1d183d2879f0e8c1e74603888a180a1e8c3a307a11c7e1408afe8db3110c54146ad809628522a2c69b16b50cc634d80e18a1e14da01bc03705ba0384198452f879a2b421b7c6d901150cc63228a851089096e1b3868681c3038416e803681c32c9407042598b161582070c259006e0d04055825b01c2191440f88ad01b60c6431f8acb11961c6c34d87d507361cac1a58a5b05f201c40928160865f1ab400240e184b6096401b8341015611a415e80e1065e0e6a12dc259006e02ac12d8645103e22fc45680db098e0c64577425b88d20af4070864508d20af4459881f117e1f1c06d825a81c30d040708362860316c4130426389fa1a1a12dc1d102b109661758036849b0be438d818d8faa1caa0acc4c7066100de549818d006e2c843f788f1049a23340ac88f7053a069a126c0af02a507960578a46831b2a4c0c688cd063200dc59087ef11d602ac0ac88f70a8a208c06d8775058615b438f87230f721e1c3e5876b0cce11c42d883a50a8223e42aa825b04b207940b080c302c906360c688f101560cec3f78037049a058409782ab14bd063601b8b210fde23c42974037806e2c8c41187ef11e20dbc424818d04c623340ac88f70c7e190c32081a7120623d447d850f0bfe1a1a131cb2310460dbc424803716421fbc478833b04c6131c47b81b514e9098e5908b2310460dbc424818d03620cec01b87ef11e2))) (q (ReplayFast.packedGroup 6 0x183a628c07b0395313e2c58566879f013c1e74c4d868a13cc33949ed81b6131c2dd89ed0cc9312e31588a0989316ec31588c097ff0c9c5ff4c4782161232226c44d034614b2622c44d0a55310e19d813302c52f5e2db8bd6874f0e9c1d689ce98830dc43404c3f86961a0a61ec3a90afa152261dc76913aa2b2261cc845068221a261bcaf50bee0f3c23f867e986b193c41b4c338afa16ec5bd4c3189b612ea617c9df0cd130b615587f2985719444454c298c522322613c5c30ccd04460628110984b2604326899e943b16ec263860f143a1992609cc13107d308e328883093df035426889ee98430c945274c1f88560f1260ec8f9052a21fa608c5bb149a304260dc7cb149d306632688fa982f19344514c1592ce19344b649b786d226da5c6c5bb171a30462dd8c109827192c40f4c118ade152a607c5b10c4d3036317881c981718b44174c09888a110c33f4c078c5a18bc44d490d921a181c2d34c0583460e2417b81c704da1ac2088c18102210fae2b183eb0ad5014e06b8053024108863ac82210d6d300e286868298030374069882e97ff13345124bfd86560c7c4804bb183da078c1d1856691d72704160485390a623aa54ccbb10a4509361268a988ad325742ec85cd10e10a0e2ca83cd0ad1073e13f8283039d103e207877b0746012c2464bfb802a005c1d1877b0a1e1234241849b021d16de2db86669387076432b89c315312c16266832b01a62c1238ec09f0e3a2a2c1b48a0a97f317fc1b4868097ef17dc3434bf58bee158a5f9c26f0a5a149c05081770d6d2fc632288ac95ab0e440788ad497df03f4472864505be22b25f6c68b0e392f9e0eb86ae97bb076414d4bb983662ee25edc5f10ac52e1e07e88e50c82190c322863f11c2236c45688e9170e238c2fb856d15212e1e1018b8697a30ab45514b8781fa23942c0857b170d2ee60d2809496af12442414a0d88be1892505cb57013e1d524e8c58515e91c9607e865711c91c4e28786970cfd027e2fb867f03161a0204dc09f013614aa174c131097503f617088ad0c9618a44738a0d11d20ba44e888d5119e1fac31488e705c222b439280fd013a1c4c5058beb0fa2283c1618bd0941718a44738bdd03420e4439d8a0b17711c4e07e801f17ba0684392809d05c222b43f588cf11aa2f9c3e887cf0e86283c3c28ba707220d5436989c70e262f6c296844b053618bc44682c103a62f3a5f3cbe717712fae1aa83570d761b4c38986690982132c5e2875f05362fa62dc866697cf18a45c888e68e4b18a44738be70e76277c39288dd0c5a2e4446c4be797ba1fb44e8c72511b91fb60d083948e4b0e0c34982e1115a235c3f6865111b6126428786830cfe121c4e881870e492efe0d083950e762ef64ef8b91898e19a207ec62911ce03f4506cbbd05d30bb446640fd977e03f446d8a0d11ba12645dc8bdd0c5e223417088ad0146272c3e5862911ce2f9c5c8848701e20ba40c78537097a19a25f3c62911ce1a8c37988e2941b2ee45ee862f111a18a45d188e69417274c56740fd97722f7417088ad17a203f406d8a0d0145202e14b85c110150ba65ee862911ce0bb417488cd111a2e9450580db17712f960d08be3898e149a5f0ca430a912f7e06680d9065d2f6e3148bdb11cd2f76178882094fb152453e83de97b7131c5dc4bd98b8219b25ebc6690cce107c260875897ab274c2364bd3871e0e545d38355034628a227fc50309fe28a25e8c62f11192f3e36a832f01960b0a561cac30cd92f3606d8b0497970ea45d0cba108e12dee5bd87cb0ccd2dee1d48b7a979316ec3338bc78fa2283c05145b58b6a199a5e2c80b0ccd289651286689447288c334423783d201dc134825f0b5608da5e1c5930ad12b162dd857d15892f063328a230a452efe31588de977b18bc5d24bbb864a0e3a5dcc62d11b12ede1d488de946b28d455447418e8214aa510c4c91496288429343d387a612741e84bb58da61b340344bb3889614aa5d8ca2108d929165228548975f01441f1490d88a224325d6c3a915392eae0cd80dd072a28d651a82c29753274c2374a09833211bc504811a974f0d5c0cb8390974b0c84189888c9747036c5678ba1940a0b0a571c1a115c52e7e51a80a2973b124c241428585060a14340427d84fa2e72015c0d71732048437689c113a60b140158a9c973300840118b988f5b28dc50887ac973b073411a42a585720a925cdc49916712e6652b82c4972f0d5c36a4b95828e052c0b7806b0d9e1b525c9c45f07e903ee26b850d0a6d03de07d80f70d612e4632888db0a1e192c47446178dfa185a5c7c2b106820e6a5c6c9d50f9a199a5c5c667143a18324f8c9f1058106ee2f981ba8def0bdc17c85a502561bdc3af4b1389862c4c33440e18d2612640704b89908a03ac3ce4a598216287a0cfc451033e29620c8c1270322051a2dec69b0b792dee3c6854893cf131c4f349fb92962dea157c2af13f52e1e46f858911a505a60b481750a4d059e1a8839102ce0be25c2c5f30cfd2e0e07180eb0e6d2d9e2878b66970308142b14b7f8202047a5bec3130632223a5bdc803122628a25bcc19d07291d6e27e85ad0d0d134e3ad84d296ef133c2e0866496eb10dc21d852295a30e74236428982e605b417e4225844a0a2243acad1166628a2437c8750fbe21bc5144b73929e245c4038a2896db) (q (ReplayFast.packedGroup 6 0x272c0c689d50f960be4092816100e6029c09888c103b2004a098c13114be199c2d886230cfa12ea098c5cb0be6188a03ec58516a9004e46488690a7e171c03e85e70b52004c312407d8c4e004e2b6854a8017032443480ab0fd222e435086730b6217544608635111618a431981d9118e22ec00588cb053e29ac16387230e4227ac4ea857111861c7455788b4801702ac35082a70ce6176452f86330c6a00d415d839b0cea0e04005801305d603ba01ac869015604c4064814f115a055c171834b06c2232433985d50bb2230431a888b14d60764162871b031a0be40928161006a01f21b0c235029e22b4434831b11721fa41718a5b072e0d2c0988157019202ac565871b031a0be40928161006a01f42048431084e188c31383610c0616345e5414f8fd222e414f836306d2053c1cd436986c627f2098c0ab02ca04c4213843102be0da40c182e382ae0b8a1b4c7e911722a2c04a836102ae0e6a1b0c399050e188a098c7e9117204c454581af82ae0e6c52d8230826302ac0af81850262060c52f81af029e0b8e15b839a854f173433941af8d3217cc34240ab815608d20d2c07704d102ae0558157035e0694153839b06d208c61768bca835f1d541c18aad1175069652b87550156055c5a681a5097a1fa445c8231012a06bc2d885cf0b9619b443488c10fa2283c4fc4231856e055c055839b06d62cf20d7c0ab02ae1d545a684bd0fd222e415d8b3d053e17cc456861f15b215b458c41a58fd222e418c8329115a21a41588b8f0b9e08b41718362815702ac0abc699029f1a945e540ab8eaa1fa445c8bb9034a2a2c0db814f02ae06cc33184bd0156102420884f5035e22b456c83190fa2283c11843078c7e231a118c5f508120b0411885ab17d508c60e8825f10d207645b841af86c608c418340ab8eaa1fa445c8bb9034a2a2c0db88bf035e207c0a7818f097a0e0c5a688bb0156231c21185b111d61e0429684470b3a18941438281060e0d8445648eb93be1992211c75507062d3445d80ab118e06bc40f81b70fd222e45dc81a51516053c0ab81b3097a108c47586230c3e166c23348eb850e0a04132830714d62f32211c7e911720694545875507062d3445d80ab118e108c4f4475591921a8427584f30eaa138452f8635111618c446088eb03a2076443482b704c20abc2d68beb8c46187c2cf846691d712f446484f1117618d4475888a846728dc18182330f392f462b6861e97972d844634b718c6e23025a6c4ef09be297a3aac42d0ea92ab60558a5785da231a356c137060908d6172888a80171a8400586ad0c6a08d433986330c6212f444588691182076445d88eb885e2dc211ac5d90b9a297c09b823506091d5627086d98b9a297a356c6a10bb60ac41a18077189a1384132822d14bd17e62878b4c8be30dbc37481008b5f16dc33386690b8a147e2608a288a2f0c8447542e380e2099212ec6cb0e99095e287849b0a6d05fe2ce82e105da09743168973109a05fc48088c901e21954409896105e220f4356851706162ff4186831d10c603f4443830506120ab40c3827f0c4e1894171810f012a095412b85f70182056c20980a90431145e06d82c30e461bc43258ab3135a263438985f70c9e267a12ec62d12e621340bf80f11026258412e888705e20bb4170883d1202232406d831d05861c8c378864b156626b44c6850f0a2e2e6a12ec2ad02fe204c4b0825d09060b8c28bc6830cfe061c2fb85fb0eaa0f4212ec2e30a2a145c12e845d0c3e17cc5ad45179026258428d8515012a09742fd861e82ff05fc50f837f933e0b84177c64f119105fe24483d1090e05fc28782e3935a0b8432588c882ff18b44b9884d0c56265c0bf893f1796036c13bc2f1107909762ee85cf16b505fe49f862b132e1634426862d12e6263455688630caa204c4b0830b0b5e032406d883d05de0b8c480830d063a03f4443851704ee09740bf85dd16b612d409b816284ef17dc2fc86d906fe0c140c5851e82ff16342b1861f04ba09dc0bf82a1030a056a2d7c30b109a18b44b98aad10c6195417682e10f8e2404186831d01fa221c52b82c503a226dc1bf8b5b0a2f08b42e785f10b5d0dfe09b85150a2e0dfa52bc3a914ad2ab606e8aad0eda283c16182ed17f92f1609b84ba84a3023c128424b8d2e092a504c0d5141102fe06680be809b0134027856497630a5c5e247c9886e1f225d5c38517d5094602782508497013c1254b99966a2fca1d3c31f17550e761ce83a689ff10ec27f40f7808603da5a7c0df173108de00582368e3b1a2c38e47ad86761eb2564c58b176126de2ee8bd08027003c00945738ae62b2236ec699136d0abe1a082ae808f011c36e4923924624262e98b4e86871a841a1490790ee2422472c8d7120d21c64ae887087a7013c1e943d1809e0f4207ec0fd11c924364b2800d121928262688a0887570eac35c4c5d845a0c224e6c4d709c6005a1d6c3ad03b61532486c965002e00543ab47c98c1224321b0c31917990cce26383211799094630083d108c214ec29981b51399092e2fb846507a214ec29980af09f104fe1a485d30ce500c60378009007600c4128824b04aa0c1405a8433029e04fa009c13d0026002420883330f9208d618483610469316e31889a898b3080c6274a7594ea1c8262bc633135131561018c538b2a28e2147c5bf051e) (ReplayFast.packedGroup 6 0xc8451286690cee279220bcaff0729102e318896a8813149c20b852a88071b9c08043cb92e6218c27784df16b50e6627884dd09da214a024c0910406283c3a1839307220a2c185831f063a21844428afb0bb60e6410c87f30092054a1ccc1d103d20b143d380c90cb10e06048804b0216054c3d381e90fe50d0e1a98398860f18c431b89a9066625c205dc32118ad0246048895d060e191c3258955080622e2048c09112c210242ea863f0b1a0d0c46b89650ada20b434783810d1a23c41a5894d0342195c3df80bb0e8622641ccc30d07210c1e048830712c10da60d08ac086c7075c5e7425b863a26ba12cc1a3052e0e5205dc6dd012309644b280bb12ba02444788443088a191412d88b88687190c32289490ae222e212cc6030177110422282590176255212cc09111e2191c4b2844508861a5433f40bb8b261582048c343012202ec12c41dd800a1c140ee40bb868602ec592434386260d0c46b840912b90d0e19083688603083412f40bb8602257405d8426860318bc04842598c5e257205dc441088a080c2b5409186020d0c4aa825912a2024445c840303e22572048c8990602024446b825912a216ec33387d1141e1d0c3e2818d120a1fd421a834d15360b0c160816705f20a5c148802903ae02ec358425986862554220844504b10d0e1a1839912a10d0e1a18899060216ec33387d10e860d8c2218445081625343498685079610361a5857888172264180809111ae16ec33387c5031a1f443a181670f9a1bf45078b8d03ae076c2b789050fea10d4543840b105a1fb41488bce88170c042b785bb0cce1f2c3c68549074a110421f8443094e24bc2b98945173a19344a443598982202a048c09106b1100e1018593168d0d661ac88b912ca1104222864712aa080c5e18602879710fc221853b0a72129425184bd105a2f344a243598c962592048c441088611143b588b908de024421883910c8a1944604895d12921a4c4a6848d0342040c416409186021114221876b08de161414a88770cc61114221876b11720c04302840b081a100c322864f086230244ae895507221a4c1ac8afb129a178c1e5819b03d2214c19d809088df22e4180873b13be1914327866712ba25542dd846e8b0b10c41c7422384460bea204c443088a18fc322840912c915c622084430ae111be1ac895086c312f431143598b0e11ba180c75506c2256421f84450b0a197c310828b0d22259434e89610ece23c4396895105c20ab445c887706b20c023aac58506c2256421f84450ea91d9e17685848eab167430e472d8c5616162c2872c8863110c22284308e5b16344ae471d897a057a2c6c6410b1a2d1c4aa421389d60cfc339409384260b52048c7f90816024c048840d08060e3c1c8828b03360984134885300ee1f0236ec63512c11a9624784828d430a2c1c94659826628dc16880c68c47063c29c46038c7e25722c2c95d0b0a25622fac1e90349175631f85d48bcf0dec3434573898e29342b944118642199a1b0c95908220ab41b0895d0b3a2c7c34889650882110c32489490cb2120a1b0c9590b1a0d822eacc0912c9163632086450b19172e1498a288b1b255410188b88b0b1644213457182121232208c9590ae225742088951088218fc4b289d1084d104620684030a7e179c31f841112c915c62b8862912c115c620684030cc618ac2f3446f888211142b0443186961a1a1b0c361084f19044aa44238e8a0a3414986d488231a2c60444098ed622e21ccc62b06850e5e4ef86668703110c222868686d318bc44c43638c8e25921b0c591168d0d0e320895c8637183c3e4860c860f111422189650d1219fa180c3251776278452742e382e6046a163c96b01b620d215dc96f114a20e419989888563130c5b9429f95a20344197427f864222ba0e7c33b039e284213cc26504be16c40e8854a849b26544d185bb135108ae2728534839f00440e782790456060c3b34235846a0e4a115c22b06760c2211ac1a1071e295440e41cf8456004419d81e1101a0c240e78183012908ce40a8693100508c64d5898b0d2e268a0d7c34102c201c45a9415781b611ba0a8c0cd08dd053e4e28656826318bc46340e5884211da055c88b0c6a232201ac625084a187a005c2ed00161fa445c8bb90dba2f2a005c0ab0706002c1588343119200d40988b8f0d4a08d446387e9006e22ec0ab807b00ee03940a7815e81cb01dc072815114de1e720abc16501da039457e879c826300d400582b101561fa445c836300e205844dd81370bba173c52f4035815600d40af800b02ca01c4456834311920b9444582b10fd222e40988157171d04c609283190696060c17c80950e5a063413f89cb0f8a0b0433381d1060100d645680ab00160d0c46482e511160c6415887e911720324565803500e206ba01ac9cb0f961c6c0c682b102c2049417d821b140e0992005c2ed118e04c44658699006a02ac0058165014e057c45c87e9053e22b4039823111920aec1cd834b024a08d4434831b0d3209340ec88c100fa2c42118c8cb0d3221a40558673054e18c42d88a5f0c6a230425c888b0c520764535867f118e0b042fb8721118627542b8414f826e08cc52f400b85ca222c005823082630bb418340139396306a005c00b119221a419480c9006a0aec05587e911721a6414f839b115a0d2c565871b0e42)))) (q (q (ReplayFast.packedGroup 6 0xb140e886c30e861954480830d01fa294c0ae8bfd06160d4c4c6837d0092068455182cd0d4108461e68a1f0ace120c0c4810f042200244fa43538cba164c1a1862d0c5618a401689ad133225d448181410666028c4c78723139627ac3e58bad0de625044d383cd08be159c10883f28687164c32d862d0c5618a401682e105da0d4c1a1858715e6080437180a30e46272c4f587cb175a1634379853d0bee2bdc026820d09451b8e4b3865111751b7648086b5974623ca095c969025625a45d689848d6325a427588548d47263c27588648d3b24c44968623127511ee16187230de21e1408d847b17651a565e78177176519e622581a10e46272c3c2873d0f9614b45d987ed04b216d4265829109fd19de15581528cbf0d2c1314659930e193c45f4649852a1fb2177c2ef133d191e45d864f12d9188e05189cb0e7a1c8c37880db03422b8c559802b072209641ca860382e609bc4e345719322193c46044f189e215c22eacc1911e901ae03581010dc61b322d7c9f31271163645a86511265161e460865112f116164bc864d132115ce0d08741072113c632784f08ae3230c328897a8a7b2314288c65112f91416462864f133513c632688bc89db22cc5d944dd852e0a443e88bcf0e862e9a269c73d0f961fb433386690b76170426088c1129e201c48b8ba717610a8e0d0872313961bc439e87cb0fda0e441668bab00aa047a048c091054506be04881ae894f02444e641cf8122073a252c09117f5128e0488a0a892702445dc42a581220a92006c091001900560488014891702443f040178122005a0f2c09103c911be0488b2e888b024453444438122296a150c0910541109e04889fe835302440d441bd812206f2208c09114a1054e0488152812b024404a41a78122069a180c0910b260bb417084270012001c03b83010822246a213c091039e1e5c315800f146e04cc1848a69045a1ec415587f30a2a2c2c2f144118a2a1a0c33f837514d2043c155805b109e12321e0c99f064223ea1bec091102624044c6837d0bfa08b42b1820d041220341808a6900ee1eb21becb5b0a2a121c5e280f1097a0f2c02486ed06bb274c0ab43018bfa08b4180856284ff09fc464435386860c841a9435b915e193c47d4353915e194447a4343919219444c0423d94a62404194886c842f01741dc845707e905765fe8863064221220a0cae71359030e23780a280cf16dc0eb87b88093036c559402d888618fc323899d0c9225fc32588c7040624844ad82bd05ba23fc0248521018626a4190802d08d22f34051863d099e130c38d87231396162c3e989eb0e7a1f2c2b18a9d082217a41d285b10aaa17b4564888502162fa416a86b506961de41c8867903261412016c0910c7e110c32588c705ba23fc06189a906420124323899d0c9225fc62a893d040619d408a8971091e18dc4ca821701fa08f41618a8913f2032406981d1110a21842728477074a122c4d185910f8e0ab450980330432013c1e08067005a069c203808d02ba0df40a082d4847b18fc221864b118e0b7447f8971042e03f41a98637132a030c4d4832100921484490895b0e36272c0c6873d0f960be455d84110cd216dc25785c509a5085e048863f088618dc4ca864912fe0124247864b118e0b7447f80c313520c84323899d042e0b0c4fc80c901a622144308afb09ca0cec32c86f90f4e001c03b81a702c9085e31f8637132a26a4190864b118e191c4ce82030c9225fc38d89cb0fa61f2c2088669149e093425e88850b220ab457d85630bd200cc3d3810b068500ce0f48219006603be017847681870244024863f0886192c46382dd11fe191c4ce864912fe315449e8115057a18cc3188971132a036c5d683a90eda1da450789d501460b1456f830b063a0c7c0e880fd110a218457d84eb018615b410b85490b621fcc134815300ee003c3d340c381221be41018a13009e27fc0a981a7055605840b28219018600bc07740498c7e110c32588c705ba23fc323899d0c9225fc62a893d040604544c581a1060e265411e89a90c6625c425480db15262eb407e876d14ee1b0c3c18ab301e2121c16a84fd06962ecc4d18591009108f6048863f0886192c46382dd11fe0c1c4ca8647133a19244bf8c55127a0684407892112b60c8411e835b084e111407e82c113f2133406480d70196075c44288610d5e2bec19d8bd70cb21f443d38743000e2aa40a9809715050d0e24382d509fa0d2c33c423d863218fc221880f1242256c0d08a9706a60d0c06b80cb0e721cec0c689c113be0bdc17c82c10cd210440e385a5047a12bc3dc435b83421c8c4e587850e7a1f2c554835b06ba19dc62285ae891718fc4ca89a90c0a09342be878f082111be5028bac888b18fc221864b118e0b7447f81a10c8e26741018a3505860d2c39182d50de22c22221c64b05c230a432582e1088a192445e84931176036c24c8443117d111604886490c96191c31682e10fd2230c45e88bb088a0bb4457862911920c8454280a3108a272c3e58669082212f462488c50d461f1c0d3853d0a6e119428844458c9618b417088bb01b622fc31488c90887131c567848514ee0c2c190832b0f9622bc42286650016312446244418afa30ec5d6443f89b62f12095ca05014502f605e812b0dea04021dec3bd074110d62c482d3091510c60bf89a4884f) (q (ReplayFast.packedGroup 6 0x1c64111c29b00fe01545bf412d8642068401682c315c21c6c39189cb00aa0634378873d0f96046c3f683910cce19a4574817304de107c2608a95145202f42d282fa8233181402988c708f611e419081a11022203c490895b092218dc2cf89950006032406b80d30196218408089cb058227e40e881d7110a001435782ad0e2e2f5c3e887430fda0e441a5826f0536025c08c8add0216043404a805f0f4e07fc2fd8224823308640ff82d3012a146c24341018922068439e87cb0fda0e44333866917ae16dc1a5826f083e171c25e84c10d5e1d7c23b81c30e320eec1d0829b0216031c04b82d5025a07fc04a40038642068401682c30e361c8c4e5818d0de21cf43e587ed0722199c3348ae917ae16dc137841f0b8e1304373875f0e1a1c6439a829b00fe02741af8119020202f40018222808b014c151899d056223fc4c586e30642198c0d0880f1242256c4d186a709ba035c0658045127a112c2bb83c9099613041838995049a2e340eb85eb17150c1e183898a8793288c55e404580a6268c327847b08f20c8433181a1101e24841ea8637132a09342b78b8d0de6075c51387c50fa2001435c82910f221d0c384874d072201141e4834b15f2156a26ec0530cc60b0c4e587cb0cce18dc12642a38562014c08a82bd054616442fb8a9105e50a8e158805311fe262c371847b0642203c490895b13461bd449e844b0a7a231c15182c10586035c3828995158a1bcc0eb84dc8e0b014c183453d80a611ec4d186f5127a155c23c83210cc6203c490802d0596080c370870501ae032c35c8307132a09342be81d70a791c160d085028deb0c842488637079a16542418995104e145437988710fa20edc59f8a0f165611da23dc05312fe1934328899d118e080c23d86798b222fd2281c2c30e46272c378873d15aa046a23dc05312fe19344ce8651118e080c19081a1101e24844ad89a30dea24f41e7844b08f619e462780d701960b044ca81d7158a1bcc3578291052e1f3c35b87850a062eca37ac053134619344ce8651118e080c1908663034224844ad86370b2a265412686f3144e1f441458291052e283c36182c30582035c0e881d7043203dc50046e380a6315a35ac1d9052a105a0bdc15f02c605ec05281c08d4b0cfc18246a186160c3407e8371060a196e08882d48563014c01689ab16c20b7401680531356263c32d8999056225d4350894114fe28c45d646a1805a014c4d58aa70c86260c62a8b60856300b44c780531356196c4cc89030c86260c5538b6104061a8419081f1134e16441588a3912810ac601689030642196c4cc80531356258c494881514fe15fc15846a1805a2b4a32dc02d120618dc4ba83330c6226b2253c4e3091e129c00680150746120a2dec50f0b7a116c25d88708cb3125c29d4647879a2ce22eac00d002a005c3bd45af81b62c145678a310ae9163600a800d002e1eba2c3c99f130e2c1442e4585802a005c1d04579802a005c006877089bf137c27788708ae717dc3894571892e2d4229eca750581145e4b8899d07a219344bf850f0d49134e27384d910e10dfe2fb858f0c390ac63ba87b501ae032c13dc9df0a2e2f9c5eb417d8b1e2bd2095c58f16c9014e176865d00a605f41e8862d0c5614f413d812b173617542d78c150b0a0c84061412b84f605f4029812b05c20d6a095c0530c5a0c84095833305c2191a13dc53d00a605f41e8862d0c5618a44cb8c25120225cc49f8b9b09122eb44c680f10eda1b0c024417d80a618b42d084d3093a0df429e837f05621a44170864706b60ccc19080a313961f2c32c845f0e26299428785330a7612f40be827b181e19aa158c4d3093a14f41be80530c5a18a42b886931736299428782b08ae30dfc316862b0ae223cc47c88f713da23f22b8c0530c5a18ac08a82bd06420aec1708647179215c21bfc0530c520dfa29ec053005a268432782e11195134e02982e109e10df6025804f09110d4e23786830d02146c1a1c5fb01290c061e8848285632bc433f8187050e094404a405385da014a0bfc5b3148d014e2c983430c5a18ac31481150cba196c17083530402084402985f702fe027c2b18713009a19fc34082a506f6082427e834b0c4a00d422382b1025615cc35a42b1861605741908329060221b2029c1150c5618b41a185930cba0b8410883530402196c1be805314ca2e6c287834b009e2bc433f81870bd2025404b82b111e623e406188ec856314f4316862b09a6028c39189cb13d61cf43e582b113262eb449d42b18de60e441c78b770cd216d40c982910561134e4b5896f126216ec379857d17161f4422387430af214ea029c53d0c5a04ac35a812b0a7a18b408a82bd05760ccc029412b8c5a18ac095893480a714f4316862b1286242c3fd896b117625a449885bb0de6068426982a3144e1f4437782c105220a5c3a1805303ae2e9c5e7453d8c5a18ac3148441932e25cc061893e86fb0454315862d0686164c32e82e104220df419088f311f223f447685bb08810df631482e102ba0454315862d0686164c32e821106a6196c32a8813132e24044b989a5127e0c3452980db0afa2eb41d480fd0eda1da450789d5058a15240e885b106fa2994616844486fb18ac3148997134a045431683430b2619741708211127e15f44b983a9175a1da44ea85490b62036c13f876d141e) (ReplayFast.packedGroup 6 0x26a4408895b07aa188c4d1868b06a60ae4231859f0d060f2c313431593522044185831f063a0c34430888501fa0dc45b581cf02a628dc18282ab0f4e04dc0f4887100ab17843f9404580a60ac4001897101b6262c02a8995068201140518aef0e361c8c26384c90e4e27ac4d48861175a1a3c1a2893d17f20b742ca88c70ca225fc1e688270ace0f8c0fa8683091a0abe1a5892a808b0d0402982b1000625c406d898b06160abc4d4836d098e2b3c18c832910c21db453b80fd110a283c3e5836515f628dc15482c50f4e074402242af80a60ac4001897101b6262c1a082dd118e19444bf830b00aa26544088115062a24f45d683a90eda1da453b8a0f13aa1e0c16281d103b22214154842906ca110c07e831710c20abc2d885db0a9215f44d144298d1e2fe44088bed0d060e6c4d184fd031e124c22588610992149218ac68f17f20c2c40882bd0b2a0f3441383e30d060dac1b28443012203f418b831510c222142498381046e01c40d78b1502c90f8e408851b0a2a0254438806308ae0fbc21584290ce50d0602982b11316000c4b888ff06820e7615e8399822a0bca1c0c4e109e621c21a0c053066626a402a89951022256c08a834101461c8c4f58bad127a188c4d1868b17da027c152837709450d06101881106160c7c18e830d0d42218444280fd06e22dac57d815305a60c141558381026e1784438405580a6036c38288ff0c6226a41b684c7159e21845778a7706160c6419487cb01fa22141b28afb146e0aa40f587a7008b01dc5b140038006015402286410c8a0c1e16e88c28027004c4fc404580a60154001899d0c9e011207ac0f50c82190c4bd40f592fe19344ce40558006015432280f505330b7445f40f580aa19141cc8003056203d458282dd108a18dc460829903e223142c885f700162b3461c88b50afe270a14cc7e906160c641948271115a21a407682a903d201dc12f822d044e2d34249816484e30c2c18c8329115a21a41b28afb146e1e7207ac0550c8a0c1c16e800280ab0e6400182b100a6256c407898b0c6626a416e88c7083e18dc4ca80550d320adc2c885f716de00d4340867f159a158c2d8834b06ca145449e81f501fa21c42d185cf110a07644fc871b0e42272c393818d13aa1f2c16782f70a9e19ac07a821d09820e7202ac0530c6e265431989a9083e2044407892108f2155c1c189a3049a199c3e887cb141e1d4416189f90582035c06980cb110a075c43082a906821ae4197874d0e2a0e7c02a8491079a16545668483040219ec33e84930735015649e844b0afa2b141f18b8b00aa09c414c441f90220c2c19583190652218407e888506ca2bec51b82a90f4e03b40f4807704be08b4113849309be05921e5c5150ad10e66001810104470b74596410180a6019e4bf8651008b0b7446340038562014c02286410c861914111800311f623d4457820318aa23b431b88f90cf223dc2bf86570f761bf432288af0cc623f435381f10b76112c18c860d119a17a462040038446198c02286450c8619040338809130e24644a98587000624e409680d7019609ec1cc400383420f2c321864112f6254c48c88090c8a230c190802d092218dc1be89910006032406b80cb0202272c50c82c10cae075c2a180050d661abc3338a270e2e1de43e887cf0e861e141c8826f17322f74260807f01422d021e5c641064207c41ccc6371321019e11180450c8a190c158839900ce16442fb83cb117e1f9c45888b7159a22d409680d701962dc413dc3210afe195c13d87b487970ac411280668793086402883e080cf088c19080450c8a019c46281f116e1019e111866300a61a9c1cc8321008a0ac462a863705461dd432b80d701961efc3da87bd0e86283c36189df0f0a0b04333866900ce26240f8898480cf2c5c19081a10fda13041c88b43166a0d2c34184fd0a5618244c9891d00cd0e661118321008a190c1588b2d040618dc14dc97903e219e44be4223844618cc48041f3970207ca111c04504460a6c15841f38d160d4c33f82b90a2a189430f8035015a176c00681f3043101362c885f7009a190c596898104061a2c5f68565013e0ddc1e782a509450a6e3228641060e0a6c112c2030cf104663218641165a25ec4c082030231088e02286410446089414d83990c8a0c1c0d0863718aa0a8c3ba89d90cae035c3df87bd0e86283c361878507220b045a1863304de068459a8925134a265c49f829703ae1a521d0c6090a910a8e15189930afe24ea112c225073318cc4c6422585620114111822503421914186830700a618dc1cc863313490e6615186570f7a1e1431986a711ce24fc1b884ec860f18cc46442d386e20b52151c5810af624da112c1a1063e124415183cd0b2a08942418827019214541698477076e18cc5ad42d388d20e641e542a38c820a6e319899e844b12443228a1f01e22a7c31b8c551361088e02286430c66260208cc31f061a215c46d83710cb61a92022c2b100a6256c490880f11fe262c0d086e3064211ec23c82a3133a193c0228605023224f409680d7019608941608307132a27e40eb80050d661abc38b86e917ae1f443a186c30fda0e441378222844b014c4ad8921101e262c158847b08f224f409680cb0642068439189cb0de21cf43e587ed0722199c334826f083e1304183899517ae16dc2e386e70ebe))) (q (ReplayFast.packedGroup 6 0x294438838d0866178414a8884825b014c49e83cf175a313c4ca41198bfa0faa06bc05312fe002c015863312e2028c39189eb153a0e9438d876f1022000c34682030d061a0460184fd0a2617f42ff8871012a18c422d8995075224f42ca806307de0f1c576847c817b15b42be85650bee268a015c02d00a626ac3218983001618cc4ba80a30e4627ac3188c5513322eb44a0400b8006002c015835b06420bbc05e8641166d00ae01680530016024407a80030056190447d83c1061a1a34470837114c9024655389aa8017014c005809104fe191447f8321135102460168053001600dc00181150d1a02f43228091115e143c18f831d061a19fc4228869115a17f427582130bc22f1452f40bd805a014c01b868d11fe231c18f831d061a1944430888501fa25fc275813f0426143c2f08bc510e100de5b089aa8017000c029802d022a002c0a0802b012202b41b886bf006d02b615e80ad16fa0c8446640ad8852240201bc15d047a029c0b6850f057a1a1c2fe85ff034e02b45be8321006e19dc46640ad847a05741858901061a239c3d68153060a01dc02d82ab026e02d422d8b5a814f123c1be850f091e120c10184870216043401982d10d0d00ce27285ff0aba02540d382ab045600cc05683a303c20862048c64311ea0c8408c402b91fe0c84015400b8616000c029802d022a0af4331800b0d1a00ac08c850f0c66299433f83710bfa17dc0248b0d06ee0dc4346804508dd01261a0831f061a211a022c4eb034e19cc318853908b602cc05385e502ca058411b8b1480570c5447f400b8616148440b8903063e0c7418688650d4622244748afb02a606d4155807102c204dc099875703d21f540dc845b1219000e02286410c8a00ac183802b008a191414c802b008a19140018049012222ec06d8aef098e13244648845068a002c31889b10ee9024616e802a80930114015864500060ac418582dd1176036c02488c90b5e05642638acf065209c40e88a7710d201dc3e582a916c5012600180450c8a0ac401582dd11761fa4185868f17f201241a5836b06ca110c04888ad14d60c5c31888451182002c24980711362195c3d987b5031a274c521815704f212f410d81af024a0bf2024c68f17f219143f48b2d0d0613f428d8091012a0e6c0d9818f14422112015c0450c8a190c3208003056200ac4c38977117e25a410180db009219e44c487750af616044c285891269012645f88f706160c7c190831d061a21644c6887d11ba0dc451b8afb060a2dac35f87af026e054c0f48055001900ae0228641000602f4024896d005623ea024c363017a0114322864300060ac410180490dba0684015897312ce250c48587fb057224c409680d7019609ec4b5858b189e158c1e385f712de11ec205844b10f2195c4ec81eb0f7a0a2c37f8baf04310ae62c4828312d617dc0f8896e809302f40228049014600ac39189eb057223b41b18045009202f4321802b18aa23d2024c2b106c601241a58203017a011400188f303420e4439e8a190cae15b45fa840a86c702f40228645000622bc01588ba80930ac45f680bd008a190c101836301b600ac47a88fd0eea15ec2c0876511f100ae051872313d62a744e5873d0f0a1bc406d81a115c601243ba839500562cd41c883db013a180a1b1c2b117da02f400188f307c60d8a205c96f0c86259c2bd840a88f70684022800312de190c4b38ac10d6a102e2c0896b0b121a721b1c00311b201144b7864312ce080c1b18c530d390d8e0d0804500061fec48589430b021dd432b89d90816035c3d987bf052e0a440c68743141e059c1b182c087c70684022800305622fb44b787fb12861914321802d05ea0f8c34e85810cae27643df87bd052e0a443a1878507222ecc22bc17715290f8e62a8966817b0114322864105620c2c05e88fb11860f0418f831d061a217444088e1039e0dc45b58a370d7e0c143b882f382a604dc0f482ab157e003205ec0450c8a000c15882bd017a09fc101816d07c60bcc1b8845712022df44664457866610a618688e687c7003c003801110260ccc3cb42f3800605b406d80450c8a09fc0ae830b05620af4179890102b2131c5678b7d0652074453b88cd10da1f2c0a98665055601c45b442f381b60684199830d14a6239c0a987ad05a60aac0f4805b01e208642b68a9e82db23cc1908972817b014c08a82bd05e602f4158837102da003c00380110f2e07ce18688d082db000c15880bd06e20f8c1018115008a198c08c82bd18aa05b42c885f70c622f6c0f943e391e60c3446c40bd80a6045415e80bd05e50f2e27084f314bd02f61588bed022a011433181190006080c05e8c5302d90d064668317109105b6022816d11fa23b42c086570f6a274c15ccbad0c6223e20b6c0db0406011415881a1061a18c41518657153e1ed407889d305a62a745db88d28233190c08c88f4817b0c2c479831f063a0c3442a887911b21f6457d8a37060a1afc3c3813702a607a43e1805585560152022c053008a267432788c7017a0b7447f40bd80a601144ce864f118e03d423c82b1000625c406d898b06660c540518aef0e361c8c26484bf031a1bc402482b906960dc407e82f902da02f215cc0531316000c4b882b1008a267432788c706660c5405187230de2012407880f5022a0ae41e884a909110ae60298333062a) (q (ReplayFast.packedGroup 6 0x46408686970bf6167c22f80950496135c29940b780a6032c4d480bd132a00ac4ce864f118e2044001802d012203d4287800b0a4204744b880a30e46272c4f587cb175a1bcc49e89a30462167c05b411d819602f4029802b133a193c4638811000600b404880f50a1e002c234848f0a2e121c08681190d2e0a942cf8a0c8233014c4d489950006268c126856f0de61f443e58a0f0f1a0b0c2a480c901a60e9456d88608197014c05e89950056267432788c711fe2044407892112b6000c016809101ea143c005868d0c6629944b8834b06e20ddc23780db014603f404b871b0e46272c0c686c113d61cf417c82f7175a24f424b84610a7614cc0c781a7097a139c26c838d10c211cc438826d032204a41d785a3145102f6029802b133a193c4638811000600b404880f50a1e002c29086311352032c31b897101b6028c39189eb017a268c11885f30bf6055c1b684bd10c2069c4ee853908de1164601887081ef165c24b845f0a6612f4239866b074a16c42aa8b93042a189a05ec00b00a600ac47f8631135218dc4b880a313961f2c39e871b031a036c4ce864f118e2044407892112b62ddc54286670cd221842d885c30986221405e81eb01fa035e61681528197014c31889a90056267432788c711fe2044407892112b6000c016809101ea143c00585210ed603f431b897101b6028c38d8723139606344f5873d0f96055c20d84c3017a268c1188597016d02f60b386670b6a202c55a838f033a0d3c51440b78d0a272423740a7892e191a026c6670b62170c2f6888480671a3433f402b80a60e7400582030056013405e86430066029c47988f501b6028c3918c5313d623b45d688f9142e17dc07b88fc814f080c0538c53019617dc08c80b70546035a05bc2030b16313c1e3812712de255c48e893b01b6028c5778a850eea1c6c39189cb099e130c0c686f113d61f2c54e8667074a0f6c2d880e7023a15540c980f115920b4c16a80b711c60d2c37b41278b16049c2c086570eea1efc3da87bd0e86283c4ef86ff0582199c0e885b10aaa0e941f083df022e18241ca41279262028c39189cb13d61f2c54e8667074a16c42e185ed10e5046649f8973134a036c07bc5810ee9032e00180a718a6285c38984410196035e06b877503e2036c4b740d7822a0b1c3ba40cb8e260a8a053c6431302259c06d80a30eea1c8c4e589eb0f962a7433383a50b6215044bc8a170bda17dc43d85c312f900ce05e804d0056002c31b8033120223e406581f10bee23f2019c637017a013401582030016000c06b850f091e3154243848306fa042c08680f70bee0a8c08c803303e2029a019c5f70546000c32b87750f6a034c4ef885b0cce00cc58b887e823317dc1518003132e195c3ba87bf01a6283c43182c10066076444340f7809a002c101802b017a18dc06b80030a1e158c38986870ada0d2c07b81191326029e4e187751106034c053885e8233002c015804d017a080c31b80d700061c4c2b1856d0a1e1a1c1a580f703e2000c026800b040600ac05e863701ae143c343834b0ac615b432b87750f7e034c3a1885b071e029c60e40f78006269432b87750f7e034c3a1886304b6029c44340d78c860a6c4c040cb8406285c2b188f90b2207c447e40bd809a00ac101800b00a60af447f89a9017a25c406d80a30e46272c4f587cb0c7a162c2b185f71346199c2d885c3110a2a3c2f640bd80a626a440789210596155c001802d01ae24f405e84790dc218dc4ca80cb0ae6268a065c57d0de61f443e58a0f0f1a0b0c16083ad0196075c35c40bd80a626a406b893d101e24844ad820312fe0f3c6278995017a284c2b585910bd2268c12686f317161f443e587cd089e283c361878d0dfa0b0c16083ad0a92183c06581d707b20a4435780f70d6e064c08f40d78006014c01681190586272c3e580d70de618dc4ca41198b2a128440882030192034c4308a1315b608042b183b707ce069c2fe88710a1a08aa06bc595102214844d182310bee117c04f89c914f60252026c02b04060b2c0058053005a24a44b189ab120626b43218983009a25d406d80a3179a1dd439189cb099e130c2b686f113d61f2c54e8667074a16c42a089990b1215542f68941159222241ed8503016e2fa408e819308061d62026c02d00a626ac32189830406314c4a086370406266453f857f03e21efc3da87bd1386269c50789df0dfe22242c882ad0582199c50981d10a8e0f1c1e4402b8406002c001802b0d1a035c08c834b06f20dc41bb8633009a143c33f85f718a6049c05189c10f6a000c101850f18a61a3433f85f70c620a8c32b41278016000c2908a2d11b223cc4b789310b02195c3ba87b30f7e0324069818d0e861ac442a82f904b606d409288790692057a026c6430cc6002c026896712fa036c3ba857b0c6225e208cc64300061a340058bed14ca25f431889790af618cc4b380db0ee9035e001802b0d1a198c165855700161484029802d12b62484407881101ae11e43198a650ca625c41a5837108de1dcc06d80a301fa025c38d872315de06344f582f705f2106c2578221024e135206bc05311fe2044001802b0d1a080c005863312e2036c0518aef0e361c8c4e584bd031a27ac39e8a9d074a035c1a5837108de03f417c8125025a1654031846107ea2bdc08c8563134619f429c84bb031e) (ReplayFast.packedGroup 6 0x122424180f50206145433d87a710e215ac10781e915450646029802d118e19444bf864f133a0f1c1e6893d0afa112c1d481290e9e0f7a009c0131109034e0ec85bf0d6a0a5416081970346066c39089cb0e1e275439e82490a9e05b4069416783360e9c06e84c9052e0a44161872313961b044f5873d029611cc1c8841d004e2e520a0c5b10bc2174c438851509060f1c1e6893d0afa112c1d48a7c825b04641c0404d80a600b4463865112fe193c4ce88ff000620ec40780910b1618c44d483210c6e25c4026849b13161a9c0658b910bee274424287c50fa21f2c50b847f01be03443938743141e29dc0fa8687174e0b04236834b03a20e9416785d701fe221437281d3053d0136029802d118e19444bf800310760244096898b0bf201340f681e30f4d013600180531076204401688c70c9e2674048858b040219444bf812d1316143c2438107012a018404b84830bf219d41188631135223fc31b8971150a2184190880f1242256c0a082c1058600a406480d1009a154c0ab88850b86074c333832f0fa21d0c0b68b9704b5055e15582190fe6157c2f3404d812e193c4ce858b0a7e203c490895b009a02dc3e887a70e86070c0fe816d065e1aa410c86d50e020a2c1ab8bbb03bd050604b863712e2193c4ce880f1242256c38d89cb031a1cf43e5816d009a199c3348b770b6a154c2e184c3110a28a415581670fe62fba096c0530c6e25c447f863113520c840488811000620ec01688c70c9e2674328897f025a24f42c5880f12b614840658b910d4e12143e287d10f961f3c2fb80df01a21c9c3a18a0f14ee1e1450b8ba705820824236844d03ea0e942eb888503a60a7c37286d501fe0d54167412d8b16127c1e680650b12287c1f881fd02060ef2093c5df0ba221c2029c02d0006014c1788c35103d014e0018053145e208a029c02d0122049c31582f102ae05040968003106a20a4314883d0c5a20bc02283a91066143c33f85f710721bcc2dd805282af050434986890c560bc40ab416d86aa0a441c741599482274c4da4157800620f44198835105201146054141825a164c24e82f10c5618b4108412d80060bc4611881e824f000c190812681eb03d42b0412993a6290c23882bf0a99049e3148276823b1a44349898882030b0408089cb0e7a1f2c5d3866706b219a208cc22d0fdd040616084171396065c0d1873d0f960e3c33386690b6a0d542e0851e81ef003425240f58cf6120a069c41d004e2ed2065c4c70c6e25c2061c5b516ee1d6205ec2050acd01161908044816f07b4036803c814f065c6024091805a02444d5864b118d024600182f11825019e46088bb04fe232445a8c331189014e2be878e808b131c53c89b4805b000c17082df1075002e52a88228007014c001800b005a190432280670d36011407a88c30a1e00aa022c00b0006019c34d802d0c8a0454111850f0056029c45a8045012222ec0518723138227ac3da8bad11822cec46285810cad024601686450016019c001869b022a088c287802b017a232402280a7116a02dc31b88451182034c2bf81f10586231404882b70b2216c45b740bd822a000c005802d0c8a019c11180450d36143c01580a7116a18cc31888bb01862302022c69b0a1e00ac02288c906320ca419588ad10d221141b282a91371011634d850f005602f418587e9057a00cc5328bf90bfa17dc1b28443115a011418b8844817b18cc05b88c906562112033c02d00160b745b0402d8016000c029802d13561a6c03380f5133a143c327802b118d019e0058003005a014c4d58115017a25c406d8067014e24f407b8995175a1db450780a3020226a4065836d036e2182080c30b1356143c34d8811057a00cc5328bf90bfa17dc1b2844301fa011418b886081ef014c05e8971000600b44d5800b0d36019c28788110b1608040de86311352032c051871b0e4606344f58157097a03dc2fe868306960d9422180fd143616f207bc69b0cfd032e18c832901fa22141548544817b002c001802d00a626ac34d8811022a0404319850f091e26a4241841f079a24f431b802b016e218406982c3017a16442fb89c908861a1205ec9951352268c126857d012102de24781b709ca0cc2048c50f091e121c39089cb13aa1f2c2a4866b074a12f423b8331018206ac087402b86ce1a0a005c00300a600b4005802b01ea024405b864111f602f44c880cb12da036c0518aef0e46272c25e89eb0e7a1f2c5d68a9d127203dc4cf87750a82199a07bc68d14ca10345b340cb805602dc32086451186000c0168053012203d4287848f09060df424383d1021a032c34b859f08be0a9429984d709f1032e0158003005a014c04880f50a1e123c24183d1016e1904319899f017a2644005899b13661bcc2dd87d10f96283c3c682c30a92032406983a515b6217205ec02b016e190432288c3000600b4029809101ea143c0058631133e18dc4b680db01461dd439189cb0ada27ac3e58a9d0cce0e942d8855503da07ac0f188810ee2170c623899b07a21a5c07b40b7800600b4029802b012203d4287800b0a4202f44ca80cb135202dc4b880a30e46272c4f587cb175a1bcc49e89a30462125c2cf845f0a6612f433585b10b8e189c1568884816f02dc06580bd00a600ac4ce864f118e2044001802d012203d4287800b08d2123c28b8483090e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a2c04f82a5006a02e436c861e819700142bf86570f6a290c1d687bd0dfe1efc3a180030c8a190c320844b0c6622ec1d4812904b2032a032c49f079a01942ca852f104e0fcc2108a5f0a2a120a05dc2df00060ad400182031066001432188310fae2094415802d01760d2c1b888210c6620bc3188835019e15fc2bd8829107217dc14140cf861a001432b87750f661efc06f80d1031a1d0c507838f0722029c16040bb800a000c419864310621f5c412802d17da20e405d8633105e18c441a857b0cae1dd43df87bd01be03443a18a0f0dfe096416081d70d521b1402b8c5510520ea456340cb87be0f941cf825d00ad02ee185831f063a0c3440c881b10422bec0d88a370d7e1a9417987a8816700b434680050c8a0c7c18e830d0166143c33f85fd0bfe2cc43f48845079606a429b40b38d1a190c596885710f6236c275813f06e2084c60185e10ba9026e1818305044e0246097809480fb18c413f4053888e0f7a026c631001500b6002863f000620fc16f8b6080271454343400580260014001883b070628ba014c31913e22b62009c2ed000b000c0488675005a014c4ad8921101e204441d88ff118e193c328899d12fe00140098495093e126c4b8893d131600a44ca804d1346033c61b404d87521944327809a8053014c001883b005a231c328897f0026126c4c5849f127a12544b880050c9e267447f880f1242256c0488631005226a42638b9100fa2bbc3e287d10f9e268c06f80d10e4e1d0c3c2844b020209640b68ba70a460dbc36a84fd0dd20cbc61f80ff017500a61908c5a80270014029802d118e19444bf864f133a000c41d88110122004c4c5850f005226a433f84870bfa17fc08381a9012a14ec12b845b10e2136c07d8861150a25c2014c50f102200cc2fe85ff0352134c12b4013800a014c01688c70c9e267447f8091009a02cc4d48029134601f44ca801300a626540698091005a231c327899d0bee0014074407d8bee19fc27e86810696032c33487d10f9e1d0c3c28523071e111c145807c81d316444df40d38122014c01688c70ca225fc002864f133a17dc05c85b10cce1f4450789f9110a17742e788708173145433f402980a623fc05989a9009a001401688c70ca225fc327899d101e24844ad8091057a18140808029132a093431e86f303b6075c37a87c50fa224f43938743141e15f4225825902da2e9c1618b8b0daa1adc2f4832f0e0e1a0405c81f902b100a602988ff009a203c4ad8921016626a401688c702020744002865112fe193c4ce80031022024406586370cd225c43e287d1150a1c9c3a18a0f10c209640b68ba705861b5435b802901a21b9c19780ff03a607142c58201110a0b3c0698c3f069a146c07e8c2d0129034e02988ff016626a401688c7009a19444bf80cb0cd21f443a1816d101e256c5d382590daa1c0c4908101141e0b0c01487c50e4e14fc00280910472049c28a8c3f090e03c40ef80bb838a0b3a059c00500a600b4463865112fe193c4ce8811012202ec4d185f7013e19fc28a8569019e158c30e861f050a02cc04a40cf80a600b4463864f0b22267205dc0530c6625c43188995009a001401688c70ca225fc327899d11fe203c4ad809101a622140b380bb028221841a483810ce502ee2fe85d30fde0464340867f0452062c1bd404d800a014c01688c70ca225fc327899d11fe02441858321063e0c7418680bb1352218444280fd12e218c44ca804d0bb605044d1404d825a19ca002c053005a231c328897f11fe193c001883b101e24844ad80910cea01344ca8005092a127c24d8971127a262c1d4804513521a2c4d1809b8afa112c04d89c113a6290c09482c1058611b42a483ad03ae03440bf409b80061d3c3c083df07ca0e7c5a7874d0e961b2c3bb805700fe1134449809a800b014c0268995005a231c328897f0c9e267447f880f1242024433a82bd01d2262c118850f0d1a1a5c4d4824d06421bcc3e287d10f961c9c3a18a0f0f1a05b416082c303b6075c06480f5127a15f42a4863d074a121c23b80f109ca135c25388610bfa033c343800506961c240fc82ce81eb014c01688c70c9e26742ca8053012203a44c5868d135219d4118804d005a231c328897f0c9e267447f800310760f3403286f50a5e142c41389f5077221c2074c053009a265401688c70ca225fc327899d11fe000c41d8091057a148407a89a90d4e18f419085f70b221f1c57a8acd0ac6004c463864f133a07d42c885f70a4219444bf88ff055a0644310844701d2218410480e481d3066c57484cd0fa21f3c3a187850722197c29440e581d2048c23384ef01c9048e0468061035a055c24081228323193c4ce85f70ca225fc2d885dd0b9e199c43887c50a2a1c9c24382af0d0d05661a582ce81eb014c0268995005a231c47f880f12b6024434589a301ea221418e80d281eb014c319897101221a2c4d1866f0ce201344ca802d118e19444bf864f133a23fc001883b101e256c11c819102ce21840ac8489090603d4081867b0ad607f4107820b034a1e9a0acc053005a231c328897f0c9e2674407892112b60f1c1e6893d0afa112c1d489d717420f7c53e81db03ae03443a785b30d7205620c8c0530c6625c4048868b134619bc338804d132a00b4463865112fe193c4ce88ff000620ec18f830d10c203f40e781190322) (q (ReplayFast.packedGroup 6 0x26e13b862f0136221443082ab146e0b240e786ad06061e9c3f9822d00b61f742158870813709dc3178811110a026c430429f84ee098409d81f103ce0b641818a11108a23141168a370d5a26dc006879c85371a5c53242618c72071616c88c0837b133c5ec413b85b221a2048c63916e501be0f382ad00de1fcc03cc2d9108901be0f3826105b229b411388450fd20242033c4eb00cd001e003806f00f2025409d885281c7003c0718c43037a071202bc00700ee07bc02b40678d3e02ea00cc1cf025e04cc00c800700ce17d20edc1db11490a0e193828285331fc43a241db8d3e210c0ed8866852f228c1e6889c850b18d44524283863e22a213fc4c308d9083e10782a70ce6176c49186ad108109ee46d833710ad09e613b88430676219a13bc337066a2102138c003113509b62e485b90ebd0976261848484b725c4001863b114d095e16c824882c301ec0b041d980e2076440641ad910a21840ac81ac84a70c94434424b8bba189a124c003114d076e2ed81da847b000c40e423780062232115c20305a9015602a81e90f2908a624b83d0842b000c325863f042a229c111c2e1111508862dd8c3c842b18fc325813185b204c2109c003181a20ea102c5bf04090126024884284230ec423a407d8af601f2107c33f067a2102081c28d0205049e2ca82108063101c01840558c6a0152020c041024d01361c1804c82070c940814031811a00c202ac34900a900b659a802c839b0cec0e641278132049a0e2c33b038906e619d81b8809b050c02640b3867602ca105c32715d100161c18004840b18d403e40a78672029a086c04b021a0252100c19901aa046a0d6c33b035907f659184ad10e907e60ce8297072506b60e788110d5a0c0c51b8227045a1e9c0d381ad10e107ce52f81ad80ee06b20f6c6391329078e2748aa483c316c430e4191832606420efc4e70bc219ca0edc4eb069219ca0ecc2ff02b5074e0c98b0e82c3069c0b041cd839e05940af807702661e520e2c1330372057a0dec071082106e626d84e9016506de0718b88836727840d241af801a06b62748164835729dc23841a98c5e26720d2c3271405068e26787448337130c33441978c7226120c8c19d0da905fe24e859b07e901561828b6b0fca04dc0a98055123d059e16c88c882b32214096886082af010c2f84141877210ca085c10b090d04b60e7891482531e145f24127803a2ed2091c46b0766271c0904119865a1cbc3af41078bb219ca081cbe90b9504060a982b30fe503fe26284490a5903ee19786c700b103965d380e481eb2bac4d540e588462f4a06fc3b90079037643089db0ae9034e31c88c081a3028429640cf8c6a223a065c6351139030e0ad815f00f6094c25b84f4815b066c26680ac81770d2449340b7868e0d2443340b38266317400a403b93ea00ec1f840ad864e278a053c33d10cd01f631888a0809b0c440264067853a0196155809480c30c44186884280af0a84134405385aa0734181404d80922232022c31f108100d60cd8bfe805b149c20484bf0e8900ae52988a9064a219a014c86b111a0c3c433400b83e61e52002cba5015a22a2001c0050016190432288c300060b7c41b400b800a1914001802d0052002c596881f0ae6231417580050c8a002c457802d165a000c40f8065116a00a424d850f0fd218142c0802b006a22ec033868d006602cc3ba85ff01ba06a442284eb04ad00d600580050c8a00ac4608633119209fc0f8402b800a1914005802d165a000c40f8065116a1604014849b0a1e1fa42c5807d040206a431888c90c6e22ec32b87750f6a1ef44ef86ff0cd2120c25e846b078e014c29a400b85be00b401480bb0a1e00ac2b98003001620e2015c69b0055002e00280031046080c05d8c531052160401a8835008a20f400581f0808b00140018203005202ec0168c5310521a343198a65105e0d2c1b883a91042195c1868a490f661efc3da877503b206343a189d30192300440d82f9072211b440c8349024a063c38e4035800a000c10180bb18a620a42c088251056013462783c70c6220f431b882f0eea195c06f87b50f7a277c37f866908d6130c1f08a8101861b2402b4029800a191400180a7103e0bac0028645014e22fc0168b2d0006207c03288b5006a23243f488b711621f9c457827f008a230406780cb0696195c2c088c50bee285c0fe863711762e442638a8500521f2c2428845115a29dc064844508da01841d280b70f3a040c5384045800a191405388af006a09fc45f802d165a000c40f8065116a23242bf804503e2195c4e188bb118a1efc3da8869092a17dc2c88a0f13be0ab41608ae90cce1f1c0e888450b622bd42b180e50c41033e0028645014e00d413f88bf005a2cb4001881f00ca22d446480cb0cae160446285f70c6e22ec5c884c70f961f3c53b878508da0f5c13185228197001432287b513be18dc5c888ba814f0b7416f8203017600d40168005000620f400580a7106a07c433c8838814f001401a8003107a20cc0168589142e20a42fb88390b02195c3da863713be2e44417402986422e4426387c50fa22bbc014818d0e86037c068838f014e0e4205dc003000a190c16f8830806b001432280bb0006207c01a82eb115d00d605d80050c8a00b45968035118a000c40f8065116a22fc0658631118100d63f485f70b22) (ReplayFast.packedGroup 6 0x1ab42908663070618e402b800d00861a9c34184fd17ca1e0c50c865705b226c202bca11146e0b643ce405380ba037a021c5dd00ad00fe0008325027600961a580010c8a0c94193809a80230d2c0008327002201e4039830b146e1ab41818325064e04ec508822d044e0b6400fc7e9034e014a008c34b00020c941938645008500061a58215003e063c0cc81a1000209dc18180690696085400f818f033206840008277060a06740c982f5022a02fc0088a9504d6009423c811100f209dc18186ad146e00fc508822d05b2014e45f8b8903e61e7201fc305025e28dc181887d10d21afc1698053012a01040368752804b063c0cc81a100f204ec13b86ad146e0c140978a11060608b416c88bf01ee2e240f1401184ee0c0c01f87df0fb61f9c4018a11045a054c3568a370e5601c407581ae800300043218001003e0e240d0819d0326066417a834b042a02fc00883370532212c3ed85750b862a543df87b504e61c444ef819b17d202140124011817e085400880e185b2232a008c34b0606086c05f8001003e0e240d0819d032606640c782150022298442588570aea29943df87b50d2e1c444ef885f03362fa404285c3004b1d7c368802480230d2c181830504720bd408a8a37025e004445e87ff12ee044435f8a9500a609ac38f877b012a01b63b5868101d601b4298816480230d2c008807385b222fa008c305025e1ab4181821b0472143c53286870d2e0a042d6871f0022005c04a841509d201cc22d81650a6a032424b80e10cae1efc3da871113a6277c599819b17d21d7c36882b90049038631c82a2817f1914000408b921e1ffc5144085899e0722000c01f03320004041c34b013501a64c7888910ca284411686ad146e24340348756808718bc021406989d201ec4884043835a262a000c001026100961228243004a01a2000c34b003e0e241aa8651042a06640d0819d032608cc0e9819104661aec1b787790a0e020c2e180e101f20c1418181250436010c000819b17d206f43a240018002170c045879f0fa21f3438886fd048a2ed41fd84cf08322b0c30985590bdd020e11982390206020c0cb8305060603d4092821b0386010c136819b04ba1f3a021c04303362fa40d1866c80871f143e880bf0e221abc1228025048501062d6827c803f007c15a801f05ea085413780410c8a28240b982b08083010c00f84d1008202140b98a088083134406a87d10df6052c12089ee803f010c02083950e76277c613801e81f3248448982a91251038617a833704f6219442c82a710c1027646380f91179007e00f809d0ca204c204ec01f026201041ca873b177a0d5c1aa8215003e010c02083950e76277c39f86690696040c1818239032e03d41178011060a12f404e8097012a04bc0bc885910ae038443040418082007c098411b97221f443e786c30f0a2d0c22b8be281eb040c07a83028083010c1378293052a007c10a835702360214328816f008102160cd808503931724336416f8fa21f3c361878516862f8c29686bb0efa1d8c28483f91626114c1ec82cd023d040e19b862f10c101063e7834b04660a6414d86bb060a1df4092850704ba09b40cb834b05320c0c14d82330f9629dc3e8804102de040a0cbc62f135505be06c821082071f141a58299060a049405f830304661b5414d8239065e070c07ac71f0205010610d86d50e221b0c11c804101b22f7c5da81c301ea091a08dc357008609bc1498295003e085426184cf010a1f34328809d898e0d2c11986bb0f42133c26184c706960a6414d83030ebe09b410d809c81f304745324041843608e408d81210082091c01080f9038603d60ea871f01ea040e31782310d01027636f864f03ed021604181030c5e203a041c62f1241007e021834b042a007c042826f072a276439d873d0c86274c4ef86ef0cce19a45c885c30b92171c5f4819b032e0a6c09084710eb2008c1ed8746803f010c10a801f072a191439d873d0c86277c37786670cd22e442e18b4303360bd41a5829b04da1cd41af8173032e046a00fc04305ea0d2c10a82950526191404187c50fa21f2c3e786c30e2229dc50c8785168615d432b8a95066e1904321816f02e605dc12e811f02362f9400f80cd0536027426785c908da10741ed826101f50276181821b013a16e411f826d139e1b6c38581fa813b0c0c10d82b70b4e07dc3cd87990d5e1b3c14f40838cd22fa40cd82f50696133c04e808302de05cc32184cf098e2fa40cd829905360c0c200875f04361c243c9819702362a7c37586ed13a6190433386d708e207ec2e3823f03920eac2c14197899e131c0cd80cd01b22fa411c829906060a6c3ac86af03861c7c33385c715ca171c15c8155032d0ae631c8b168537244c494890f0536247215bc7590d561abc366829f80d2098214cc2f5066e09ec432885f05362162130c3030436091c0ea8260813b0d7c54a82990e61010e14f809d0e76010c1378394813b134406a8ba880870a7c00ec2b51412010c26880d5034a1f443e586c30df629dc090814b08ea027400e841d17290ad60d983948563134406a835f0e6630bc3768b43024202741b7429f86960a7c04d42af833616dc51484cf0b8a19b2154c90f054f1a4c532425d898612ca0acc25d083628a204dc09b0c5e056214fc34b0c8a0a7a119c80f102a200c1198a650ffd))) (q (ReplayFast.packedGroup 6 0xb6431a807481170dbc3bc8b07024214245d989c7004611c203ac001119218bc03a407f935201a632288c880a70004029806905c20d2c000807f1152229c042cbed01071904451407f8c6a0b2c03cc00102cd014e000805300d30a144d240538696000400d80530d221a0c34085150a3617ec2f9862f0d2222a43f2891f012a176403440758c8a26a2029c0010156014c02ec645114d014e000864514b9006e065898080030854000801b003b000c455401b8006000400e801b05c200e632188a6803b000c00e403188ba0acc125401d80ba000400e889f0036198c1a5846907060454453803105761a9c02186830f7a13f409440318002007444f84c703420d2c0188313144a190427e8bf7114500c6000801d113e1f8c44b87e500360b2c331834b111a014c185832700561f64182884316d6054c0e781370266247c159879508ba177401887f2803b000c00e402f82d60b8a00ec01b00020d2c00e87e50cc60c2c1938ba500561f6442186f902a62dac0e78071146e1ab40d3891f0f2a13a422d81cd007200bc219824f016900fe45382a70d0200fc44e405f8c86010a00ec05f0c86000403a88a500be22443f1889700362274287801d00861efc3da874313be0e540cd85b5037a1d140c8800100861efc3a183950332210c1a7888d00861ed44ef87e503e2199c45085b10b86219c0f580d68087195c320857b0b02228c4508895052e316200ec001114a225c3f2834b05160e24137829510ce0074421804306a2223413c815316d6073c3568a37036a01c448f879508b61f52021c00111221f8c44b80430cae19042bd85811146228444a8497086901d602f800106961a5c532806d8c86227202fc001114e0176170801a807f17dc60b401b8002015c32280010696006c1a78351069a222c59089cb0f96036c03c87e7116222dc1898ad90336133c01f85b517622db4514403f80da231200dc001069603f401f807500f20d541ab805d070a0e1c331802b06420c9c421830b142228dc3ca801b113e131c03c811508d2017c15d807f098e1f8c44b82150f961f3c53b878517c614b407f819f157a13f422386bb0d0e1df43a485e90ca2225444e8509093a09fc1d283b5143a15b42b7829707d901fe33285bb1895017e19084c70fca1a44341868109fa17cc2fd8be50ca21e0444e89df0a2a146c332891f012a16c4034405d800200fc03c835706aa017402f83330146252c489880313961cf43e585b5037a066c5d88b7913f5017e02e8001007e01e41aa807501fa0d2c44b889f0342131c512866909fa1f443e78c3f0d0e1d0c3c287ed0c9214b455e828b10ce00742238895108609e42d081cf146e1e5403b805f03d2097c10c82270cc2081c2af83f280bb000401f805d00f3222c19988be80bb000401f834b00b901d645383331315017608a84690576017408a846905760ccc051898b100a272c08e87cb0d061a0432886670be617ec4bb85b10a2a146c2c6809500d31174037405d914e227c34881a1098e22cc512403f80020d2c034805d000200fc02bc003111500fe000834b06aa0d5c02b86931242203c4ad88a70146272c39e87cb007d015e2908a6500ae16d40de819b0cce194410a823301f222744a380731016028c0ce86bc80db1a5c34085f70a4201b404e4073928e022a037c2a513d101b632688c280d30c84453888b054e2d1202ec34b00ba1a5c53286810bee13c202ec34b13462314153851080af1f44507865101462272008c1a709d22772000c001042a0044474834d01c1014e0d08215177e09bc029807f0235014e26381a1042a2a54617873b0f0203443f6401185b20042012c6970d061a0428983428023004432a866306960e0c029802506260d3445f81a1098e190451288c309fa1a0c34385f70d4d0096012801080a7004459680110696299434b802506260d3446281f101a5010e3df87b50e86277c01fc19b0b6a06f45148bb116f100960008bf08023000407e834d0261003e10f821d17be0562000c001001e18bc4ad400f842a00044b183ff07fa0fdc044808701020d2c007894b03422cd43c089df0c8a2e44105830b064a214402b886e801f08544b18643128e0ffc1fe83f70112021c040843d086e143c53286870d2e255c007886f002229b4428812503320c9c06a84d1028e1b043e781a480231fdc19b86ad146e0c14181812f050216b404a81a7142201c45c181af0e6d003e19282950b86184c1cb87a2800f12e451540018022131c0008325064e0e1c185834b042a0c141818007102e22244328a11045a089c3568a37025e1d5c486809501d601dc0f78043134e18bc4d58a1500a62502003c34b00020c2c0088521064a0c9c1c38663070600944208007108a18bc43085750f7a1e145f184fd0ed61a0c353861900dd001e1ab8355069600041858303064e0c940128841044e004429084690cc613dc3ed8305098e0e1c1c180070012003c09c813d091618e404a841500ea025c35d8763007e19542ba87bd0f0a2f8c29684fd088e1a1c34186a70c0a1864229843307aa0f0a003c34b06160c0c19383251082089c1168a11060a14841c3866307061d740f78007007e19542ba87bd0f0a2f8c27e86870d061a9c30c861b04d100fe1938325010500960088001064a0c9c185834b007e009402bc09b0caa0c0c1168305025e) (q (ReplayFast.packedGroup 6 0x13e00480410006012e42688a6808f000c02580470caa002402080010fca227c45481a10c8a1a2c1c8888b01a6190439e83530bb211744518a190bee195c2b6861c8097011c02085730006020a023c6050012011c31486910cba10c2023c0410491002602080090caa02ac0238003017d011e02080090caa02ac053850f00a615cc07040098082029c0048663008211e4234850f009618ac1538b9b0d2612645788187009e19fc143809504a2155c2b882d100061f8c44b88911116229445088950b76011a025c0090082032c45340098012012a057c48707a61232025c041014d00260208469022a1a5c28785730e2629942fd80e1030e092402580950c562e6c24c846507a214ec2cd81e501520b441fa87fd021e10ac00483c480ff15ec01c865680830b64020406b93be1bca02ac06100020ea42bf865716261edc3df87b50f7a133c3a189df0dfe0e442db819d0eb21aac3a58761073e11541ef405381ae1a5c38985fb0a1e15cc025810d0c8221740d3807900a90106317863500d6014c317863500fe143c02086390c5e18d423c8001015e155c2b880df0546195c3df87b50e86277c1c8838f0336064c0ce80dd0c8a231206fc80f12b624844ca824d118e268c49e804780020ea42be80df0e761d3c1c8816d03f2064c02382af07c21f2c08b81aa81bf290c61e40af808218e405789b30002195c3df87b50e86277c1c8838f0336064c0ce850501bb16d40de829103e22dca057c62f01be231a020c6350c5e01ac029862f0c6a01fc00086350c5e15cc06b804080d7018403f405389f6262a020c3830d2e143c3898a650bf6014c431806b10260104008844480a717ec0298497015e0df40c781a701b9014e2fd850f0d2e11e41e8848d0096061c04a805308ca21842ba80dd06c21eda07ac463151903ae16c889e81c71cec4e98a4a804b11bc01240d78332000406b40e1891a08a424340df8c9e267206bc1b30721027604e897e80bf017c45340d3914e0e4439e8a190c86195c320889d0ada228c2fb80b9123e080c5ed40d189d61434601803306ee17a40d38a3f0c21015602a8b850af1032e000895b1242203c4d18b9f179a0e441c784c3099e064c5e38bb0817f225c3f18891114e229402f8039800200e2057c69708be143c32c40398f7e1ed43a189df0071029e03080a68157015c12440a78006227a02bc64500ad028e0018842813b194446340418a1e11e434b843f14ca1c4c1ba8040813304cc0dc80e2801f00043e287d10f9606343a18a7707220e3c594828d0322003c17b408d8c8a211203cc4db13b900e61c8838f032600e2035ca650a1e204c33f82870be60dec0d3818300aa30c45ad40618002279a02ac4e916b1014e0d389dd09b60044020c5f301ed00e60de819b1761009e31a801c8003009c10a8001135a18d40138215003900be34580ba805b1f6416981ff14e61ab401680410d0e1a04346851c805b0c0c1168305025e08ac16986bf0c02082410680950d0219bc3f940199106242400c8304804f000c0468039011a0d2c02a889d14ce227c02983870616000442688a70146222c01680611086223419180d509920c140928085114a010c3df87b50f7a1b0c37d89d30f0a08040178121028a28cc0a880ff004e0264035402d811a028c445834b0002014c1858055113a21344538a67113e22443f188970fca0e1c1c28383013a0bd41a78351005218c445080ab114a010c03e87bf0f6a1ef43dd86c30f0a1bf407f807908a200b42558013145217a458140798c2a14ac2f48262805b227c07f8a4313a60bd408a802d00f2032403d891f0ba61fbc041407b89e6178403d816504ca058c0bc80af038101e644b87e30daa224458388750aa2168c0e8891f0bc2099a016c8970fc61b5444880a700f2032405a85a30b5a098c01640b5923e2a8403d8ab105a901e654f8b0710ea03c42d1807881571a2c1a985db05661a0404781ba813b0234051888b0696000402a884d114e02743c18a190c82010c4518bed1149027604680550696014c1858385070e085444e8a67113e000442680a31116223431888a10d5a28dc1818143114e22443f18897013a029c452857b008603fc3da87bb14861bf405a80ab02ee0654293846b097e152410285b3023102d63f2834b04ea0a3c30a860f10ce111c22585b1142206c421388950f2a050448f40ab870e2a541af8451150e1cd429685b31481029e25e84f30a4e1d6c48f409d8d161a0c34084fd0b5a149c48f84bd020d023631a805480eb111c30b4055800222a416c800100d20152029c05300ea18d401cc09d007101d6029864300a9014e03a80cb042a01d4029834d06a20d3c1a58a670c6a225c3f18891113e222c0d0808d013a229c02187bf0f6a1ef43a186c313a6290c3c282590d7601f43be80a7097e2904318850911422ecc2d981230a91029e50a852702a214240ab80a7160d02361a5834d11161f94452868b17da0d4c3418681114614542f9891f011a1904453408d88ba1764046868b0fca01ba053c11f01b2271a03ccaa105a901d600088a900a60d3403c4055800222a431789a880a7014c000834b042a01d445488970fc622744468a67113e027445380a31116010c3df87430d86096432487ed014e219c1378a11152a05cc1008843146e0152051c07500ba0276000884c80eb) (ReplayFast.packedGroup 6 0xf42f98b850f061a040c58a1905422f4432b401b80120014003801f005222345c388e30e4a1a2c05d87b5097a0d7200cc8dd061a227a008c0290472050c0ed8067061a238a003c00500120c2c01d8371060a007c00d801114c2001c02240118036068400f803b06e21afc00280090616045435680190c0a0094533889f063a21f45b5858d0bc2004200dc01f000a00ec004830b06e20c1435f800f003601140168047000e000c0008655042a210c3f18897113e035407184c900be01f41c981f90f7e1ed43de8643153e0a4436189d30f0a05a404540078d1a077c60186830916001a016c6f906e20c1434586830972061400380950916031404980308037007c01d837100120c2c0168003003500b60008009001e00ec00f8019022a0c2c0028605004a11e4020831d052a28f4021402586e20c14088802c80330024185803b06e21ab400f80050d7e003c0258039004a2dac027802f0031013e25e84f3123e2d2c21781d10201009618586ad02860094345820f0d0213cc2f98906809708e418e80850049011e452831f10bd0116023804510cd011e191831d1085008601080f302ea2ecc23882c50046075c07d4021960e2d0c36986d50d8a1544557802100b101060018866807f000c452403d913e247c29384fd170900ee00f8057001d0096452831d1105007e31a800580120e0c002815d003e009416c88a8804b00241c1800502ba007c034800e803f0024193884305b2003c004832701190016004801f000a0b64012402782d2055a012c01f001e01a4007800906262fc200fc003007e0b6401d800f003e0104034837506e6079c0e7800f0c7200241858469022a012c45f87e9098e025415580710fe620342d885ab05fe011c01e8b5f085a12d42f18025018e03c408988eb03421bb43c087b5023e14b432b86410ada0f744618b6511690096234810f0f3a00941df8643004e22f2023c143036d0106004830b00960c0c116822714da04bc3568a37039e050c3f48b890f3a297c04a8077004a10ac008401f85b201040f380090616003c023801f06e60dd45938095034e0aac0ec401f808200241858099039e14840a183030d5a089c116801f00971914007404780120c2c04c81cf0286003c3228b8880830b6401dc009001e191401d403f801200ac185801b001e0dc402b403d82c602940af403b84a6232201cc909124617344414027890e0fa42464011839e28dc1818305080a089c09780650be9003e001800f0cc6011a007c00f0006011a007c00f00120a0c190884300560014185801b06e200240078321002230ac44e401b839e1f9451b83030d5a0c143ca8227045a247c0978077012a0aac2fa842508561f540a68024802300240078321114e0b8423c80090642003c453862b114200ac002828310861f941858469022a00442d0849d003622940138373088a018c01c889f098e00f40e8803b18220a5a01ec0630556203410c8127082500e624e869308c2143c0d3853a804f073c3f28a3706061ab41828795044e08b4097891f042e025200dc49d0b42073c3f282ad0d22006c1b98445024e118c03180f5040e05fc01382188023003c004832111160a0c42187e5114e00ac002830b022a225400888a50072227c349849914ca143c21f848706ea00f40874011839e1f9445384690b3a0ab4348801100361114018803f03d21e5409980b30612145405c82550bee189c05780b10182030a01fc59d0d221f9400d8445006201c415682690b9e247c28a80b90bee0f4432e84828037073c51b83030d5a1e54116891f03d226da008c8a70d220042007c009057a18bc0238327064a0c4c07e801b001e027200dc3710135003e3178009057a011c1938861062603f41928885025a204431c830b000211a408a81e701360dc41b98445118e01c4155880d04d208b417f815b02c6069c05484bd16be10b428a85e3001e167c10c812b0825003e317800f08d224f4254801b0752121c2fb859101e2158c0fa82cf17aa1ca201ec133037228dc059837302c100e600084c7034200241418321108600ac002830b022a2af43bf87890f021c9c3a186c3148608d41458039059e047c0fa8051007a0884450403d8b3228ea01cc4c7039e03c401e8795007217d201ec9d3098e1f94538803d019207ac55588a0807b28dc22287f3007316c4475402783d2307a012c05b03d200f2008c011007d002610a8009004e009410a80091252258c40a89ad0096269c01c86430cae2d8455389830b020102025c009042a26b400e86050012085431c8999042a0024012892912c619044d0864316c2260c02a804198aa2502012c009042a26ac10a80090c5e007200dc4a90601003e31781ec8013000c0208643008200243ff8947121e227400d863912f2003c03f897c801f00244878041128e1ffc320897b00c225dc400804b0c0a1a5c01285f700aa027c04b808f08ca0554499837f06e2128c2d888db054221ec0078666809701040048b2c8083000c02040478096213452e40418012010444e88a70ca2088a020c2d90c5e002404e40118fca11140da846506e60dd434b859d00de27242d4867d002201e448f4009800201040048047009e000c45288a90c6222842bd86570f7e1eec3a186fd07220e3c0c7819903420a54421889f09d602dc287868d0a7200cc33984471639)))) (q (q (ReplayFast.packedGroup 6 0x222c44d800100f5004e044856d006e229c31f88ab0c82190c32280111116006c44a8085052e124428a8035008600e448f80130f2a2cfc0778060803700dc453858100362292044c0370cae229a043c62f000600da02ec03700b90206000881c80ff0b7c445407d86e60c0a01bc2ed111e301c00082f11039007601b801c80f70b7c40e40798c7622a2039c257118d01060398b5d05b20102039c8850c5e0102037c1810975019e5f087b480c718ec42a403785b218bc01b406187e610841f8405180a209c2029c327156d014631789710c8a0b6445d404f80c60862018c03101c9011631788ff0067191416c88ae806301fc4ad864100fe256c045894300f2257c048894f0066255c03e857b0f561e14028804f00de02341d48031125900ce03f895b00e602444a78033125a022c4a183a900a201ec033806100420112028c07f00a6256a022c04500ca02e45c2805080f700b4048894f008a01fc4ad808b128610e421b863f0066258c49680210afe0ea40f08a7c80cf01e44af808b128610ec21b84c7153100c60188067090501ce31f89628067009c03f895b07fe0ff41fb8089010e020431f864312c601cc018803280a7190c4a34045811e24b403f895b00f2257c0458943087610dc001863f112e258c02984c71782011434c89570c7216ec4a7404580a601fc4ad864107fe0204044808707ee0ff43218073006218fc4b18079008a01d2029c07f12b619041ff80810112021c1fb83fd0c8601cc0188645116e18fc4b1808b1286019c0378053020a01ea047c07f12b6022c4a18003112e023c31f864512c622dc02988ef00020b6c4154091800618e444b408f8116250c03c895f009e1e044e984c70006225c1ff83fd07ee02240438081136a024203fc00300fd022e001808a811b01e44af85bb148a01f603c895f087a10dc2dd857b0c1901be1ff83fd07ee022404380810c7e190c03e896280bf018402f806e811718ec44b408580622d5a041c01f016201ba03fc62f112d01f6032807280f723bc000882a80f318d4001889680ef0c744fb40758a421a9a00fc537003d01be299801e80db135c00f4069891e007a033c497003d0196287801e80c3116400f405f89c6007a02dc697003d0166272801e80ab06d400f40538d36007a028c017002a003439b404f898e2dd2026c2ab053a012a00fc003113e18bc4c584fb000603aa009c01f0025012e00f8094809300043c380030c761e5200dc2250035011e074801a808b05f400d4043817a006a01ecc55003500ee566801a8073296400d4035904e006a019caf5003500c61e6801a805f080c00d402d8b22006a014c5950035009e2c7801a804b155c30040238ac6006a010c5f70035007e010801f0c5e204200fc645003e008600187e4803f0b643f4401b8036000c451401b83522cdc16b88fb05b620dc000863b12d9001e00380ac8033003c47f401387760edc2c24011800601b2007c62f0011002e31d881c8013000c4474007864e13343db800904720c9c00387ed04de13340d08657041600d43e887cf087605dc3618785168614b4050860b1379002619380070fda09bc266863f0342002414986430c8a082c01a87c50fa210ec0bb818d0d861bec5a1836f152a1de428484b105f608ec0a44009960a219c322813a800f1cec4ef820a800b00140008003180d001612d8001800a0854000801c800b0b64002821500022ae2002c215032e00060048383000e000400f804d009100060038005001e002401d801f0002068400c838b00520c2c34684eb03be004409f86730b62002c186807d0fca247c32b87a501a1002e1c5818f170e2394392850d0f7601d429c4001800e002400f802900760014007830b00020e0c00d802500420c3403e87e3112e224444f86570f7e1d0c1c981f9052218c445080230192002c00984f309c2247a005c02100120c3403e87e3112e224444f802301b2033400086570f7e1d0c1c9829105161ef43c280ff03f21ed452186c300520b2c32a830b08d204542d185d30bea009c08f800b097e28542938501138d002e44f8891112e1f8c35589cf0d8a070c02c800b07aa2ecc25484fd09fe042c44e402781fe00b425f852709fe009a016c0ff145205a40ba846b074214aa009c89f0cae0a2c31888a10f6a290c3f281150062101c01980130b6230f401640138bea00e40ff8377005e05ec0888135097211e4009840f0502298a01cc1cb00e20252019c51905d100c6018891f06ee02d403d40238002195c3df874307260a443de878501fe07e43da8a4313a61b0c583803303fa16cc61e80228067195c3da89d3160e1ef43c28bb3004500c648f85e118a100be0ff837705a900b632b87bd0f0a1eec37e87b514861ecc0c68891112e1f8c11c85b10ba6247c2558023019a03642a4854b08d60774293852d038e181c18d817105f9008e32b87b51486274c3df86c30f66063454f812108e2008c02c89c70d8e03cc1978551038e0a22010c0010fd6223446788d5170e237406d8725153e1efc3da87bd0e86283c36189d314861e141c981f901ce0a44318802111bd0096014830b0d1a13ac0ef813f0ce616c411b830d00fa1f9448f86570a1a300c3dd803306ee1bf42f481a7147e183200dc009000a001c00f80110052003c00d830d0fca229434585db017612f427984e1123e) (q (ReplayFast.packedGroup 5 0x1c2bd80750c76004c3da87bd0f76277c3c286fd15ae2234027809b008a010c020801b015601c40088025112a00d401780290075006e32a83988023112c5d980a70c19002e004801b003a002c00186450021002e001800a809b18ec028404b80a2131c0a74033800600cc447403d8c8a190c32088af007a23d201ac6570f161ed2006c00d003f0b74172806e803b022431782e71075003600f86330019004631d807e801b007c0018079003a004400f808f001218ec001811500261efc3a18053069600d401f805b001a227401f80a5013900d61938003002601ac3da401d803e18ec00e80090006023c009807d0f690076025800900aa000c047801f0c7600d42d885bb007e016c320801c806b016444580130f6a277c56b888d012e013c022830500c2013403140118022015401a4023804200bc01140558c8a012a008c04b003e004431d801e8097007c00180a88073000c02880010072191431a807e808f0c942e3857f16f5007e00480510002006e00f801b00a2000458d804700a1007e00f82df05ce015a023c00104250116027804a803f0b9c044401d8042011a004c0450011003603280ad00d2017c00e800d00da019c00f808300a9007604c801c80c702340518062813f006c00a40118022028402b406380c6027c3ca404b8086026c02540a1821202b2038c09700e1023e04781c50c5e19144ca409b81360282059c64505be232200ec065003902c6000801a815f021c109800111fd01be001805c801b003448d4067831201ba007c8f90752003c47f85bb0afe019c32b40ad80d2019424340ab812e0272054c63b006d029e2f484fd0039028602780a106090296326802080ab050c0df404d80aa0132030c0610099028e076804c814304bc026409f8266013200ec67f00390276340801c81370dd400e40998be60072010c0210039025e1b8801c812b021c4074093810e2482048c63300060144000881d0c8a01fa021c0430039013e027804c80fb277c6104043808601f202dc05b00390196032801c811f000c450408d82ca0132045c6350113000c01b40858006033a03dc63300a100de01b88a680bb0174445406380f6013202cc059009b028c031804d1092000440c800305ce210a026c00305ca210a024c2df1179005e41e800112e5003600b800c802b22bc45d8001103d003600a800d00921ea2020c04d0081011e0238040805708e4015407b839e0102038cb6b008101860388040809f0cec020403f807e013c4d1864505b22312027c62f007d010e11380408077074402740398c6a08f201ac01b103d009e013803a8037000c16c881c802700dc45386450026) (ReplayFast.packedGroup 3 0x4e2bd8003001e0a5431d83251692191404f400f80560da440e400b800a2404001888f0c760144007803d11d9002600680050002023c00180070c7602cc2bd85bf0095001e16f805c800b0004006808f0032021c0498095135201cc0028007015e0132003c08f001a000400c8087012602544d4807305ce0016192803700ee272c580873d0f96132c26085b70061000600380050012000403d4009800a18cc002800700720072003c085000b002c0048005000622a4000804c800b0024005800100a2000c003803f000a18ec008c645111619040168022800f0024006808f0016000402881a1000618142dd80050caa))) (q (ReplayFast.packedGroup 2 0x18d40028091000100160458001800a002401f800b0002001c322863b00a202c400a400780060042000c00101660012000c08f00020014004803f0016001c02680470c8a19040068021004e190c024400d85be22d2003c003000d002e01980048013023c0028001001a15ec004800b0006003c009863b002d) (q (ReplayFast.packedGroup 1 0x7c002805100060204447400780de000631c8000800b18dc000c0010c7e021c039864b000300141728000800b022400082dd00ad000600080850002) (ReplayFast.packedGroup 0 0x800705be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2364902 : (runProg 6 (evenMask 217) (s2364902,get4 s2364902 0) p2364902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h44 h58 h59 h64 h84 h92 h122
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2364902 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3924,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z950 84),(R u37 (R Z1888 u5 5) 37),Z2855⟩,⟨⟨(R u7 Z306 7),Z4012,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1171 71),Z2214,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z519,Z4077,Z519,Z519⟩,(R Z1494 u89 89),Z2386,Z3488⟩,⟨⟨(R u71 Z742 71),Z4145,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1605,Z2664,Z3759⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3944,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1038,(R u101 Z1932 101),Z2908⟩,⟨⟨(R u7 Z344 7),Z4028,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1212,Z2260,Z3305⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4097,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1513,Z2435,Z3568⟩,⟨⟨Z777,Z4161,Z777,Z777⟩,(R u101 (R u65 Z1692 65) 101),(R u84 Z2693 84),Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3961,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1092,(R u101 (R u71 Z1997 71) 101),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨(R u65 Z415 65),Z4044,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2332,Z3337⟩,⟨⟨(R Z651 u69 69),Z4113,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1540,Z2553,Z3618⟩,⟨Z809,Z1761,Z2767,Z3866⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3977,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1124,Z2055,(R u92 Z3097 92)⟩,⟨⟨Z467,Z4060,Z467,Z467⟩,(R u92 (R u84 Z1429 84) 92),Z2365,Z3403⟩,⟨⟨Z702,Z4129,Z702,Z702⟩,Z1581,(R (R Z2641 u113 113) u123 123),Z3689⟩,⟨(R u84 Z891 84),(R Z1842 u44 44),Z2799,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3929,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u92 (R u84 Z998 84) 92),(R u101 Z1892 101),Z2875⟩,⟨⟨(R u7 Z316 7),Z4016,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1177,(R (R Z2220 u105 105) u123 123),Z3291⟩,⟨⟨Z529,Z4084,Z529,Z529⟩,(R (R Z1498 u89 89) u125 125),Z2408,Z3505⟩,⟨⟨(R u71 Z749 71),Z4149,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1614,Z2676,Z3764⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3948,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1053,(R u101 Z1936 101),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u71 Z365 71),Z4032,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u84 Z1219 84),Z2275,Z3317⟩,⟨⟨Z609,Z4101,Z609,Z609⟩,Z1518,(R Z2459 u64 64),Z3574⟩,⟨⟨Z791,Z4165,Z791,Z791⟩,Z1726,(R u101 Z2729 101),Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3965,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1102,Z2025,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z440,Z4048,Z440,Z440⟩,(R u122 (R u92 Z1329 92) 122),Z2342,Z3353⟩,⟨⟨Z676,Z4117,Z676,Z676⟩,Z1546,(R (R Z2562 u49 49) u58 58),Z3641⟩,⟨(R (R Z833 u25 25) u49 49),Z1787,Z2773,Z3875⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4000,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1128,Z2117,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z479,Z4064,Z479,Z479⟩,(R u92 (R u84 Z1435 84) 92),Z2370,Z3427⟩,⟨⟨(R u7 Z710 7),Z4133,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1588,(R Z2645 u123 123),Z3712⟩,⟨(R u84 Z902 84),Z1846,Z2806,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3934,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u92 (R u84 Z1004 84) 92),(R u101 Z1901 101),Z2882⟩,⟨⟨(R u71 Z322 71),Z4020,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1191,Z2251,Z3295⟩,⟨⟨Z541,Z4088,Z541,Z541⟩,Z1503,Z2415,Z3534⟩,⟨⟨Z759,Z4153,Z759,Z759⟩,(R (R Z1629 u28 28) u64 64),(R u84 Z2680 84),Z3784⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3952,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1064,(R u101 Z1941 101),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u71 Z369 71),Z4036,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1223,(R u37 Z2291 37),Z3322⟩,⟨⟨Z629,Z4105,Z629,Z629⟩,Z1529,Z2464,Z3608⟩,⟨Z797,Z1730,Z2753,Z3857⟩⟩,⟨⟨⟨Z141,Z3969,Z141,Z141⟩,Z1107,Z2031,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z450,Z4052,Z450,Z450⟩,(R u92 Z1373 92),Z2348,Z3380⟩,⟨⟨Z683,Z4121,Z683,Z683⟩,Z1556,(R Z2567 u58 58),Z3654⟩,⟨Z864,Z1814,Z2786,Z3879⟩⟩,⟨⟨⟨Z287,Z4004,Z287,Z287⟩,(R u7 Z1139 7),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u122 Z3197 122)⟩,⟨⟨Z493,Z4069,Z493,Z493⟩,(R u92 (R u84 Z1440 84) 92),Z2374,Z3437⟩,⟨⟨(R u7 Z720 7),Z4137,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1592,Z2649,Z3739⟩,⟨Z909,Z1868,Z2833,Z3911⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3939,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z1019 84),(R u37 Z1909 37),Z2887⟩,⟨⟨(R u7 Z335 7),Z4024,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1203 u20 20),Z2255,Z3299⟩,⟨⟨(R Z567 u28 28),Z4093,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1507,Z2424,Z3551⟩,⟨⟨Z770,Z4157,Z770,Z770⟩,(R u92 Z1639 92),(R u84 Z2688 84),Z3820⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3956,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1076,(R u37 (R u7 Z1971 7) 37),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u1 Z389 1),Z4040,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1227 84),(R u101 Z2317 101),Z3327⟩,⟨⟨Z637,Z4109,Z637,Z637⟩,Z1533,Z2485,Z3614⟩,⟨Z802,Z1751,Z2762,Z3861⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3973,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1113,Z2051,(R u122 Z3090 122)⟩,⟨⟨Z455,Z4056,Z455,Z455⟩,(R u92 (R u84 Z1422 84) 92),Z2358,Z3386⟩,⟨⟨Z698,Z4125,Z698,Z698⟩,Z1560,(R u59 Z2599 59),Z3665⟩,⟨Z882,Z1831,Z2793,Z3896⟩⟩,⟨⟨⟨Z292,Z4008,Z292,Z292⟩,(R u71 Z1163 71),Z2170,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z499,Z4073,Z499,Z499⟩,(R (R Z1470 u25 25) u61 61),Z2380,Z3456⟩,⟨⟨(R u71 Z733 71),Z4141,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1598,Z2655,Z3754⟩,⟨(R Z940 u20 20),(R u37 Z1875 37),Z2839,Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3925,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z952 84),(R u101 Z1889 101),Z2858⟩,⟨⟨(R u7 Z311 7),Z4013,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u71 Z1172 71),(R (R Z2217 u105 105) u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z523,Z4078,Z523,Z523⟩,(R (R Z1495 u89 89) u125 125),Z2389,Z3489⟩,⟨⟨(R u71 Z745 71),Z4146,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1606,(R Z2670 u20 20),Z3760⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3945,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1046 u5 5),(R u101 Z1933 101),Z2909⟩,⟨⟨(R u71 Z361 71),Z4029,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u84 Z1213 84),Z2261,Z3307⟩,⟨⟨Z594,Z4098,Z594,Z594⟩,Z1514,(R (R Z2456 u44 44) u64 64),Z3569⟩,⟨⟨Z778,Z4162,Z778,Z778⟩,(R u101 (R u65 Z1698 65) 101),Z2700,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3962,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1098,(R u101 (R u71 Z1999 71) 101),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨(R u65 Z418 65),Z4045,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2335,Z3339⟩,⟨⟨Z652,Z4114,Z652,Z652⟩,Z1541,Z2554,Z3619⟩,⟨Z811,Z1762,Z2768,Z3868⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3978,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1125,Z2056,Z3158⟩,⟨⟨Z472,Z4061,Z472,Z472⟩,(R u92 Z1430 92),Z2366,Z3422⟩,⟨⟨Z703,Z4130,Z703,Z703⟩,Z1582,(R (R Z2642 u113 113) u123 123),Z3696⟩,⟨(R u84 Z894 84),(R Z1843 u44 44),Z2800,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3930,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z1000 84),(R u101 Z1895 101),Z2878⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4017,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1182,(R Z2221 u123 123),Z3292⟩,⟨⟨Z535,Z4085,Z535,Z535⟩,Z1500,Z2409,Z3506⟩,⟨⟨(R u71 Z751 71),Z4150,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1620,(R u84 Z2677 84),Z3776⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3949,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1054,(R u101 Z1937 101),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u71 Z366 71),Z4033,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u84 Z1220 84),Z2276,Z3318⟩,⟨⟨(R Z621 u5 5),Z4102,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1519,(R (R Z2460 u44 44) u64 64),Z3589⟩,⟨⟨Z794,Z4166,Z794,Z794⟩,Z1727,(R u101 Z2736 101),Z3831⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3966,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1103,Z2028,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z443,Z4049,Z443,Z443⟩,Z1341,Z2343,Z3359⟩,⟨⟨Z678,Z4118,Z678,Z678⟩,Z1553,(R (R Z2563 u49 49) u58 58),Z3645⟩,⟨(R u65 Z843 65),Z1791,Z2780,Z3876⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4001,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1129,Z2135,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z483,Z4066,Z483,Z483⟩,(R u92 (R u84 Z1437 84) 92),Z2371,Z3432⟩,⟨⟨(R u7 Z713 7),Z4134,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1589,(R (R Z2646 u113 113) u123 123),Z3713⟩,⟨(R u84 Z903 84),Z1852,Z2807,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3936,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 (R u84 Z1005 84) 92),(R u101 (R Z1904 u69 69) 101),(R Z2883 u64 64)⟩,⟨⟨(R u71 Z331 71),Z4021,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1196,Z2252,Z3296⟩,⟨⟨Z544,Z4089,Z544,Z544⟩,Z1504,Z2418,Z3545⟩,⟨⟨Z764,Z4154,Z764,Z764⟩,(R (R Z1631 u28 28) u64 64),(R u84 Z2682 84),Z3799⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3953,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1067,Z1957,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u71 Z370 71),Z4037,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1224,(R (R Z2299 u41 41) u61 61),Z3323⟩,⟨⟨Z631,Z4106,Z631,Z631⟩,Z1530,Z2482,Z3610⟩,⟨Z798,Z1732,Z2754,Z3858⟩⟩,⟨⟨⟨Z156,Z3970,Z156,Z156⟩,Z1108,Z2034,(R u59 Z3024 59)⟩,⟨⟨Z452,Z4053,Z452,Z452⟩,(R u92 Z1375 92),Z2351,Z3382⟩,⟨⟨Z685,Z4122,Z685,Z685⟩,Z1557,(R u122 Z2584 122),Z3658⟩,⟨Z869,Z1817,Z2788,Z3880⟩⟩,⟨⟨⟨Z288,Z4005,Z288,Z288⟩,(R u7 Z1143 7),(R (R Z2142 u41 41) u58 58),(R Z3208 u125 125)⟩,⟨⟨Z494,Z4070,Z494,Z494⟩,(R u92 Z1443 92),Z2375,Z3439⟩,⟨⟨(R u7 Z722 7),Z4138,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1594,Z2650,Z3745⟩,⟨Z915,Z1869,Z2834,Z3912⟩⟩⟩,⟨⟨⟨⟨Z35,Z3941,Z35,Z35⟩,Z1023,(R u37 Z1910 37),Z2894⟩,⟨⟨(R u7 Z339 7),Z4025,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1205 u20 20),Z2256,Z3300⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4094,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1509,Z2427,Z3563⟩,⟨⟨Z774,Z4158,Z774,Z774⟩,Z1656,Z2690,Z3821⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3957,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1079,(R u37 (R u7 Z1973 7) 37),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R u1 Z392 1),Z4041,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1228,(R (R Z2325 u105 105) u125 125),Z3328⟩,⟨⟨Z641,Z4110,Z641,Z641⟩,Z1534,Z2486,Z3615⟩,⟨Z803,Z1753,Z2764,Z3862⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3974,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1114,Z2052,(R u122 (R u92 Z3091 92) 122)⟩,⟨⟨Z456,Z4057,Z456,Z456⟩,(R u92 Z1423 92),Z2359,Z3388⟩,⟨⟨Z699,Z4126,Z699,Z699⟩,Z1562,(R Z2617 u49 49),Z3666⟩,⟨Z884,Z1834,Z2794,Z3897⟩⟩,⟨⟨⟨Z293,Z4009,Z293,Z293⟩,(R u71 Z1165 71),(R u59 Z2189 59),Z3245⟩,⟨⟨Z500,Z4074,Z500,Z500⟩,(R (R Z1472 u25 25) u61 61),Z2381,Z3458⟩,⟨⟨(R u71 Z736 71),Z4142,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1600,Z2658,Z3756⟩,⟨(R Z942 u20 20),(R u37 Z1876 37),Z2841,Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3926,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z958,(R u101 Z1890 101),Z2859⟩,⟨⟨(R u7 Z312 7),Z4014,(R u7 Z312 7),(R u7 Z312 7)⟩,(R u71 Z1174 71),(R Z2218 u105 105),(R Z3262 u123 123)⟩,⟨⟨Z525,Z4082,Z525,Z525⟩,(R (R Z1496 u89 89) u125 125),Z2404,Z3495⟩,⟨⟨(R u71 Z746 71),Z4147,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1608,Z2674,Z3762⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3946,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1050,(R u101 Z1934 101),Z2910⟩,⟨⟨(R u71 Z362 71),Z4030,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u84 Z1215 84),Z2268,Z3308⟩,⟨⟨Z599,Z4099,Z599,Z599⟩,Z1515,(R Z2457 u44 44),Z3570⟩,⟨⟨Z787,Z4163,Z787,Z787⟩,Z1712,(R u37 Z2710 37),Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3963,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1100,(R u101 (R u71 Z2000 71) 101),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨(R u65 Z424 65),Z4046,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2340,Z3351⟩,⟨⟨Z674,Z4115,Z674,Z674⟩,Z1542,Z2557,Z3620⟩,⟨(R u1 Z814 1),Z1763,Z2770,Z3873⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3979,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1126,Z2057,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z473,Z4062,Z473,Z473⟩,(R u92 (R u84 Z1431 84) 92),Z2368,Z3424⟩,⟨⟨Z704,Z4131,Z704,Z704⟩,Z1583,(R Z2643 u113 113),Z3708⟩,⟨Z897,(R Z1844 u44 44),Z2802,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3932,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u92 (R u84 Z1001 84) 92),(R u101 Z1896 101),(R Z2880 u64 64)⟩,⟨⟨(R u71 Z320 71),Z4018,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1184,(R (R Z2222 u105 105) u123 123),Z3293⟩,⟨⟨Z538,Z4086,Z538,Z538⟩,Z1501,Z2411,Z3525⟩,⟨⟨Z754,Z4151,Z754,Z754⟩,(R Z1627 u28 28),Z2678,Z3778⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3950,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1058,(R u101 Z1939 101),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u71 Z367 71),Z4034,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u84 Z1221 84),(R u37 Z2278 37),Z3319⟩,⟨⟨Z626,Z4103,Z626,Z626⟩,Z1525,(R (R Z2461 u44 44) u64 64),Z3593⟩,⟨⟨Z795,Z4167,Z795,Z795⟩,Z1728,(R u101 Z2742 101),Z3853⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3967,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1105,Z2029,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z444,Z4050,Z444,Z444⟩,(R u59 Z1360 59),Z2345,Z3372⟩,⟨⟨Z679,Z4119,Z679,Z679⟩,Z1554,(R (R Z2565 u49 49) u58 58),Z3651⟩,⟨(R u65 Z849 65),Z1799,Z2781,Z3877⟩⟩,⟨⟨⟨Z284,Z4002,Z284,Z284⟩,(R u7 Z1132 7),(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z484,Z4067,Z484,Z484⟩,(R u92 (R u84 Z1438 84) 92),Z2372,Z3433⟩,⟨⟨(R u7 Z716 7),Z4135,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1590,Z2647,Z3715⟩,⟨(R u84 Z906 84),Z1865,Z2831,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3937,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z1008 84),Z1905,(R Z2884 u64 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4022,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1197,Z2253,Z3297⟩,⟨⟨Z546,Z4090,Z546,Z546⟩,Z1505,Z2420,Z3546⟩,⟨⟨Z765,Z4155,Z765,Z765⟩,(R (R Z1632 u28 28) u64 64),(R u84 Z2683 84),Z3801⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3954,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1072 u69 69),Z1958,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z386,Z4038,Z386,Z386⟩,(R u84 Z1225 84),(R u101 Z2304 101),Z3324⟩,⟨⟨Z632,Z4107,Z632,Z632⟩,Z1531,Z2483,Z3612⟩,⟨Z799,Z1735,Z2755,Z3859⟩⟩,⟨⟨⟨Z159,Z3971,Z159,Z159⟩,Z1109,Z2035,Z3052⟩,⟨⟨Z453,Z4054,Z453,Z453⟩,(R (R Z1393 u89 89) u123 123),Z2353,Z3384⟩,⟨⟨Z687,Z4123,Z687,Z687⟩,Z1558,(R Z2590 u113 113),Z3661⟩,⟨Z871,Z1818,Z2790,Z3881⟩⟩,⟨⟨⟨Z289,Z4006,Z289,Z289⟩,(R u7 Z1149 7),(R (R Z2143 u44 44) u58 58),Z3211⟩,⟨⟨Z496,Z4071,Z496,Z496⟩,Z1447,Z2376,Z3443⟩,⟨⟨(R u7 Z723 7),Z4139,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1595,Z2652,Z3746⟩,⟨Z917,Z1870,Z2836,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3942,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1028,(R u37 Z1912 37),Z2906⟩,⟨⟨(R u7 Z340 7),Z4026,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u84 Z1209 84),Z2257,Z3301⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4095,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1511,Z2430,Z3564⟩,⟨⟨Z775,Z4159,Z775,Z775⟩,(R u37 (R u1 Z1666 1) 37),(R u84 Z2691 84),Z3823⟩⟩,⟨⟨⟨Z87,Z3958,Z87,Z87⟩,Z1083,(R u37 (R u7 Z1974 7) 37),(R u122 Z2998 122)⟩,⟨⟨(R u1 Z398 1),Z4042,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1288,Z2329,Z3331⟩,⟨⟨Z644,Z4111,Z644,Z644⟩,Z1535,Z2487,Z3616⟩,⟨Z804,Z1754,Z2765,Z3863⟩⟩,⟨⟨⟨Z180,Z3975,Z180,Z180⟩,Z1118,Z2053,(R u122 (R u92 Z3094 92) 122)⟩,⟨⟨Z459,Z4058,Z459,Z459⟩,(R u92 (R u84 Z1425 84) 92),Z2361,Z3390⟩,⟨⟨Z700,Z4127,Z700,Z700⟩,Z1563,Z2626,Z3668⟩,⟨(R Z885 u20 20),Z1837,Z2795,Z3898⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4010,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1167 71),(R (R Z2192 u41 41) u44 44),Z3257⟩,⟨⟨Z503,Z4075,Z503,Z503⟩,(R (R Z1473 u25 25) u61 61),Z2382,Z3477⟩,⟨⟨(R u71 Z739 71),Z4143,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1603,Z2659,Z3757⟩,⟨(R u84 Z947 84),(R u37 Z1879 37),Z2843,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3927,(R u65 Z19 65),(R u65 Z19 65)⟩,Z969,(R u101 Z1891 101),Z2869⟩,⟨⟨(R u7 Z315 7),Z4015,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1175 71),(R (R Z2219 u105 105) u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z526,Z4083,Z526,Z526⟩,(R Z1497 u125 125),Z2407,Z3501⟩,⟨⟨(R u71 Z748 71),Z4148,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1609,Z2675,Z3763⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3947,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1051,(R u101 Z1935 101),Z2911⟩,⟨⟨(R u71 Z364 71),Z4031,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1217,Z2269,Z3316⟩,⟨⟨Z602,Z4100,Z602,Z602⟩,Z1516,(R (R Z2458 u44 44) u64 64),Z3572⟩,⟨⟨Z788,Z4164,Z788,Z788⟩,Z1724,(R (R Z2722 u49 49) u61 61),Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3964,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1101,Z2011,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4047,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R (R Z1314 u28 28) u58 58),Z2341,Z3352⟩,⟨⟨Z675,Z4116,Z675,Z675⟩,Z1545,Z2560,Z3635⟩,⟨(R u1 Z817 1),Z1765,Z2771,Z3874⟩⟩,⟨⟨⟨Z189,Z3999,Z189,Z189⟩,Z1127,Z2059,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z477,Z4063,Z477,Z477⟩,(R u92 (R u84 Z1434 84) 92),Z2369,Z3425⟩,⟨⟨(R u7 Z707 7),Z4132,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1586,(R (R Z2644 u113 113) u123 123),Z3710⟩,⟨(R u84 Z901 84),Z1845,Z2804,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3933,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z1003 84),(R u101 Z1898 101),(R Z2881 u64 64)⟩,⟨⟨(R u71 Z321 71),Z4019,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1186,Z2250,Z3294⟩,⟨⟨Z540,Z4087,Z540,Z540⟩,Z1502,Z2414,Z3531⟩,⟨⟨Z758,Z4152,Z758,Z758⟩,(R (R Z1628 u28 28) u64 64),Z2679,Z3780⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3951,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1060,(R u101 Z1940 101),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u71 Z368 71),Z4035,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1222,(R u37 Z2285 37),Z3321⟩,⟨⟨Z628,Z4104,Z628,Z628⟩,Z1528,Z2463,Z3604⟩,⟨Z796,Z1729,(R (R Z2748 u113 113) u125 125),Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3968,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1106,Z2030,(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z446,Z4051,Z446,Z446⟩,(R (R Z1362 u25 25) u28 28),Z2346,Z3373⟩,⟨⟨Z682,Z4120,Z682,Z682⟩,Z1555,(R (R Z2566 u49 49) u58 58),Z3653⟩,⟨(R (R Z859 u89 89) u113 113),Z1813,Z2783,Z3878⟩⟩,⟨⟨⟨Z285,Z4003,Z285,Z285⟩,(R u7 Z1137 7),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u122 Z3195 122)⟩,⟨⟨Z490,Z4068,Z490,Z490⟩,(R u92 Z1439 92),Z2373,Z3434⟩,⟨⟨(R u7 Z719 7),Z4136,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1591,Z2648,Z3716⟩,⟨Z907,Z1867,Z2832,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3938,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u92 (R u84 Z1014 84) 92),(R u37 Z1907 37),(R Z2885 u64 64)⟩,⟨⟨Z334,Z4023,Z334,Z334⟩,Z1202,Z2254,Z3298⟩,⟨⟨Z557,Z4091,Z557,Z557⟩,Z1506,Z2421,Z3550⟩,⟨⟨Z768,Z4156,Z768,Z768⟩,(R u92 Z1637 92),(R u84 Z2686 84),Z3806⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3955,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1075 u69 69),(R u37 (R u7 Z1962 7) 37),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z387,Z4039,Z387,Z387⟩,(R u84 Z1226 84),(R u101 Z2311 101),Z3325⟩,⟨⟨Z635,Z4108,Z635,Z635⟩,Z1532,Z2484,Z3613⟩,⟨Z800,Z1749,Z2758,Z3860⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3972,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1112,Z2050,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z454,Z4055,Z454,Z454⟩,(R u92 Z1421 92),Z2356,Z3385⟩,⟨⟨Z693,Z4124,Z693,Z693⟩,Z1559,Z2594,Z3663⟩,⟨Z873,Z1830,Z2792,Z3895⟩⟩,⟨⟨⟨Z290,Z4007,Z290,Z290⟩,(R u71 Z1161 71),(R Z2165 u105 105),(R u59 Z3230 59)⟩,⟨⟨Z497,Z4072,Z497,Z497⟩,(R (R Z1469 u25 25) u61 61),Z2378,Z3449⟩,⟨⟨(R u7 Z725 7),Z4140,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1597,Z2653,Z3753⟩,⟨(R Z938 u20 20),(R u37 Z1873 37),Z2837,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3943,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1032,(R u37 Z1913 37),Z2907⟩,⟨⟨(R u7 Z341 7),Z4027,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1210,Z2258,Z3304⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4096,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1512,Z2432,Z3566⟩,⟨⟨Z776,Z4160,Z776,Z776⟩,(R u37 (R u1 Z1672 1) 37),(R u84 Z2692 84),Z3824⟩⟩,⟨⟨⟨Z88,Z3959,Z88,Z88⟩,Z1089,(R u101 (R u71 Z1988 71) 101),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z4043,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,Z1305,Z2330,Z3333⟩,⟨⟨(R Z647 u69 69),Z4112,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1536,Z2541,Z3617⟩,⟨Z805,Z1759,Z2766,Z3864⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3976,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1123,Z2054,(R u92 Z3096 92)⟩,⟨⟨Z460,Z4059,Z460,Z460⟩,(R u92 (R u84 Z1428 84) 92),Z2362,Z3401⟩,⟨⟨Z701,Z4128,Z701,Z701⟩,Z1579,Z2639,Z3670⟩,⟨(R Z887 u20 20),(R Z1839 u44 44),Z2798,Z3901⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4011,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1169 71),Z2201,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z515,Z4076,Z515,Z515⟩,Z1487,Z2383,Z3481⟩,⟨⟨(R u71 Z740 71),Z4144,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1604,Z2661,Z3758⟩,⟨(R u84 Z948 84),(R u37 Z1880 37),Z2850,Z3923⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2364902 ok2364902)
