import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 24741763391493) (lf 106115691421857) (lf 9298240007368015970476)) (node (lf 2214731785) (lf 1400875) (lf 44535388905489) (lf 3326211)) (node (lf 47832447049751) (lf 106114751783085) (lf 14967087323) (lf 3359031)) (node (lf 8117414157133615890572) (lf 68723570860077) (lf 9445746397716005191840) (lf 3506545))) (node (node (lf 13221601413) (lf 12148121765) (lf 13758963909) (lf 1974385)) (node (lf 1812127763) (lf 1417261) (lf 1080987069898653840) (lf 3408145)) (node (lf 84628054252200188107210772) (lf 8855301943827363070096) (lf 68725718556701) (lf 3522881)) (node (lf 14966841503) (lf 139100906021045) (lf 1612349146718330950) (lf 3473791))) (node (node (lf 92919001325701) (lf 127004935774371) (lf 44535120437257) (lf 1024085)) (node (lf 46732801155093) (lf 3288719399) (lf 12617996333166656798742) (lf 3244315)) (node (lf 32437539397651) (lf 105015642742935) (lf 139103053717661) (lf 3359063)) (node (lf 53330676293649) (lf 35738356244511) (lf 16175145161) (lf 109962437656616))) (node (node (lf 9887797121270329483268) (lf 89462576903014139050622984) (lf 5436448837) (lf 7449862207)) (node (lf 99516339626117) (lf 1450033) (lf 119311441764553) (lf 3506473)) (node (lf 981886983952621714) (lf 1414164371881812010) (lf 123160269340830) (lf 3424615)) (node (lf 123708011454609) (lf 105015911309487) (lf 68726792233005) (lf 138551351017536)))) (node (node (node (lf 10872832132) (lf 99517145063587) (lf 141300197728417) (lf 62129856897071)) (node (lf 82209907429036952849055752) (lf 10994736874783114616866) (lf 62128917192777) (lf 3547567)) (node (lf 87421443301523) (lf 106114751766697) (lf 1810525) (lf 3506487)) (node (lf 2080595991) (lf 68723839311925) (lf 15906709701) (lf 3187075))) (node (node (lf 1122313) (lf 30239321546787) (lf 14295867589) (lf 13577312605488242360368)) (node (lf 84672462880915) (lf 90673421238059478307651620) (lf 119311307415701) (lf 3211543)) (node (lf 88520954929301) (lf 12617949348) (lf 123709890977949) (lf 3424585)) (node (lf 53328528793629) (lf 106115557138605) (lf 1071984270166769830) (lf 100065759117336))) (node (node (lf 110512261177481) (lf 819750800968704162) (lf 99135754527527676485861384) (lf 1892535)) (node (lf 86321931657363) (lf 91277957943850287122169894) (lf 1777753) (lf 3391773)) (node (lf 87421711769747) (lf 35737953558581) (lf 1826911) (lf 3391835)) (node (lf 106113677910169) (lf 4362592287) (lf 1925227) (lf 1409068))) (node (node (lf 112711552966797) (lf 89464347826477860678582280) (lf 5167947789) (lf 210014103650366)) (node (lf 6641530511650192507012) (lf 35737416622121) (lf 123709622493385) (lf 3309867)) (node (lf 51129505521685) (lf 104466222637226) (lf 12986944728738600517712) (lf 3228009)) (node (lf 2617548835) (lf 864796144299262110) (lf 16980484331) (lf 1638472)))) (node (node (node (lf 2483101701) (lf 12148056227) (lf 1153027620231151776) (lf 7449927727)) (node (lf 10805715081) (lf 102815948431523) (lf 12396644407632368042000) (lf 3178765)) (node (lf 118208171548823) (lf 132503030833297) (lf 51133398294557) (lf 3391803)) (node (lf 6375858207) (lf 33538661785629) (lf 15839592644) (lf 3416479))) (node (node (lf 22541666164741) (lf 56628540153895) (lf 56630687899719) (lf 132507057856689)) (node (lf 46730922074131) (lf 97318390243469) (lf 118761551593620) (lf 3326231)) (node (lf 119307280507017) (lf 103366241058964) (lf 123709890928845) (lf 3293515)) (node (lf 35736342732825) (lf 139101174472861) (lf 57731273269289) (lf 138548666662936))) (node (node (lf 900812294115631236) (lf 22542605918217) (lf 8560262142083443769480) (lf 1711436585126035516)) (node (lf 117108525670547) (lf 16040468655) (lf 53332287348809) (lf 3326241)) (node (lf 120407060603027) (lf 35737953558553) (lf 6510338079) (lf 3375457)) (node (lf 106113677893785) (lf 4228341791) (lf 16040943787) (lf 1474612))) (node (node (lf 148437157003280) (lf 97318121824393) (lf 14832738501) (lf 141304224555201)) (node (lf 7822230220957885309060) (lf 62125695672361) (lf 1008925627905638600) (lf 3522861)) (node (lf 85837127663781805736280084) (lf 1548349) (lf 12986944727638820388896) (lf 3285391)) (node (lf 11476967587) (lf 35738356260913) (lf 16175177933) (lf 1753174)))) (node (node (node (lf 2483200005) (lf 99517145063557) (lf 46734412161093) (lf 132507192058031)) (node (lf 14027202705) (lf 129205167022243) (lf 132505178546321) (lf 3244303)) (node (lf 963857191877664914) (lf 132504104607889) (lf 68725987057741) (lf 3408193)) (node (lf 14966595743) (lf 106115557187741) (lf 129757942939812) (lf 3359103))) (node (node (lf 40133852274697) (lf 10847144907794660253730) (lf 14362935495) (lf 8892402629997261095088)) (node (lf 29139004497941) (lf 8707709976289488486564) (lf 52232775720983) (lf 3473689)) (node (lf 972865490711134344) (lf 1396149973103861782) (lf 123709890863261) (lf 3211601)) (node (lf 53330676293661) (lf 139100905906333) (lf 15638257865) (lf 123155772080156))) (node (node (lf 24740957921293) (lf 57727112241161) (lf 1925325) (lf 140754468831420)) (node (lf 117108525703317) (lf 12819226791) (lf 53332287332377) (lf 3375401)) (node (lf 120409073901723) (lf 31339638497305) (lf 123710025195735) (lf 3490145)) (node (lf 123708011454621) (lf 106115691405487) (lf 68726792478765) (lf 109963645616186))) (node (node (lf 11678236816) (lf 1044931881915957412) (lf 14832738445) (lf 3227907)) (node (lf 30238650343447) (lf 35737416572945) (lf 1008925627771322520) (lf 3391797)) (node (lf 6936696433977169445004) (lf 68723839311931) (lf 123709890896033) (lf 3408241)) (node (lf 24741763391523) (lf 11806208975238779502624) (lf 16980484301) (lf 2064508))))) (node (node (node (node (lf 1204357) (lf 29139809902597) (lf 141300197744829) (lf 1957999)) (node (lf 3288473609) (lf 32438747504683) (lf 62128917192781) (lf 3350935)) (node (lf 10256632915856673923090) (lf 106114751783081) (lf 14832853147) (lf 3408183)) (node (lf 2214846491) (lf 68723570860061) (lf 9445746397716005126304) (lf 3539313))) (node (node (lf 11074183301) (lf 11611185285) (lf 14295834821) (lf 13577312605488510992464)) (node (lf 10134659219) (lf 26941055131685) (lf 1744981) (lf 3440913)) (node (lf 84628054252196339615170568) (lf 1482805) (lf 68725718491165) (lf 3547567)) (node (lf 8191210140627843104918) (lf 103916399599773) (lf 1612349146718330918) (lf 3506559))) (node (node (lf 110512261111941) (lf 100617059377319) (lf 99135754527527676485877828) (lf 1024053)) (node (lf 29139004465157) (lf 7449485359) (lf 1540282755446259734) (lf 3277083)) (node (lf 50031738724379) (lf 12819292327) (lf 139103053652125) (lf 3424599)) (node (lf 87046201075363972919820304) (lf 4362592315) (lf 16175145129) (lf 1376296))) (node (node (lf 95118293082253) (lf 89464347826477860678582308) (lf 6241787981) (lf 25636487262)) (node (lf 117108525670533) (lf 26941189365801) (lf 119311441764505) (lf 3522857)) (node (lf 1286173) (lf 1414164371881811994) (lf 122610177982622) (lf 3457383)) (node (lf 8264866511433774596240) (lf 105015911309471) (lf 16175177963) (lf 116561655005256)))) (node (node (node (lf 1089541) (lf 11342749859) (lf 141300197630113) (lf 7584210991)) (node (lf 9731940489) (lf 10994736881380318601250) (lf 53331750363153) (lf 3383707)) (node (lf 100615582834835) (lf 132503030833321) (lf 53332555817045) (lf 3522871)) (node (lf 4228112411) (lf 35738221912093) (lf 15906709669) (lf 3219847))) (node (node (lf 13745036271621) (lf 56627600613411) (lf 14295801989) (lf 13577312604388730732592)) (node (lf 1220629) (lf 90673421238059478307651596) (lf 121510330671253) (lf 3227927)) (node (lf 84122774184073) (lf 12617949332) (lf 139103053766869) (lf 3457353)) (node (lf 35736342749209) (lf 106115557138589) (lf 1908841) (lf 102264782405656))) (node (node (lf 110512261243017) (lf 1035923583082487970) (lf 8560262142083443769540) (lf 1761463)) (node (lf 99516071190675) (lf 11879702699) (lf 53332287348821) (lf 3473693)) (node (lf 102815008792731) (lf 31339772813353) (lf 53332690034775) (lf 3490139)) (node (lf 123705863954585) (lf 34638576148527) (lf 7449960491) (lf 100067638165556))) (node (node (lf 918820095555379332) (lf 89464347826477860678565896) (lf 100344827939109294114897932) (lf 210014103650366)) (node (lf 7822122132367603810436) (lf 62126769446959) (lf 123709622493337) (lf 3375405)) (node (lf 51129237020685) (lf 104466222637210) (lf 12986944728738600517664) (lf 3211631)) (node (lf 2885984291) (lf 864796144030826654) (lf 15906726061) (lf 117661971955796)))) (node (node (node (lf 4630585349) (lf 99517413531813) (lf 1153027620231053472) (lf 13503521126143666995246)) (node (lf 11879456905) (lf 129205167038635) (lf 12396716465226405969936) (lf 3195149)) (node (lf 100615985488019) (lf 106114751733905) (lf 53332555767885) (lf 3522875)) (node (lf 86441664369572614550798358) (lf 68723570745373) (lf 15839592612) (lf 3473789))) (node (node (lf 40133852209157) (lf 56628540137507) (lf 179226167279687) (lf 132507057660081)) (node (lf 29139004465171) (lf 130304812916909) (lf 120960574849172) (lf 3375385)) (node (lf 720660063086346376) (lf 1499191) (lf 139103322218709) (lf 3342667)) (node (lf 53328528777241) (lf 103915996946589) (lf 62129453998121) (lf 94568469331996))) (node (node (lf 900812294652502148) (lf 57727112241189) (lf 876621) (lf 141304224653533)) (node (lf 117110136283283) (lf 11745452199) (lf 53332287348761) (lf 3211559)) (node (lf 120409073885339) (lf 31339772715033) (lf 6376087639) (lf 3408225)) (node (lf 123705863938201) (lf 4228309039) (lf 130857723322538) (lf 105565330604086))) (node (node (lf 1302673) (lf 128104984289447) (lf 15906480325) (lf 141303419248833)) (node (lf 1237015) (lf 35737416605713) (lf 1008925627905638552) (lf 3522863)) (node (lf 85837127663781805736280076) (lf 35738222026805) (lf 123710025179345) (lf 3309935)) (node (lf 11476983971) (lf 96716463925156082222497824) (lf 16175177901) (lf 1835104)))) (node (node (node (lf 10000343173) (lf 12148088997) (lf 42336097181701) (lf 131957436268718)) (node (lf 7674638256168252833928) (lf 837765199746654370) (lf 132506252353681) (lf 3260687)) (node (lf 963870386419859607) (lf 8855301943827497320616) (lf 53332555702301) (lf 3440961)) (node (lf 10671579287) (lf 139101174472891) (lf 1892455) (lf 3383707))) (node (node (lf 40134926016521) (lf 10847144912193109418018) (lf 15436677319) (lf 9445818464107209818288)) (node (lf 46731190542357) (lf 8707709976289488486540) (lf 1540282755513507910) (lf 3490073)) (node (lf 972865490711117960) (lf 1396146674501730326) (lf 139103322218653) (lf 3342673)) (node (lf 35736342700049) (lf 7084401006900703232156) (lf 15638257833) (lf 1277980))) (node (node (lf 42333143965709) (lf 57728185999397) (lf 1925339) (lf 140754468700348)) (node (lf 99516071190661) (lf 16040452263) (lf 48933972287513) (lf 3408169)) (node (lf 120409073868947) (lf 35737953443865) (lf 123710025195679) (lf 3514795)) (node (lf 106113677861009) (lf 106115691405471) (lf 68727060930637) (lf 1523770))) (node (node (lf 1187857) (lf 1044928033423917192) (lf 15906480269) (lf 3252619)) (node (lf 47830836387863) (lf 62126769446953) (lf 1794139) (lf 3473717)) (node (lf 8117414157133615939732) (lf 33539064504365) (lf 123709622460577) (lf 3441009)) (node (lf 29139809902627) (lf 11806208975238511067168) (lf 16980484269) (lf 29139809902627))))) (node (node (node (node (lf 1335429) (lf 29140078338053) (lf 141300197744817) (lf 7584211051)) (node (lf 5435957257) (lf 32438613270563) (lf 53331750395921) (lf 3449251)) (node (lf 10256777031044749778962) (lf 132503030849705) (lf 14967070875) (lf 3424567)) (node (lf 4228128799) (lf 35738221977645) (lf 9445746397715736690848) (lf 3252619))) (node (node (lf 13221666949) (lf 12148056197) (lf 117111478853765) (lf 13577312605488510992432)) (node (lf 10403094675) (lf 59926672416805) (lf 12544200349672429617172) (lf 3457297)) (node (lf 84628054252200188107210760) (lf 11363464596172608667668) (lf 123709890978005) (lf 3342663)) (node (lf 1318945) (lf 139100906021037) (lf 1612345848116068390) (lf 3539327))) (node (node (lf 92919001391241) (lf 127005338443943) (lf 99135754527523827993837576) (lf 696373)) (node (lf 46731190509573) (lf 7449468971) (lf 14430036119) (lf 3326235)) (node (lf 10404368998033204142098) (lf 12819292311) (lf 8265136760400524181660) (lf 3490135)) (node (lf 106113677910173) (lf 4362592311) (lf 15638012073) (lf 98967589650476))) (node (node (lf 95118293049477) (lf 89464347790445215167578120) (lf 7315529805) (lf 25636487230)) (node (lf 117110136348821) (lf 35737416622125) (lf 123709622509721) (lf 3195179)) (node (lf 18143888236565) (lf 1414164371814563866) (lf 1843297) (lf 3506535)) (node (lf 8265006124671624773776) (lf 864796144299327662) (lf 139104396091627) (lf 117661166649416)))) (node (node (node (lf 872488965) (lf 99517413499043) (lf 869299194305052832) (lf 7449960551)) (node (lf 10805715085) (lf 96218878664867) (lf 62127843385361) (lf 3178761)) (node (lf 118207768879251) (lf 106114751766673) (lf 68725987057755) (lf 3309881)) (node (lf 6375596059) (lf 68723839311917) (lf 15637979301) (lf 3375485))) (node (node (lf 22541129293829) (lf 30239724216359) (lf 954875284611965060) (lf 132507192107217)) (node (lf 15944596496403) (lf 90673421238059478307602444) (lf 120960776315076) (lf 3277079)) (node (lf 88520954929289) (lf 12148048020) (lf 121510733455517) (lf 3195211)) (node (lf 53330676293663) (lf 139101174472885) (lf 62129454243913) (lf 109961363914776))) (node (node (lf 756688309946753156) (lf 1035927981531652258) (lf 8560226109437932765320) (lf 15436791990)) (node (lf 117108257235091) (lf 11879702695) (lf 48934106603593) (lf 3522845)) (node (lf 120407194837147) (lf 31339772813337) (lf 6510338139) (lf 3211615)) (node (lf 123708011454623) (lf 4228341815) (lf 16040960235) (lf 102266661453876))) (node (node (lf 918828891648401540) (lf 97318121824421) (lf 14027432133) (lf 141304224686305)) (node (lf 7822230220957885309074) (lf 35737416605737) (lf 119311307448473) (lf 3391789)) (node (lf 85835946946058649289785356) (lf 855787295844155546) (lf 12986944728738600452128) (lf 3244399)) (node (lf 2886000675) (lf 860289795624386718) (lf 139104127639725) (lf 123159530176596)))) (node (node (node (lf 1409392645) (lf 95119098552453) (lf 1153027620096835744) (lf 132507192090855)) (node (lf 14026940553) (lf 102816082649251) (lf 132506252353737) (lf 3162383)) (node (lf 118209782210711) (lf 132504104607913) (lf 68725987057749) (lf 3350935)) (node (lf 10805829783) (lf 106115557187765) (lf 15570862244) (lf 3506557))) (node (node (lf 40134925950981) (lf 56628540203047) (lf 179227241021511) (lf 9445818464107210014928)) (node (lf 46731190509587) (lf 130303739076749) (lf 990910679573102740) (lf 3408153)) (node (lf 972865490711134356) (lf 34638307581975) (lf 123709890928797) (lf 3457357)) (node (lf 35736342732817) (lf 139100905971885) (lf 1621357445551800392) (lf 102265050841116))) (node (node (lf 1155085) (lf 57727649128487) (lf 181426532859980) (lf 139104127525053)) (node (lf 86321931657349) (lf 12819226795) (lf 48934106505241) (lf 3227943)) (node (lf 102815008776339) (lf 35737953542185) (lf 6376054815) (lf 3440993)) (node (lf 106113677893777) (lf 4228309023) (lf 1941613) (lf 1490998))) (node (node (lf 1433745) (lf 128104447402121) (lf 13758931085) (lf 141303352131776)) (node (lf 30238247673875) (lf 62126769446957) (lf 977398781112287384) (lf 3178801)) (node (lf 85837127663781805736230924) (lf 35738222026797) (lf 141302345474265) (lf 3342703)) (node (lf 93469629776035) (lf 11806208975238779568176) (lf 139104396091597) (lf 1884262)))) (node (node (node (lf 11074084997) (lf 11342749829) (lf 46734412128261) (lf 131957436235950)) (node (lf 1204243) (lf 1053937981860438178) (lf 1008921229187940496) (lf 3293455)) (node (lf 963870386419851410) (lf 8855234388183685070992) (lf 68725987057693) (lf 3473729)) (node (lf 12819095707) (lf 103916399665325) (lf 61029942616103) (lf 3408255))) (node (node (lf 40134926082057) (lf 96218610196643) (lf 15436792007) (lf 9445818464106941382832)) (node (lf 29138736029701) (lf 8707709974640019669132) (lf 1540282755513507862) (lf 3522841)) (node (lf 1269787) (lf 11437260579666835849238) (lf 139103053717709) (lf 3391829)) (node (lf 53328528744465) (lf 1564735) (lf 132506789404841) (lf 100066832859176))) (node (node (lf 24740957888517) (lf 57728186064937) (lf 15705260236) (lf 139104060407996)) (node (lf 117108257235077) (lf 16040583343) (lf 53332287234073) (lf 3424553)) (node (lf 981871590655615122) (lf 11511025036863824265240) (lf 122610245099679) (lf 3539297)) (node (lf 123705863905425) (lf 106115691372719) (lf 68727060930605) (lf 116561118134336))) (node (node (lf 1140957193) (lf 1044931881915957384) (lf 1712209) (lf 3293443)) (node (lf 47832447000599) (lf 62125695639569) (lf 6376087579) (lf 3506485)) (node (lf 8117414157133615939724) (lf 33539064504349) (lf 9445746397716005191888) (lf 3457393)) (node (lf 29140078338083) (lf 11806208974138999439392) (lf 15906480301) (lf 29140078338083))))) (node (node (node (node (lf 1335443) (lf 95119098552483) (lf 141300197744801) (lf 7584211047)) (node (lf 5436219409) (lf 58827831877675) (lf 62127843418129) (lf 3482023)) (node (lf 10256777044239291965458) (lf 132504104607919) (lf 122060556427418) (lf 3473719)) (node (lf 6375612447) (lf 35738221977629) (lf 9445746396616225063072) (lf 3449251))) (node (node (lf 13221798021) (lf 1368103) (lf 13490495621) (lf 13577312605488510795824)) (node (lf 10403111059) (lf 90671650296583557193433100) (lf 121510599237829) (lf 3490065)) (node (lf 84628054252200188107194376) (lf 103915996881045) (lf 139103322218715) (lf 3375433)) (node (lf 35736342749213) (lf 139100906021021) (lf 13208364209916567142438) (lf 92369177608216))) (node (node (lf 110511187435657) (lf 100617059360931) (lf 99135754527527676485877768) (lf 1892567)) (node (lf 46732801187861) (lf 7449468967) (lf 999917878962077846) (lf 3375389)) (node (lf 10404369013426501148690) (lf 104465886920854) (lf 9298167940976811278492) (lf 3539287)) (node (lf 123705863954589) (lf 4362592303) (lf 132506789159081) (lf 102266124582956))) (node (node (lf 112710479093893) (lf 89464347826474012186542088) (lf 5436448781) (lf 25636356158)) (node (lf 117110136283269) (lf 62125695688749) (lf 119311441666201) (lf 3244331)) (node (lf 15944730714125) (lf 105016045559979) (lf 53332690018385) (lf 3539303)) (node (lf 1335331) (lf 864796144299327646) (lf 132507057873069) (lf 131954818023496)))) (node (node (node (lf 1409359877) (lf 11611185315) (lf 1153027620231151792) (lf 7449960495)) (node (lf 11879456909) (lf 102816082665643) (lf 62128917192721) (lf 3326217)) (node (lf 100615985504407) (lf 132504104607917) (lf 53332555816989) (lf 3359035)) (node (lf 6375596055) (lf 68723839311901) (lf 15906414757) (lf 3391869))) (node (node (lf 40133315338245) (lf 56628003282983) (lf 1630279) (lf 132507192107185)) (node (lf 29138736029715) (lf 103915728511141) (lf 120960776315028) (lf 3293463)) (node (lf 119307817394327) (lf 103366241058964) (lf 139103053766813) (lf 3244363)) (node (lf 18143888220177) (lf 139101174472877) (lf 62129454243881) (lf 1245208))) (node (node (lf 900803498022609028) (lf 1384489) (lf 8560262138234951729288) (lf 2072701)) (node (lf 99516339626131) (lf 12819243183) (lf 48934106603545) (lf 3359007)) (node (lf 102814874558611) (lf 35737953558569) (lf 6510338135) (lf 3318163)) (node (lf 88521223381137) (lf 4228341807) (lf 15906726059) (lf 105565196386356))) (node (node (lf 918828892453707908) (lf 92919941079177) (lf 14832771277) (lf 141304224686273)) (node (lf 7822230220957683957892) (lf 26941055115281) (lf 123709622395033) (lf 3457325)) (node (lf 85837127537679366701088780) (lf 103366643761306) (lf 12986944728738332016672) (lf 3260783)) (node (lf 11208532131) (lf 1581121) (lf 16980517101) (lf 1736788)))) (node (node (node (lf 4630618117) (lf 11611218085) (lf 1613893) (lf 132507192090799)) (node (lf 14027071633) (lf 129205167055019) (lf 123709085524113) (lf 3211535)) (node (lf 819742003801809042) (lf 132503030800529) (lf 53332555767837) (lf 3375425)) (node (lf 12819112095) (lf 106115557187757) (lf 15839297700) (lf 3539325))) (node (node (lf 22541666230281) (lf 10846928735012546469922) (lf 127008023060679) (lf 9445818464107210014896)) (node (lf 15944596496389) (lf 6936768500368374268044) (lf 1761367) (lf 3424537)) (node (lf 972861642219094152) (lf 1396149973103861798) (lf 139103322218701) (lf 3178833)) (node (lf 53328528777233) (lf 139100905971869) (lf 16175145191) (lf 105563585773596))) (node (node (lf 24740152582149) (lf 57728185999399) (lf 1794253) (lf 140754468831452)) (node (lf 99516339658901) (lf 16040452267) (lf 53332287332425) (lf 3309863)) (node (lf 120407194820755) (lf 35737953542169) (lf 12913153249393756520478) (lf 3473761)) (node (lf 123705863938193) (lf 106115691405495) (lf 62129722712109) (lf 105565599039546))) (node (node (lf 1433759) (lf 792726454291169416) (lf 15906611405) (lf 3195139)) (node (lf 47830433718291) (lf 62125695672337) (lf 1008925627905540248) (lf 3375413)) (node (lf 121506572230805) (lf 35738222026781) (lf 123709890961569) (lf 3375473)) (node (lf 1351717) (lf 11806208975238779568160) (lf 139104396091565) (lf 1966192)))) (node (node (node (lf 11074117765) (lf 99517413499013) (lf 117111747322053) (lf 131407344877742)) (node (lf 1812111379) (lf 1053944579064430763) (lf 1080978823225868432) (lf 3326223)) (node (lf 1253401) (lf 8855301943827497320592) (lf 51132995575837) (lf 3506497)) (node (lf 14966579351) (lf 103916399665309) (lf 61029808136231) (lf 3441023))) (node (node (lf 9740205152083120300036) (lf 100616656707747) (lf 1646665) (lf 9445818463007429755056)) (node (lf 46730922074117) (lf 8707709976289488437388) (lf 1540279456911376406) (lf 3195163)) (node (lf 32437673631771) (lf 1396149973036613654) (lf 121510330736797) (lf 3539285)) (node (lf 53330676293657) (lf 35738356244535) (lf 128108608430249) (lf 105564391079976))) (node (node (lf 42334217805837) (lf 57728185999369) (lf 1679437) (lf 1153060608667254972)) (node (lf 117110136316053) (lf 8781505959783715651750) (lf 123709622509781) (lf 3457321)) (node (lf 981886983952629915) (lf 1531963) (lf 123160269373598) (lf 3359079)) (node (lf 123708011454617) (lf 106115691372703) (lf 62129722466349) (lf 1572928))) (node (node (lf 5435957261) (lf 1044931881915941000) (lf 53331750395977) (lf 3318163)) (node (lf 47832446984211) (lf 91882494582086001678942224) (lf 1558297154291458074) (lf 3522869)) (node (lf 8117414155484147122316) (lf 33539064438813) (lf 8302034753247350751392) (lf 3482023)) (node (lf 29140078370853) (lf 106115691421873) (lf 139104127393965) (lf 29140078370853))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x246626e89188d7b1e1c35b46898d121af234bc69700e11be619286f9024d24d621885a0901b0394195468b8d1603f440649338e361c1448746878d0e1b7a498c0710e6e1e2434a492f821a02a2496c2cb053d1b763c386dc92570884197492988ea165a493c5b70b25249605d8918924712242b849218a12129248fc377123d1cbe3978454923f06c41fb491d89b206fc0904161814e058248cc1b31231246e26d8919807a049a48bc5bb0b2504b60968276922b171c31f491386ea0fd21e5c22d07960cda0b0c19b02c11aee3ad86ba9223109c2ca481b90361ada47ac5bb11e920ce0e58832921f08c419b490d8b7609e2410c3851041242e11885b104cd242629584b28e831e6c3a0490787ae0daa482c0a50a060572481c1db0626104a480c395065123fe21484ac91fb0eb432d48fb884616e42ca48f9843a10ac2ca48f7878a0fd247ac20b0b250c16182807891e7178c2c848f181ba12c2477c319060e01e2476c78b0ced020e2e6861b05ba0b5c1b44081810602041fd48eb888a021422148e9879a0ce2016c02d07c3237403c402d851e0f82005c02d00161f0a015c6070c45002e015800b0f5d239e396845487c30f841b448e591620ff2471c21b06592386148836e91bf03642a084ae91bb052c1f1836a917b0f6445e48db8a9e199a46cc3a70cb5235e12183e1068d00be1958329019e202a005c8d7001603cc01780290f76035c09b87e9112a21de32087ff076e1fe23afc8770ebd235e01787e900561ebc00580f30052234c276813711ab03643dd48d381de1f42468c20b04f522be30385a2801700b400587c2913b0ed4106832e91170884377c5fb0b251b2e10688a28d931e44364400b8056002c3d746af8bde164a006c47308e2195a005c02f0fd2171400586af001903be32287ee801b00340778645112903be191800b02c603cc014813701de001c32288ae8d5f13b421188c10416003e00480cd09610036017800d0b8a1fa2006c029001a1f44109827f06520acc2c9400d805e1fa401488d1001a09b444e400d80520034007807b010203cc35788d107de020c008827b059a0c7c3e4888b0716164c2ea85ef055a1fe437785210d0e1b2c0ba48d184fe086c3e846af80561ebc3ef802f0d5e1fa2467c23f04ed22be45787ee917b0f6c03c46af80521abc2e28309042e09fa357c6af1179231e12188ce917b00bc3f447dd847e0d1a357c5c5001600a4006800f002201ec040808301e61abc46387cf117a19143ee48c78b8a231a467c3dd068d23360e48078918f00a4079800b001a003c008807b0102020c35788c691970c0c121827c91931a1c37d48c78fa2191444a813903921fbc03c88ad06060024462c20b04fd1abe35787c88d9b1a2436648c3875a1ffa460c4230b2922fe1818078917b13b421181370b2a033445dc20b00111fb610483288d5f086c2e285930baa1abc1c982ad0dde1a1c36581750a4214743f646af910e171410d827f059a1abc18f87f90fc30eb419446af862a17bc3f0467f8cfe1aba342c6850ea922e635486bf8f161afa376c7910dd922de1d6832a916b032c19548b38bf61962458c3250dea1c62456c4ed115922be2768009115b033409b46e58f161b92455c4ed0846037c25848a9876a229e2fd865c914b0ea419448a3876a0ca2414c8290d9122861d4889f84420ca2445c7d111161fba44ec8870fa1226e24a8450913313bc3f948978846164244ac4ed0fdd224e1d6889184360ca2447c423111b17142c847ed91161fb43ee84ef03be04e2445c0df09da04da444c4e70fe1221e2e2821b04f52216276880490bb21741fa48838f320fe2440c3bf104521fe331887d90ae1d4243dc54f097921e640e86d890a32144359470b8e1612f4344874690ef1e6c3bb4875879a199a380c1210e021e6c359487380e2115434b878b0e5921c6380868b0e2e0fda437c535095d21b62a0865a90d714cc2574821878a20841fa48698e3e1d663ad87588f1f14740d986510ad61e3c3c8875290cf19443bcc8270ef12196312866310c7215c3bb486181a60caa42fc60707f221763cc866490770fec3ccc83b0f3121262a787218e42212433347618f0e1d8242dc6890e15216628b81b90ad5215e3cd879890ab0ca419580d31015214e3b087870f3d045e0cd80a7022d21462a7884f8d161d0425e484d8a9e15aa425c1b107f9212634487a4908f150432e48438a9e210a422c351078a210e07e8667067221063cf87058f0e1c1241fc79f107b1e1c3a1483b8f361c5a37fc6890dfd1be637c87910d6920e606684ae906f036c41ac5950b2611cc216483383ba01e2346c071007e1a543c4868c90630394197469f8e4a1a0e03886830d3d20be28e856a8f5b01143d6482d83e60932415c5f30442164a414c7910e31209e3c8878e904b1e6c3af4823869e0bb411883f310430cdc40fc717103b1e6c380481b8f0e1c6a40cc17502e201740a0813f102f000403886770f161a5a33dc0010cf319ec33c48158d121c8239ec7910e79204e00084550cf21e1439748118a66195a407c3ad0cb1203638083388deb1e4437c41d78d2a1e2437a41c783ae071c03c480b8412086400448098462168a403c4830a3615c2402c4230959200e3ed87c90fee0dd41df880185ea0fd23ffc3290656032c06d87fd841200223fdc3490fa1) (ReplayFast.packedGroup 6 0x49a4ebc5ff08b927561bb89d383720fda285c50b0ad5274623184610949273e33b86d291db23b408348a9831e22a20c2c185030e199a4e6c5511151272e1e7860b0cc903e607c87c293931e8435385a0938f0f0c4c640f981f21fe24c8c3df11dd25760d9851709122642358c5b312b903e607c86b111a51bee36786fa938b181c33148a987a2199a358c6b1115226e648e87f6936f10844ad491d8bde195a454c6b10fb61ebc3ea865b075a196c1b889b90fbd1ac63ea86b10fbe0eb4338866f0fe61fdc454891c924b10842dc8590923b1f24178865d0baa192c32487f10fea153c432c5af0c0e2192454c3ad113d1ac63ed87af0fde22a43fb866d0fe627143e489b70e2e1c6438d871f10ae1b2435e875913521ac43dd83b70bde1972358c37509b206fc1ad80bb0a2e249448e898502e205d42b8813f0282017c24981070d621cea4e2c3b5138717dc32e48a991521f524e0c607131a26ee431862491531ebc3ed88a913761f224dcc35b05f626e24dfc5e90cb926f614082aa93770d6c17d8375137319244cc87f4936f0d6c4dac3c3122526ce1e1891e93630ef44c649af83fe23924d6c3c7079219f24d5c71710ae26a61e188da934f028c08c47b9837e06c43dc49a58e821aca4d1c73d094926464c88628907720ec4c649a1800e0014075499f876206024cec663133720fc25d49998786265e1fa89958f3226324c9c48b08fe26224c8c7810eb215c24c6c6070cc903e607c87f88ef71ca43bd47a787560caa07cc7db01f20f343ef87a71319263e0ce81a10a0d263647e88d2931717e422e47a78f5e1f7c33887f30cde1e9c3fb49898a9a15444394985806e06f409347a786a61e9c3d2885b1309261e01e85b304d51e9e33386650a9e181c4c047918cba1e2e2fd87c88f0b0d4c0938121006e232221bc2ef00b20ab21dfc22d0c160cdc420866481f31fbc32287db077e1ebc3f787f90f4e1f444c387c906ea244c38b871b103a215c35e893b121e1fc43fa80f90f161eec0d880bb0f0a1e44090843701e61f1c26340f9876e03e24c3c7f90fa2261c36583b50656038607080cf00111d3610683288e63033c1954557890621ca27ec0010dd20a2207cc3bf12261c5c42b870f103a1c741df877f121e24ec47486650cce03d407c816305da0dd44c48361027a13f4143817d028a015436186bf0e621a6c3a68613006e06ec34e848f0aad2626176837507ea0d8c388871892270bb448949418366145c26c894112491e261e683530f1223a24c3c7a70f5e1f6c3dd83bf123e1c5c40e89859276260e487898191ce1fc24bfc2870e5925f607e89768f170d4c26487b305da1f6c3dd83bf017606c43c583f492f70a0c40b49798e121bcc25f494189121af44a0497782461acc40e88e892eb0bc4315495f8c5624be36e877a910308a40fc82668f0b0bb40d883fd0e2e215c40e84cf09b60efc44087e90fe21fd421b87c70f0a131a3e3c5490ccd1e9e1a783510f4d1ece3e387b306ea1ed2473c6470fe91f1e1bb838b0f8d208614283608fb30a0c1b047918f220efc3e387d905da00f41fe879b9036049a3c8c3f70f171c5c38d881d0d7a04840938031006e1e263bf88c904520cda3c3c05909161a623c2c0f311d11dfe1168336814f066c053811c8efb0a44103823f03e91dc6066810b0e9204cc46b876f808a01e23b4c14f06d51d8e0ad85590a0d1d6e263864708751d3e066892e8e97054c4af447388ee11cc25947458e8a0daa3a4c10902aa02a23a2c15b00111cd6010806a8e2b0d24410402d874600b2340c7150d011b4638a86d08d8b1c5436246b18e2a1ac2347c7150d1d11563a7845480e31d3c03840018e9e0002398c7710edd1cae3c287688dab1e1436a46ab8f0a1aaa391c78b11cd19de3c586768d271e2c34946958f121a52164c72305911b8e39186e28de31c8c37847298f0e1ca2351c7910d451c463c8871089ff1d6c27f46998eb61a62379c75b0e8911ae3bf846a8d3b1dfc34e46cf8efe1df2353c77f0ec51a963bf872a83271e6c0c944ff8e9613fa351c74909fd11ae39a846a88ab1cc422a42c98de60b220c9c6cf0325022635180888d431a84044469d8d4a022234cc6a7011101c634e80708d2b1a54038467d8d3201c2000c67d00011a06340800090330dfc40c492589ae2492440c375110125ce267897292bf0f5c4af48878096221a416c2d3105924160bb890492e703f425e469b8d3601c2476c00111da1aa233bc677000125c638887910f3925be11882668e271c8c389470f8f361c3a360c29106d119e608480a887cf051400086790d810f961f3807707c91cb622a86130e5a1e2c3b5496d85260da24b5c5f30b3125a62aa855310e5259e03a807307d91a6e3b8869a92cb0ef41b44963850e0d824b0c0f309790f761ef83dd00f122fe18988be92bf0e641b5495d891218aa4adc5c10b21256610e859292af053c0bd454b8a9612ea4aac063039e06024a9c0fd0245254607e81b3097a1d0e2b586858d0a1d0a4a7c5f50cad253623c806a8e671ccc22a494b873a0cba4a4c12510360ff24a3c5d50cb92516295850692870d1c137832c92831d542b8493f86a20efc1f9893d903e24ea464c0f901ea205a36fc8c90dbd24ee07e833886030c34180807883af075c0384939836615c235bc6b70f0e1d5449bc4dd1245)) (q (ReplayFast.packedGroup 6 0x2c460bd817f011a01b2587c3cd066d23861d1815311c12c361108a8696170a641b74b0984220cba583c1bd006e04921ecc3d9052e0da24f0c5970b2611c44f04b058bc6164a581c15306d52c062e78368956f179432c495781960e7c0e98956820f1a6c35681068e431c844ee4a598a3a06e42a784d114d9080e06b8ab683f7080c0fd867a8bcf0a4c2f386150ba5276e0a9850692bb011409942fd85fa2572190c35513b50c6e18d8075064125762d98a5889b7136c4ae495189b22542380c34d0e0100461ab801094430d3c51040f9849e03e23c3c1b70f0d2ae62e28ab893cf0d6c4f34ac58b8a2b1255ec5c5157926de2f889b695bb2b743e14a818bde2a024ebc5ed13ad1d2606687488e6b11d439a424b83e6092a57fc3ad14452bf62d782fb04c51406280856295f703cc01480ab026d086606d821906592be609a80918122014257bc29306dd2bd621184b095e717b432c4aef81fa134c513487190e20cda574c81b02412b9e0ce89048df71bec315411d80e6011408e8138955710c426a812113ca1aca425c35b109511b6236849e853b0f641b781f1053921fe26887458c961fc2279c15b000e000c22d874515560dba250c43113c911363e88ad715ba1f0c2b28621023e2b9c57487f109a62bbc2e286490fea10f430389c50f461bcc3ac8af5041608740048af709420124227844d09e611f443f856f0a1206cc259896181a21eea250c3570fbe192421e85c50fe2134c2b283dd111a2bcc250844d04de25841a34af78846234a57ac5c51182234a579c5f915e3190c3fc4aef8fe21fa4576cad515d719243fa4ae98c962b5a550c31315412b9e54e8ad695cb17ec15f4ae381c60022311c6230cd12b864a3862495bf10ac2cb4add86b21f42465c8cb04860c0c56e801d04f12b7603a804f11952a5654a804f04f52b6e3ac8a4c95b310ac2564ad78fa20d343ea4ad58b5a181c5194ad381ca238a078c43101e12b463a084ba959f105c2ca4acd891615ba565c3a3029e05fa564c0e706592b1e2548594804b00942164ac58086109c2264ac380c605f2560c47d0052113255fc3c70c22199255ec043043a09fa535ca6b0ea12aee1e688da9573086c4604ab7873e0caa55ac3a10fb626a41e1888295670e841b546af84361aba558c3cd13192abe2578aad81a60022555c2d505392aa62e7829c954f03f41e6833f1082236a552c5cd0c3d254628b8950867f0f3419f4aa38a122012550c04904fd2a7e1d083ad0fb60f0c3ef4a9d8c96153c3f84a9b837e0d6c5464a9981b213b425a40bd817a00cc0934a9789be21aa3dfc135003604e23dec7d30f7e0d243de47d386aa0d2c3e94a9584f2024c13d4a9386ae0fda548c2fb06aa0fd2519c43109a2153c5194a8f84921924125498b8bd2262a2fac5f50bca1172546c03d09ba049a545c2d505b207d2494c47b12512a261bf8362950f0ecc4184a858a1e15342b54569891215a2456c10b11592a0e0878138950316dc2c84a7f8b6e20aa53ec5430bea197253cc1d514f129ee18a8278821304240994a79838a01e253bc1bf07f929d6306887294e71e644ee4817845a08a440b4a71902a1d1a537c85b127529b6333887d0ad526ee4dd86648ef702c405f8676889318ac3bd844890df03944374a6b8c0e215c4fe4a6990ae2632533ca570ad128b62a98607145929961e488728c17182c302887294c70fdc40d812494c3006c011827a94bf12242d6802a94bb06cc4174a5b83ee287252cc03b091a29643bd862890a7181c1e3822f131a214c2d34a598b5a10c42234a578d0a12ea52ac0df04420cb2529c21f001129463cf8666949f0e341fa4a4d891215ba380c7010671292e434856e9147084c4514a3d947a1642524c3c5066d291e1e382eb07f5291606b832a948714ac2574a418ec21e7c3314557891e155a51fc0b9123128f6013842c94771d7c3144a3990d20fea51bc4890b6618a251ac48909ae15c23afc75f0b4128ce2d0876501e31bcc25d40ed81da000c07846df8dbe261a518c2fb11ed28be2f78590945b10c44ce4a2b84220ca2514c2111181289e0d98120944b0f144c64a0588622812511c5ef0cb128864878a1f903e0fea4f7c34f078a27ba352c6a50ead28761ad82fb130d286e10782230011286607985490eb5285e259858f0cb928562e186ae942713b42584a118b1a12ca18bc1ad07ed004605e88e507fa00443cd4305862e0c12507c3c506711a7e30385a08d272094457418b82e205d40c580610d261a5a219c5a30b4208bc34f8432941b03642574a0b8d4e1c1a504c031016e049a503c29903e903ee07d80f7102d28162d88231069e16943b3885b121d280e06f894a94030eac3da462390c6188a3bcc7790c4927fe35e875493fb153c33149fb86a627d24b5c22112d5246e1ad80bb0362246a4bcc979067527e6379870890ff21fc2b449f78766033c197484b85f6212a4fac3cd108527ce420893a93e30f344f7c90f108226321e0c6170c75060e1e0818307ed1dae3b586128307060c1b149ed85d20f1c1fa49eb8a9215fa4f4c3cd0cc9183e307866493cf0be40dd83fc93cb1d0425f4991882a264420849e383f208a413149e18b8210b24efc43f085907a613581e904d108ee11d8268926302c44094491926212424eec1bf07ed276e1e182fb06e60fd24ecc037035e) (ReplayFast.packedGroup 6 0x80c1b8839d0f761f240dc851d062e21fc3f4856d0ca217542ee8b3d0fed15b63c6879510ae1d644e2856d0fee11f421185c108950c5e28e854f105e1d443a9874110ae209c25d89c50ca210c43fb85d5167a1fa2016c64b0fe2153c3e18b6b163a2cc43e887bb06aa00b40dc831710ee1fa438b8857138a1fdc5cac423170f17bc4ad4b6b970e2dac3f787db0c961fc42a784cb13521e8c3ac88590f76035c5944b8796da2dac4698b77074228aa5bfc3a106512dae5b58b6d96e61fba5b5c0ef0f861f44591864b06561eec3f881b911052da62a78a6c96cf15041dc865c8f9b1f6c1e18b6702c61f3438b885713521d125b3c7ef0c9e2cb425743e38fa202ac4d787c905220e94360836f07c624145c9431789a20c5a59ec5c1112d21de3278877167a2daa598c3a716d129961b8838b0cb619745bf87c48a1715342854877870a2e1a34fc5ad0d3d20f61f087da839f1fcc0e787de8f3319043f741cf839e1e64324883d0096171410d87e516ee0cb241ec7f509921fa443b87bb0372192c3f884f10a9e10c406f84bb06561d0441e87510f3e20bc46d899d953e1fe243bc8770fde235e06f88e2839f1f7c32484c916521f443fa87ef112a138c3f487f10862153c0e780f3098220f43cf89a90fb622e43dd8b3115e122e6218854f098220f43cf87410ea206e454281b708c627f43338abf0c1a29920e7caf10fde138c3f8854f0c921fd444a87e9086213240e787bb037212ec4ce8741107a183430887510f3e2a140db846314ca199a1f0c54f08622e5218bc54f0862266c2a78431097606e42a787470e8220543a883f7062e2a140db8463078e21cc30689fc839f153c3cc84c90666047c0b181cf0fb60f0c4d483730f4a1e8c38986f306c613042a580a10312051445c8102839f03640e788d7074e0f820e7c045039e04ca594c4a311a5295e3328abf0c1a26223ccc7df0fe61f0c3cc864909922ca45b68b670a9e1fd43fc88950fde1fa406f843106562e5c3dd81b914ae20ba5cbc54f073e1f6c5cac99b13512d9e5948b6696db2c8c5b387ef0f76037c0dc888306552d9e3f884e30fdd2ca65b9879916461eec0dc8745110629c6195832904222dda3ccc7df0fe61f44578879906aa1f0a3ccc7c30c922d9c32287bb070e06e444a84c90fea1fbc3f484e30fe2153c2188a7116da1f6c4d48799165129c62a7838703720bb453883fc96db193c3e483a516d92d9e0168b670c8a1fc45ca87db078626a43d288150e262ca41b181a5027a22540b1864f09e22cb418880d902f52e5644a8b31874e2da4278424b85a6092a016c02d0cea2cc25c9c65d0cb617bc33a4b9196fe196a5c7c5ef0b82164a5c6c5fb0b2d1f360dc89d507ee1ed63da87cc971714bc0bd4b89870a0bb41fa4b8785da0ff25c2c22500112b360b28362836f06dc566467d834e06d433e4b83874a229a18bc3c9062d2df62388b7c9703196c32e8b7f8bee19d2033c067030106b60d6856a96fb2a042f7842d004e249a5bdcb1d0ff1220e1b88a9f076a0e843e487db05da220c4d44b79803a01425bbc0cb01b600225bac3b716e719043fc4b7187862dbe4d589d496db2dac38f87590ad6293428489c296d71f243fc83f707fa0ef417d896d1676270a5b4c54110da19d446e865d0ac2276c2fa4b6789c6234a4d7c2ed135d2d863f6832b16c20ca25b2c14f01512d8e1d788b28bd717ac2cb48f1885623c25b0c02300112d7e2ef805f0559088e21582230b2d23360ed88cc96bb17c42f1845c96b7150c3dd4b59821a04da45dc21d11751bbe10b86ee96af138c46f476f826a04ec088876e96ab0e9432c40d581aa032400448d1813218da3f5c53108b91f9611f88d08fc71f8c26584d70fc91f8e3f584d10fc5011e02381cf02752cc61b8838511661f22188c3a707721f6c4da87c8805b0dc41c3838506e61eec3e487db0bee00b4188806305760a4c2a18b3095c7034457147b596aa0e1c1b987b496ab1f5c1be87b696a717a42cb42b786ca0a0415b4b518b2a2d3e214845c969b131c3f84b4b8a56262a5a4c52d0a7e11725a3c65b162614ac22e4425884a12d25a2c64f070e2cb459841ef83de09225a1c2f514ed2d060a18872967f0ee44594a4b837e292c1fb4b3d874a1f2256dcadb0df92cee295853d08b92ce604a809904f92cde16b861a966b13844024b33884e0022598c371070a1e42597c6470fe12cb63f787bb0a821fe2231c56b08c615ba4e1c7f90f92270c3fb4b2987862ca2595c37107120e1c3fc886d0f752ca61b983f694df29bc3a3470b8a9e1c2a593c39b0cb11a36009868c90030e1440045db8bb6148c328429d853a0daa592c1d108192c8e1db8a4483e707cc1244b218436285258fc1ff0649274e1c389d2963b0e841954b1b8442252a3d3c0e50f4d29c653884ba9633037c1964a498692292253dc5c3043629ea58bc0f50675238638887028a87150c297845c90bb14bc4ed47d38a8617e432e47cf869221723e5c34b0fa917f63e987cf069e1f2a16ec3a311c20a4416e85fc85a30b4430d42dd87460b743604b158ff22a2e32187d08bfb083c2fe82bc92bf261c244895e8bfb17ac2fe42dd852223841d1806900c6117445e836f033a00b41f58a8b05ba0ad42e945fd8bfa1172431c98d10c600aa472c0b90362239242ec3c510b92c4e32c84770cb5))) (q (q (ReplayFast.packedGroup 6 0x1a822abc54f0fe215442a685490cd20fe438f87590ae2264c2ab87e90fee012c2e3827a8cd30b8417a827704f20b7c3fb8045009601e42de89c28383181c33441ad8aa206b2043c1c107f6021c2b844e78fde1f7c07780c909ce1f441da87fe89cf28c41e284c901921f143fd87c913aa1eec0dc851716d227543dd838b0a2e06e41e284c909ce1fa44348a1891130a1c4c9486985ea248c43483f88f8b28c41e280ef0192288427888890f921f442a789d50f76220c43487c4944328c41e280ef0192139c3e487e90fa227543dd81b90a2e220c38f8759146a286659087f693ab0edc06b873110160cc24d5c217167e285433a4959874e25624a6c0cb021a04dc025875a910706e41c583f6909316a43238438819303243f9481f8f461bcc3e645698a9e13442b440c981921f7a2fec4390b510f8e42489d282bb0da40ae836e8193032401683e3103e17f43e18b6b0faa1fe43f887d1078a236c3d2881510b60f144f287c901be243c4d587f48bfb1f0c51883c5103e0f8c06485fd005a2dac3f887d111be1eec5b787db11be1eec0dc8883005a0f1442487bb16d62e841fd87c905c20bec5c0894d0bee1fda40fc7c3103e03241f185fd005a2dac3ea83c50ff21f4406f84b10846280c38b89e50f92088458d8a870fb627543dd4a03903a215c19c89d79432199a40fc7c3019217f41f1802d103d21c655f856b132615c240fc8df0fa2037c25788e70a561eec0dc87d5078a2dac11888710f92275c51082e1103e25361da8b3b01be280c1498a51043e0da415d8749129a0fae03a83ea90e30bb451047bd8a562d3a1f1caf10f8621c401687bd0192128c01687d5078a2d143f888db0f4a20545c483f70f9206e41f187ba90e32bc43e1802d0f7a03242fe88df0faa0f1425187bb168a06e4438823111cd109e2138598972f1c2c19c4b75932a2752599c60b0cc9207e3ed881f13a905760ce815c938710ec08884c69307270c587483f907e19a2064c0c90fbd01fe2b8807f02dd05e61188b0e81931f0c064802d16d628c41e288d30fde19043fc81790e2e1c7c40e8759130629962a787c482f306e44ea8ba107f60fdc3ed87c905f60dc458d82210bf61fdc5c980db13c103263dd87c316da00b406488d301ae28c40bc87f094b317d433a4179876e0f1446d87a5102a0cbc5b58211044208943e482ed07ea0fec0d28178819303243e14a5383820bcc1fd40c9946203244694a51913a294a51ccb1d0fb503260168b6b0fde2dd432380c90fb6035c1e287f5121e207438b891303c9032606b80c9140b20dc19749c38e0a2942064c0c9166517f63f987df0f8600b42fe8b9709c613b43dd87d5078a270c3f887e914b21fe24e1c02d172e138c27685fd0f761f545b587e9099229941e287f1140a1fd426481b9078a153c51c888310921fdc32789d517421f6c3e489c30bce2cea51cc2fb14722932532c3c503721fc42a788db14da1e94284881507ee0e1c532481f903e2c3a5cbcb970fe5222e2dc888a97430bb41c583f4972f2e5c3ef4b9f86d2032c06d8b9d83e200225cbc7c316da17f42648a31078a1fbc3dd851703722e5c5b4cb690fe12e5e2fe87bb0372234c5188b970f922e6e1da86cb8d960caa5cbc3c505da28844734b65963a1b2e3658b76816b031405a8817066d28c601687d48bfb1fcc3ef8b65005a17f43e18b6b01b213b458a87d5078a2e5c3f487f9140a236c3fa87a5102a27943e489ab963629fc3ed87f706f228c22fecb65005a2e6c3e185fd13552e6e2a08b99876e2e4a4d5cb650a822e4c5cb83a70fb626ac1884b9789c61fc25c5c7c316d71f7c1a787d496cb234c06b87ef16ea0caa599c10d16c92cc63fa8a4f8b621fa24f2c2ed149d25660a98b8a88f7060432e847b00d911e611385a882f30dc400487c906ea1f6c0a7817902f60dac1b7847905aa01b403983ea906f089410880088ffb0bb40f2c92b0f91073e07989e4805b079401688d70c9200b40e781e50c96012c3b88b310fe5073e0f2802d039e0f843fe8649106d1ff606f832d04321ff241bc1cf005a079441b864b0ca710f42e283e10ca522e626587ee906f00b40f287f30c962cc43b8c21b0b8620dc196452f95aa1fda1f0c0cb021604da0f2c7f3162a1f7c324852f0c9610f401681cf0fea1fc446988f103ca1fa4025895883cb1eec43f8ad507c222e43fb87db01e628541058009019a1dc43a48137008a07924acc4230b8a113a41ec3a70cb6196458085428a5f192c21e802d039e14bc0258b6b0fc71714329c44f0fca2cca297c1cf11be192c01687e30fea1fa43f8883d15aa0e9c29787f71726194c2e18a7d12b210b42c84b9181ba00225b5c10b019204da41ec83d0fd12cc63f887f50fee2b543f4452f874e2e4c32c852f13151f3621884d109751f1626588588f6b0e943e24795850207d21f1c3b90a822e445b3402d805a2baa18bc355070a07fc4588b88805b1fcc3ef8b6b005a1f0c3ed83c3062e037c06c87d10f76192c1aa8b6f0fe10c5e3ed83c3039e192c3f889a90f4a205418b832b065a0dc41f1856d84421f221f1c2ed07f206941128211026a042c0044317839e128c3e883550f9a2c52101c3770f6900b65b5802d01be036406e80cd0f861f443dd800906aa06e41c383e315e100b65b5859b039e192c21e87f10a9e00b43fc8a8b0656) (ReplayFast.packedGroup 6 0xfea009c7f311a6004c1db868f037e13643dd8517007e0d443ea8a9f00c32a74536403f876e1eec1da87c9153e005e28b80bb037e136401f401391a61a3c00983bd0786005c1ad87db0f8601fc559401780260f0c1de88d3002e142428b87db0f762acc41e865d02a6296200bc0170d1e06fc00983c707920f0c1e283bd11a61f543ed8ab3027a01fc3e182ed00c201ec04087bb017601f2040c369107a23740a9867500f229f414b845c80ff2c740528b6080c30da4559813d037e018403e87bb107a1da40a9867514fa17d422e865d053205dc2b3800880fb0e2c1fe882902e1018634b80ab01761dec19787bb03ce1da45c2401780260f0c00b85090a2e1f6c3e486690f75005e34781bf00260f1c1e483c3077a136446987db0f9225b45598b81027a140c2a185450f76117c58980bb0cea188445187c3002e01844ec86b50d7a1b243aa807e80c31a0c34a873b0d22124c03086a0802f02ec0df84d9153601f41f8801680c31a243668a0900c205ba03ec43f017600f454d86b90d0e29fc598826a80271a3c469801300af0d6c44887c28027015c3dd85170d1e02ec0df84d9002600fe1c588830e2e1c6438d871f10ae1b2439e86bd0eb205d425281270a1606b42b8846900b21104357860e8027015c3dd85170d1e02ec0df84d900261fdc01f87a50f3a1e8c40a86890e7a1d641fd8a47024e12940d68087146a0bec346403f80261fdc3e480570f76145c34780bb037e1364469803f0e361c7c35e8759024e142c0d6857109061994042860a807f06fc1fd82fb11461f0a009c0570f76145c34780bb037e1364310807d0f4a1e743d188150d121cf43ac83fb024e12940d68571010e004c4e88441092600fc39b82e90d2901f631080570f76145c34780bb037e136404087190e361c7c39e86bd0eb21294093850b035a15c404289d100f9020631087c900ae1eec28b868f017606fc26c88d307f602c43ae87530d121cf409384a50102105c53686650aa20b0c0eb803d0fd217044b540b18f7626cc0df8517017613642858a65035a15c404387f10162119c4e8873f0d121b34090816f0142051c32386c30fea2afc34d40b189b206fc28b857108fa021c42c83fb0f9217dc170818a80fb1104307405791a61a3c03e86750fee02c43e4805706b602fe3988b610f85015e17a81bf09b20fec38b87190e361c7c42b86ed0d7a1d642858483017e142446c865f0fb61754357837500ad02fe26c81bf0e3e1d64241850b0e2e215c0d68571091e2cca058c65b15e6150a03ec8d3005e02c202bc2ad0552015c03e8287050a24c409340b18f861a3c0df835b01621d7440a83fb05da02fc43488d2817f1a3c0df835b01621d7440a83fb0d12234c3e28a9a8163118434788d305f21c5c42b871b0d7a1ff405882ed10d102c6347835b05f21c6c26c81bf0ad6153c2b881ad11a61c5c40e88570d7a1b743fe87190e7a1bb4285862110d211943078985006e2c1c05f80b104c22604487822b11d91196233846513a20ab405583751471183e24987390e6e1c8c307869490d31fa42e0881990561f223fec1bf09b20d6c005843f007a13e409280f30cce10fc2a4854f0eb61fc217cc68f11a60be4230c50917250be60df835b07f60be417484d90c4206b42b585710d2a11f439b87fd0926118417085ef0fd2170431c86030cca1e7439e87c509491ff623e803d08fe06fc1ad83fb05f20b842f7818b06b606fc26c87a50d12049c3e2c0ab0ff9062e33286030c7216dc52b87f4802f02ec1ad86b50d7a1b2439e871b02ea12941fe83f713da279c00b846905da062a347c00b0f5d00fe26c84a50ae2049c04289d10882124c01f868f0e751abe33286af0ccd144e48e8b7d15010bfe2f682930571075e0eb82fe8907144c24185708d8f1994357c5510c1517fe2ff865c8d431d742b84669874e2e022dec54d0ccd159e11283308aaf08c457e44e78076205a160c97106c10326065832c80171fcc3ef800b0192235c3e88af10016032446b82c10fa1132e2de86ae85830b045188349078a002c06484cb0fe20f8c32784a30f762cb450644cb86920f1446f87bb13a61c5c40e8857141e03cc33385490eb6108c4028b4b11190b065188349078a193c00584a30192093c26484e309da132c3f887e90a9e2e5c08084d70f762cb446d87a50f4626ac5c9881510b61c4c37987c9074e0fd45298a4909761f6c160807108620d8436b82850471135e1a483c507c5132e32784a306e20e1c1c28b2d17021f22242c5090ad1002e3f7800b16e506e6077802d8ffe1f42005c7ef0fbe139c51880c9005a0f1459489d50ffe1eec1b883a1076a06e41f287db0f92121426584d70fe21fa402585570ace0fe438b881d0015159e17082f504fe171c3fb455790160c9c5ac400b80961fc40dc83c5023e1c3c42b8a8906c22734333814105060a142a48567129a202c2ab8227067e041435486ad0cee1a6c02e800b05e61a6438f83f88aaf191c13d87f50b8e26343fb44858a2e06e43ff8371078a29b42a4854f0fe225344058557103a12122abc80b0ffe0dc4363871707f20bcc172821900120cb40f380ab1031121628b83c5037229b42a785510a9a047c387885715120d84332814105020a0c14282870c06155c113833f020a1aa435687230cee1a6c02f841d018a002c17984851346)) (q (ReplayFast.packedGroup 6 0x1ba424382890d3a177c128843682bb031c3ea80b50fb60fc41bb805b05f60fd438b88570cca2ca43878363027a0d842e58281103a23a40508b0f077e27bc3d783ef07ca2dcc0a3816302ba1f241da82210bf6165c15e82b9011e1cd20aec71710ae199430186670a9222a407982270e321cf4127862105420c6c4c082df097220cc0d1807900f6205c4b48469083a129205ac6450f5e1f4405a838b0f922d945b94101903a1dfa05ac7d10f5e02d43e4814716e6058c1d0815c816b016c1f882c90e2e207406387d516e61f441d0802d0efe27bc3fa82fb0e321bb4364816d016a069c0b98b2f0aaa04040c94173903a062419c416d874206d402c816d01560cbc0fb8437054e1754140865d06de142409e817282db05d40b68509027a19741b785d5137902d63ea8717103a02d438b885708d20a843fa87d50e321cf440e828b0b56191c3f88481082e129433384b9067112061d085910b2a262c229c4f3106d0a2e38d86dd13c61fd438b88570e321bb41af80710dd20a2c3338b330aa62cba145c4530bbe017c14582aa88d3144428f8b3285931914164838b06e2058c0a38b730f5e1f443e4815d9256229c0658b770a4e0a440ae42c987e22dcc02d83f505f60bd4164802d8f8600b43d742038b761bba0dcc60715c1031e0dc80c704061c5c42b87db138e2baa101cb730f5e031c101805b07e20fd417a84690f92228c594420382c60dc43d986cb040511a63e1805b018e1f6c1bb83f106ab0acc575434f86aa0d3a1a4c3570691119e3378afe84070fbc1014465841e2e32032c3a300c90efe1e983be80ff0e8403f4455879a260a1a7c385135d0d261c388e4811319b40444317869e155a17fc3a505fd080e0b1820285bb0d2450742d383b62572165c3ab148907ce16981f283732dcc3d784a30f762c8c46940c796e60fc43d781b9018d0b261d087b48373128c0dc84a30742234a147c7c917361f42063cb73018e128c3e48b9b11a5031e14782c9018d0a5e41b8b7e851f0e841d287c9018f1f0c3e880c7062d019e14a829701aa0024033845c838f06c405d812080cb0b7458183690ed20a3c1498009038e117403282ca88a30e3c20c44418302019400444198fa21f243ed8087163506ae4f9898c807f06c405d803e80c306ac030435d9236206c4d94305904a169211dc1e904750bf61b081ed047109a601e8268859714e40c042b385f6265a0c5c63d0c7e179430f405b80b60d6c3e183570fa22dcc50c835b0f860d5c3e883510faa228c3e482f50c9e19243fa821b03160ca41db87bb036209161e1837710bd08665308a948113196c29385f50cb1016e02d80890f5e0acc17e81470946086412288868433086c2dd82191069091602584ef048a09044198b770275022602d83f106ba1ebc3fa808905671fec3ea4089828e02243fb821b05961fa4277804b056610f423342cb894610fc23242b38b8e012c277827b04fe0b341828833022204e2044c3ef028e188404487e909de012c443821b0b8a09fc1668833049a04e40038a2b002e0acc18f811d092e131422840898c0e16b432087f9059627543ff87db0f760dc41da898d0f921e943d082f5102a1c4c367862507f202241b083630bae177c0d3828316810d7602d82fd87de2e2a10fc0450275016e02d8b28841b170c517405b80b62baa0e5c21f041a002202dc7af07e2051c320805b03950b2e1d082c9845e2dfa044c38b036a02220e5c59b0ff21fa427781cb0c96012c32941cb83961f0a117c8b5106d072e5cd87c905da2c8c3dd838b0fd213bc2b2822f065a2c7441b810b026a06940e583f90e2e02a442b815f131a14143fb8495020508be176838b0fd2032c41b8b7f171e1f6c3fb8607131a16bc3d289c10bbe110411782830591040e336857d0b0a14dc293883308ba17d430b863b0596174a044c2f307f1016e02d824f087e190419187af06660fc425187f906ba228c38687c90c961fc426684650b5a0bd451689c10bae177c22a405b8c821ebc1f887f90c9600a60a382fd0fee10fc25187f108d22c8c3dd8b9b0f920e2c3e182ed08be10fc58e832d03ee20dc112809d0216016c1f786d90e2e0fe40d2813300520144132807500e6089c1f4834680b710c426683330e82215c56884bf0cca2afc2a985550206183435486ad0d561c8c34d867d00b6120420c803b11d61ca404444698bde19b406d80cb106e165c4f0894f08590bf65cd87c916461eec3e1845f0e8a181c1c582ed099a10c417e8a2d14d21c5c3bb83f90c4a069c2ef85d710a621ca233c5c7113511963b887f688bf16c43e144418f4a1e8440a86cf07f218a40d381b509210fc60d68b2885f310c434f42e98f860d543e841ad8c820f0c1de81ad05d226743ed8b9f16f50ba63d587b1163a0e84559802306d202945ce41ad8c822674194417790161f0a0a3c0130fe501860dd8696802f08442c94013894603bc3e88641002605dc0a380610ff2005c0d642c38f860aa645187c880c313640df81f70ff20d443ea8329076e1eec28b8060802f0ed41db87c9002e1eea0d6c01303ee0ca20bbc0130c8205da0c5c7f916fe1f6a0bbc3c30fb607dc5bf87f880430084216416f81c21eea043c7c9010e1eea0a3c3ef0d1d004e1f784a3002502c61ce889e810f0b74070401380262dca042c4bf01032694091403f95d2) (q (ReplayFast.packedGroup 6 0x28543fb81a70f92080c2fd8b830fea2d9c3ed89c70f761e9440a86ff0e260fdc5668324834f05d408180290fa20fbc3d7800b018a14cc275883901f200241058a150fee128c5a2814b0faa1fec1e2880105ea1c643e786f50c0e0c943fa80ab11ea290c4c54175818a0fbc3d7800b020614cc275880502960fbc01487c30faa1fec06287d10f5e002c081853309d6128c3f48b4502ea06960a487f682eb0f1417d85b315221c5c38c871b103a1bd436e82dd064a2bec135414b8f5e03141f7800b020614cc2758839029605d406e804b001217143f2417582961ebc06280290fa20fbc00581030a6613ac41c84a30fd2192c3f88b4501f2192400487f5047e082c2188a1503ea1fdc14085ad01b605d43ed81938582271a0bac14b02060fbc3d7800b018a14cc275883901f200241058a150fee1fa432587f10c921fd421885ad047e07d406d8a690eee181c3be82950f9220cc17a8129837218a41b3847d0fba15fc0798549107e130a06dc607047e079c3d7824f066603141f7800b0a6613ac1de83c3078e036c3ee87db021e04ac094829504ee01e404c807b0afe26b42a486d5046e29042d3414b8f5e03141f7800b020614cc2758805029505ce123834681bb0374212416d8a6605220a5c10302961ebc06280290fa20fbc005853309462d1417487c302920d543fb414b8f5e031401487d107de002c081853309d6128c5a287e905d21f0c1e187db0c961fc432487f5166210c40a487f705f6181c34f8a3b0ece1d8423e88150f3e21dc4e281a513d50526336891c81f310ac07c410380522c5207cc0dd0969036e27584ae81ab009c00440c58052234a05fc6610b4100d601a84e680cb178c44b4029864600a41f787af0fde037c00584eb00ca21ac3fc40658f5e0c8c01487ef01be019447187c280cb1ebc19180290fde037c1f780650faa002c27583c516d60cb452a87c913ca12c438b84230b1a207442b86650c06243c19b8a030fea089c2fe4065864600a403287af0fde235c3e1406587de1ebc005824f064600a43f780df09d60cb42588225106e108c0858af907c1017e06d8225065900a63e8806500521f5432087f9017e051c00f87f701120e843ed83b50f920edc3dd83710fea017c26587c280bf016c00f89b50e2e1c6440e870f10ae1b244748b0f07960d841b186650cce063c11485cb0282050c309872d0eda1dd428f805f0cf61a0c06281b502e902fe0a3801f0fee02241d087db076a1f2402d80bf018f2c843e140bf926626d2014c7af0fa2019405f87db0c922dcc147864b0fea007c3fb8b210f5e007c3fb814700b61f0c489871710ae199c2a480290fd212542778102805300a43d740bf8fa2007c3fb81470c821fe41d0808880cb06b43e8401f803e2ca201fc7d10f860d3c3e4401f803e191c03f401f807e2dcc00f87bb076e02fa00fc01f036201943fa87d5078a0d4401f87c316e6031c3d2881507f60bd415440c780ca28943ea407f80ca1f540a383c5003e0d4401f87c316e618843f880fd00fe031c3dd853b01aa1f6c474881d0e2e080c40140d58f760edc310865d010603541978213101608240a7876906de0b5455440d58f761fc407e84cf01c2090406a85bf0b5210bc53784be81ab10e42dd85a8818f007c07e84cf078a0d440e3868b0d6501fe3f880650faa007c1a883c503561fd2032cb73007e1f0c01787bb00b60192017c3b7005d019600f8b73007e1f0c03288a30f920bd40d883fb0e2e215c03ec98d15d501961de83c30fb601fc559403f828e01943ea89ef0fea2cbc03287d5078a007c1ad82fb16e6193c08f84a3099e03f401f87bb0a7601f43ed80f911d2069450f407d96e6007c17d835b00ca1f541e284cf01fa00fc3dd83b70e620a5a032c64900ca051c00f835b05f62dcc327811f09461fd403e87db138e26643d28377102a1eec1fd853b034a03e203ecb7307421fd42d78065028e0bec03e87bb0a7619742ea89c080fb007c1ad82fb036220ea032c64907861f6c1de8b7307422acc09e814716e6007c1ad82fb0fea181c2d7802d0f7606c403280bb0cba142429b852700fa019e22e896d0f91019617d85d50bf618943e4878307162054425402d8a762c0c3e989bf08b9007e00f802d16e61ebc3dd87c313aa2ca200fc14b07de031c00f83e5005a0fc45b9814700b61f6c3d787bb03a614ec0338717103a1c3c42b8b0f0cca089c3018b29076e035c0c0817b027a0d8c1b2837505021f244aa889d00ca27dc0a482b105be01e2033c7db0c42200c18883210fa2035c0c0889d00ca27dc15a865c803f00b4063814716e6128c1f787af0f76007c469406581aa110200fc3a70a76074c4ab80d7003e0da432e8959065e019403381f11551052e06387d4803f0e9c06b865d03020cbc0bd801f056a052c1f5847a82bb23a44e580b511521b5c33f83630142041205ac2fd161d00b605a80c707e2016c3ea87db06ee057401687170e32207438788570d922c3c474836106c6272c4e3866503da02842e5814304721b4c36a86e50cee1c8c33e828900ba147c0628174805b057405a80c70faa18845b9805b100619143e883b50059057605a87db06ee031c3ea83f100b60bec1df83f50e2e1c6438e881d0e1e215c3768b0f11d20d841b18665045222a405085cb02860574062816702ca205c34080010e66) (ReplayFast.packedGroup 6 0x2e40d887f1002a00fc549816d0e2e07dc42b868b142a01f63ea807d0fed074e1e287d503961f440058015074e1eec05c81b1074a1f241b881bb0fe21fa401f86490fea00443fb820d0bde2854336800d043a20442164011817206c426a82f506920ff400881fd0e3e060c01c848d00b21a620e5c015074202243fb807f0fde14cc5c1865d131613cc14b41bb802a002c1ad835700b61f0c3e887ef074221520d6c7f306ae0fbc31084890cea2cac525416b86ae1f42073c5cf06dd027e42b87c70eb501c653989a880d302e437c406183ee0c9200ac7f915161fa400a87d500c201a45b987ef078a002c1a887f90032086c03887170e36207442b87290cce199450183370992137c16387f30c8e1fd4306898d0b3e16744c987f70886170c5674071801627741fb87f30362027a034c7f9151600543ea87c300e21f245b987ef00c2002c1e283510ff2006405887db00d21c5c4ee891f0fe6027e3dd84df10dd01c600587c3002a1f541e283510ff2279438b8069802a1f541e2881d00c2002c1a8890f11cd018600a87d5078a002c1a887f900321fa43f886430fa2018410d8b730fde01a43e4868b0e2e0fdc0d88a870f7501a63f7800b078a00641a880fd0c861f4410d84d5108a24ec2aa87030e12207438287110de61c5c3cf84bf07ee0fd43328431036206ec17a82e50f7601c40d587730fb6258c309406180161fe43ea83c500320d4407e86430fa213543e1803d14c606c43dd80610f9208841d9832880c30f141a8893d13c900563fc80190c960052014c0e7155900661bc8028802b1fe45458015003219243fa8b730fde002c08f83ef04360cb407380d301ca00243dd823f036208642e187f714d21c5c1fc82e105ea1f2405881ac8033192c00c40298712074a00cc7f916e61fbc5458019002a19243fa87e900161fc426a83c30fb60ef410d8029065a1eec05580e701a606c400487dd01e6048425086b280330f0c3ed83bd002a002c08f83ef06ae016c3e887ef043602c419680e701a6002411f87dd043207d408c85c3052a01cc027831f04ed00563258b6d0ff201a43ed87e900161f0c01e87f10872135400a87c900321eec5868a8a80331f2400584d506f20f0c01e835b0362247c53187170e36190c07980f70e1e215c35e86dd0fa21994504812701560d8c1b0813d058a172c05484fd03ce07ac0f68009143a099c21587f70b5625aa00ac37907860d6c17689b50e2e1c6438d870f10ae1bb441386bd0dba199c33285550aa6180c05f816b06c60d84141801500c21afc0a280f7013e048a00aca63024e03dc0a283e70d8a006400a80c5055901a63e187f900d22db4545835f0ff20c8c0e9864b0395074e1c6845083971fa400587f109aa0c8c1af803d06b6072c3e48419163606c4055879b07ed072e3f4800b0fe2135421c803d06b61fe417689e50e2e1c6438d88570dda209c35e86dd0cce19942a98603017e05ac01487ba82d70bb41ad81b11412252409380f70d020314328852302d61ccc2e582aa818b17842ec8732817f07e40f482610b5611e459840698f861fe45b68a8b078e0f243f4800b007a1fe403487f3037e137432587e90fe203145754069877a071c3e487f900d206e43dd864b017d071e58d839d01ce034c360800883730e7c41881b58ed220da05fc2ed0fd2002c3f884d506b606c41fe87170e82209432487e90fea2cc421880be835b084c19680e701a6002411f827703ea013c146807307d2269c3ee41ab873e20c2034c371071a0e3c3e487bb010e25b41d18b0308ba252c29c80691596072a0d3cac70659040e2f88590818b153c21885b102060314519847f091629d20c9c5ad0b5e1f0205fc0bf0975060e1e3835701f62aaa0b6c357036202e445883f682bb215c40e89d711d1052e56c8aae8207152c2868742818b15bc352844680530e7c406400b87de1ebc00580c500521fdc0b68102825314943f540b5819a2e42014c14b03ee1ebc01483ef0016031427580b5020614cc41c80dd001204a406d87c282531f440ff8423020b11943e440db8b8a230205ac7af00521f441f7800b018a13ac25187e9020614cc5a28175034e1f0c06d87db03260f0c3ea87fb016a080c2fd87f516ce271c4cc87bb0f4a1e84175881510b61c4c35383f7030623a41b1867d02821aac17c8104816b00a406284a30fa2040c5a281a70f861ebc1f7800b09d614cc0ba80db03261f543fd87db0786079c310814b0f92200c10282f50e2e266440e870f10ae057447489cb0169036e0d387c30f5e031401487d107de002c27581030a6605d42518b450c42052c0fb8b830f920bd406d81290faa1fec38a8227140e07d414a861b03561fd42dd88488357265447b41298a6613ac0ba87e90c9608fc3f881f50c920a543fa88330c0e16b42188a690eee04a206dc1a70f861ebc06283ef001613ac081853302ea1fa40a581f7078a1f54325823f0fe207d457584310b5a036a0d3c7af018a00a43e883ef001613ac081853302ea079c2518b45029607fc3e485fb17062d9c3ed87bb07860c8438b870f10ae0d841b189cb0cca172c144814103f61b9a0c9c7db0786052c0fb823f03ea0a040c98aea82eb03e441c8008816b02d407f89ce829705d401487d102961f543fd83c50f5e03141f7800b020614cc275883909462d1407c80090416))))) (q (q (q (ReplayFast.packedGroup 6 0xd6c28e87c315a61eea032cb6d077a0f0c3ed81c70f9201940dc87ba80cb00e43f98b6d000213843f8854f0992108c3fc8019001606fc28e882f0ea6209c32885d50bba256c3fb403995e21f443fc801900022db4274800b157200e43e1835b00ca1fdc159809f8fea23ec57a807f81a620da032c4e900c900e61e187db077a1fe400c800116da13a4005803903721f243dd81b115721f0c1ad82ed07fa1c64413804d0fee01962e0880500ca04a2026c5dd1546194201cc00109d20ef41e187db073a25b409486c1029500b600b8837084e002200ec39f1606007407081b5066100762e08211136e2c1422e401583ee05b2008c423089e112c04a804d003a2302000c00b07de00543f480110fa20d5c01c802d0fb60f0c1b980010fe606fc26e89dd0e2e1c7c38788570eb20d8433286670b960b144c984610ae1000600a807f007214cc3c8801500fe00e404487f70002137c00887d1005a1f6c1b983c3018e002a009c0130fe900b600a807f094600e400887d100021fa4327800b023e0fbc04f87f3037e137401687c91702142459d8b2d0b9217b405c8b550cea179c3fa80a115361acc35e88570eaa21c2050c3ef0016047c00a8001002200e403f809f005a1f245c08b3b0bda2d5433a86210fa2193c2518b2d070e0a4c2a0853d0f860c2c15c82bb03ee0854035816d069201ec1e483c703ad00b6005811f002a0004008803900fe027c3f981bf09461f4432783ef05420e145c9852b165a262c05c8659007e19d450a81f7005a05b204fc53309be2a5c32e8ad9131615643b1885d01d100e600580110fa20d5c3f4801507de0dc401c87db0786027c3f981bf09ba277438b871b0e1e215c35e836306c227343328667017a172c162854d014202bc3e484fd077207ac0b687ba815f0a8414283bb02c60f9a050c0af0142048204fc0390fb60f0c000807f002a002c00887d106ae047c29984df152e2b6407b87c907721eec07489b30146027c38b40f7802a01fc299800109be05243fb80390fb60f0c1b8800b00221f44063c35705ea20044cc87170fea05740094039802a0dc400580110fa20e9c3dd80c701f605b40fb8039142a1fda01cc7e9001600541d387bb036200443e880b906ae03dc3f984dd06e203ec4ee871b0d7a049c01c871f0eb22a1438b885700fe06b440386c681f70004016c3c5005903de0058015074e1eec0d883a50f92000403f837100221f441ab811f0a66137c54b814915b203a405187f70eb60bd42a483fd0c96191c38b87d50fea215c1e281c0818f00443e8800b002a0e9c3dd80b903620e9401f407f91a60046008805700fd02fe251864f165a2e4a02bc861106e0ca2017c0570015004600587e900221fcc00a8001096e0dc41d08a9f076a0edc3ed87c90f7600bc05f87c30c8e1fd45ba8a18817f220c38b870f018e1c6c35e881d0e3e13740df803d05da2a345048787129202b43c480be818f04fc54440bf8fb2041a03fc011028e1fba008c0150002002c08f801101121fdc00f87ef0a66137c25689bf169e192c2ac894500fb045c3ad4011802a0edc3dd83a10fb62a7c000800b00fa247c38b807f0fde137c325801080ff01f400a83b70f760e843ed87e90016007c1ae80c70fed01f6000800b005f0d44016c64b0fa900460ae87d48003005400587f100221f6c01680010fa20dcc03887f300fa02243fb801f005e1fbc3e48533114d01c61e1807080fb00043e8802d00221f6c00a87f10fd2002c03e87c907721eec05c81b106e60f0c26a816d123e1c5c38d870f10ae1af41b08665017a049c09082c503d600e407d407d8002004400a83ef05420eec29d8015034a00be00887db00021f441b9802d07861fc4005880105ea266438b87f50d16004e32487d4800300b400887db0fe2005432783ef00021fcc0098b710f762cb45cc4001802a00bc04487f700fe1fbc2998791002a00bc04487f700fe1fbc01680110fb60f0c3f4800b06ea0bd41fa871b0dba00043dd80e510aa1f0c52d83308003005401780890fee00443ed837500fe1fbc0008182805f002c00a83b70f7606c41da87c906e200b400887db07861fc41fb871710ae00043e1868b164201f2000c0110fb60f0c00581b1005a0fdc38b88570cca180c38d86dd0d7a00543f487f109aa10e401e82ed1236282405f8a63127e1fbc07b853300021b5c0d2898d139616cc11d402d80221f6c00a800b06a20d6c1ab87d50f861f4410d8649114600bc3fa87c90f7606c450a87f705ea0912008c7e900161fc426a80150c9e0fbc0dd80110fe6004c0df854f0fde00b45c9850916762cb42b5875d102a05c44e983fb11061f4417087c904420bfa0b8c00b037e153c2b5875d0d9a20541de896d06d61f2409e838b02e20ff405c82ed0fa2060e42a87c2805b00443f9800b03761fa43f8801506e20e841d283a70fa21f243dd84d70faa19243fa83e309aa153c0e58431017206fc0168325040a07f40c141cb837e00e4179848b00b206dc34e8756805b153c56886f6802306ec00a81cb0fa2074c04487f7003e1fbc5a28533170619743e4898b0022079c40087bb0e2e276c42b87c6802300540e980890fee007c3f7853317061f240e587d1168a06ec3f887e900160ef41e287d5005a1eec32480110fe9074e0e581bb002a0dc41d283a70f76074c0f3c7d10016) (ReplayFast.packedGroup 6 0x78a1e4c5650a8d0f1e2b28544878b159427b43c38aca12721dfc5650abd0eee2b28560876f16143f943b38afe1fca1d2c5830fe50e8e2c087f2874315f43f9439f8b0e1fca0eec1dd0fe507860f087f2839b07343f9439d8ab21fca1ccc5290fe50e3e29387f2871b14943f9438b8aee1fca0efc1df0fe50e2626f87f2870f13943f943798ae61fca1bbc5790fe50dd62bd87f286e7126c3f94367892e1fca1b2c55b0fe50d7e29887f286bb14dc3f9435b8a6a1fca1abc53b0fe50d5633987f286a315d43f9434f89d61fca1a4c5330fe50ce633687f283b307643f943318ce21fca190c4e90fe50c7e2f48896851317e414440f78de603da18dc6b305650c5e00087de862311fc28c857081d30f34074430b87520caa096c8cd048604b446342fd8b822302104c20906590bee2e28910843f076c10f42cd859a07ba17cc8c705a623341ee89430265003e21180db0416087400742f58b5e177417889c085e70d4c0bc42ed8bba05aa175c5ef05190ba6211828a85cb17a4447417f904205fa16fc66f129d0b761d38846859322f41b542c787ba104a0a4c2f102910b1620288bf0587043c1a34295821e01e2078c0f10ec905b61e7861102d9007614a801c82ff0dfc0bf42c187222c7a15ec241047907ae1d381ea856b15440c2856a856702e451342b18742196a157c3950fb500862cd80208557245c3fa418b8b36062a101c2030fe90aa628987f4852f222c3fa424b8b36092a147ca7f0fe90a3649387f485172a043fa4289924a1fd2142c8f50fe909a647d87f484cf24343fa424184821fd2131c6190fe9098630a87f484a316ec3fa424d8b721fd2123c59b105909162cd824c847b16a43fa423b8b36187211cc59b087908de2cd861e846b166c21d42338b6e1fd2110c59b0c9908662f1863482d305a40924215807a25ba109c2210bd506f60de8570841b129c255813a83fb0f5c1b441fb926e27fc51f41f98416233a097c8cd025e231a0f6c3af114d07ae0a98b1083d30e6c32d41e7882a104418688bc837f0e640eb81d514f222f40df41d78822105418c88bc8043126403a85c70c7a2a9401041d389c612ba034c4dd007a01a20e5c5dd12e904061e98100838f03f443d41c1963a2dfc1ed890501ce0a720dfc307081d06ee20a841107be22fa0dcc9bf085606d6484845c836303644cf41ad8a7e107c54c41a58a3a03ea0c7c42b044a165a0bfc36306c204fc0a0897a82e3266c335416d939219aa0b5c6070ebe18920aec3cd02b905260ff8262828f24bc083412981722bba08bc81d0675041e2d8826882070e7c3db40fb8bba0e4c32840f78a9e1302074c71310b60cdc1b082270f29038614c8368818f0f3c1b082c50cc902960528af6817f065408c40bd8436170c13f40af831e0ce2050c21716a502265a7810280e32adc5a3405b88ee180201cc17f011a05ea017c0fd0e01008624c8914801b00342fc8590803b08f40fa401988ea008200aca3d0b25002e10283248003002c00080190c9e0074251802f0faa0f1421180710f9200e43e88b4500b62cec596801516a501c600e8001084600bc3ea83c500160d4425180190c9e016c2958b3b0a661504596898b16a6223c3dc838b112e07dc3e183f70b8216e438d87f70fea1b7418b405b803a000459a87f100b6019603287f280b700bc3ea83c500160d44421403f866e0ce411a8233119100be00e801900020fbc044802f0f9217ec01f88b3112e170433a403f803a128c00c8001084600bc3e480390fa22d14005808902d61fcc1dc83a50f761f6c1e1807102da1fc40fb8b3516a62cea01cc5fb0442165a017c00b0002006400e80890fe606fc251864f054200bc3e88039014214ac596898b017200fa01cc02f0542002c0008019003a02243f981bf084600e42708b3509621954055803f911e00fa01cc02f0fa20e14005800100320074044816b05421fcc0df8423087e1fc4269854f00e21f6c1d387bb017200fc2e280390fee17bc2cc81f706920c940b682f305ca1bf41e486950eb2016a01cc0b9070a06fc21182f516860d2438d871f03ee1af43ac88fb024e15bc21e8ac0805f0fbc00580010032007404487f3037e00e405f802f10aa0e2c3e182ed07fa1c7c3ac80a10a1201343a240a187de000400c801d01122e4a01cc001003200740448371076e1eec5ca8038811314cc032c4e91009016e39b84d30a9e15bc2318492809b134c42640398fe61fdc00c8039001606c43a28ab5003100e617d82f50585007e1d0865c803b0064000800b0fde007c3fb85ef0b8200743ea8351078a051c3368495011200e431f8371171e1eec17082af03620fcc3e48717103a19143e88b210f8624ec4118980803b1fbc00f87f7003200743dd8147007314ec0a4401d8fde051c3f78b29003200043f7801f0fee17042f7866d0b22105c04484950c7e0b841b8800b017606c402d8a9f07e61c6439e864b0fe2195c267892080332c545b6800108461fe400c80390fe6002c0328ab90f860d6c00e89dd0e2e1c6442b882711b61fc459a84b10a12034c32888370baa165a00ec00b00022db40328ab90f860d6c21187f9003200e43f983bd07861f6c0e387c905da29dc38c8827009a1fdc2e0801d0f76147432885d50b2101965b687f90032002c01c87f3037e000426484e10fe2153c032872114da)) (q (ReplayFast.packedGroup 6 0xe61f085c30bde2ce431f400b8fa20f5c3ed83dd077a1fe425187f7089a26c43d286ff0e26002c3e483af00f60df43dd8b2d03aa018c0c0803915c604f410382b680f70ebc1b08363050204f401c87bb01720c940fb85fb057100e61d7854103aa2b0a005c3d70fb60f7403d83bd0ff2128c1bd8363027a002c3dd8b2d076207540be8039011607e4571400b86f602e4005834c82330f741de81e10662046413b827d0b16113a08cc349012a01241cf83a50fd213241c485490fe226e4218860702e104560028a8a81db0d441c58412800b1f0c10d800481d70eb45b94005862e00140968176800b0c5c3f087c30256001c002864b03ea2294196890106520eac07580ed053e01dc08c88c681db192c3f88005000e010c3e1831704ee2bac22d85cf0ba203b43ee83df07ba10042018563009202543f4863b0fee2b542cb84a9076d03b632580430f8609dc13c812b023201cc02785c70261010e18b812f0fd22bac09587c3061222fc1898115008608fc13682730fc2087400481130b26036c2fc898b0bd201b40ab80a901da150c1d881c502f9010e3e18aeb025e1fa408a88bf07be0c241898441068e067c0cd85c5117609ec2c98043131617a4004850703ea1954164892c822b22fc1ef8115068e09b43fc80db0f3104563fc83150fee181c18487c90bba22fc1708113022a1fc411c8131047e09c400487e3158a11f4313877710ae27f419087988263044c45d85c504f6010c2c980090b2a07d421085cf0c0104be1708aeb02561f0c21f8317062a0c2445f83130fee1f241ef85ad025e1f4409f8441068e04540cf81950fe210c456a88bb02620cc40ce846d093e17e42cb419d874a0edc1a484f4827f0c5418988bf04da09cc3fb843f0c961fc45788ad5032e0cc40e6813f08da127c2fc8598827f164c32a898b06ca0e92097caeb0f860c5c18a87f70b5a22fc18487c905c2192c3f88431027e09b409781778fc22db209fcaeb088205dc3f0813185da1fe2097c23f04da04b6014832c82571f0c0108316821f001c03b8a8f015206741a340f7828604fc439409b86e6026a065c3df0585012e0ef834f0275008601088bb01ee1fa402580cb115a234a07bc64b004203dc08588ba81ef231c46680f70272043c1a780210436234a087c021118e233407b8133087e0f4c10580b481ef0084137804507ba0d1a010c74501ee04b414a810f026604e4010834f047e04c207bc295025a03dc0228271058d008657580f7025a06ec095812f0042104c18a87f680430f741ff80210fed04be25b812f021e0a5409683d302721efc13a8834825f04bc14a410f852a090c07b810e852b03dc09681bb06ce22fc1ff82c2825f03dc0968243047e02d409780410266043e0878341120601e2097c12b025a03dc3fb800902160c5416982c6825704b407b812f082604ac1ee412f825a22fc08780f703760ffc1a3827102662a0c3ee84b7016a04bc1e9412d860604b2097c04b025e225420988bf021e1f740998b77165104ae5758ad50fd2047c2e283f281ef03dc095823f04860a5416287e10fa2191424042c58ff203dc095823f04860a543208480852b233410f8295026904ae1628277008a0f741a3812b065a2bac325804b0fd21fc454587f90cde14bc19842f986aa1fda07bc0f700960be4162827685f303dc276804b025e08fc17c810b021e002445f8abc85f308fc099813196ee234a07bc48701ee0f74202804504ee08fc1a082d3016a192c1e940f7890e2bac3258483044e0be4079810f02621fa426487f10862124407b8764892322fc13f87f1086216ac2d242f9890608fc325848715d61fa41e987f1016a2b5417c87f70fa219bc5784487869e0cc45b64483858a0d1c0988276890302d43f7436784ee04b402282c683bb07741b383b6837f0d540df447b869e0d2441c436d82b20db223cc23d03de164a07fc0ff0979040e23c8395020511e650087d686070c0c46642fb84a223e415e8008843b087417d44698cde288a232c35503be104a0cbc3310376065c0e688bf081d118e4ff8a4c88c302dc4ec41558592055403c4451813601e2221c3550885046e0a7876901520f6c473811a8197032c08582f8889f0d2432b444b917a0da2220c3df02260d1a084c051021100fe03d803e85df0d7432b419787ba07840dd408d857e0ae4046819708810b8e0e681e100f10806118803d042a041c440820105c60bbc464444780ea0f0a221c37306ea0b1a19bc23106a6085443c833688830b5403c443d89a604a407e885083cf0e5c0f3840f03c222f221dc423085a26dc479845c87cb0d540f081cd07c910de5828b50885b0e3440243f581720fd2213c3ab0e6110962818595042202a4004421984c2086220fc08908ba05442968b10836b108c18f81b4883b0eb4073829d16fd1066045827687fb0d4c4f843fb8f5605e43d443f983c20f721fbc85715750fd61ac82f103fe1b7c16043f386262a843d6827e85cf1824173862887e3073403c40c9843603221f5c1df0269027e190809e87d3093444b43e78692196a0ccc3a1073e06640f083e580f223bc131863c869b0dfc0bf406986b201a210ac5b1042907ae22b81ea8113115c044400f89da003a094c34d025106c60e881b087c70d3449d40dd89da03721f0c66f062d0f4e2b284f08797159427c41e38aca) (q (ReplayFast.packedGroup 6 0xe640be4151930203cc07e87af02a201743cc415181be1e62013c6210102046c27d845b08ae08c400087df04b2095412982570b5608b4545882b0f9205443ed838103121eec1d5802703aa1e343288515101a1fba0eac85715762602013c7bb0b5620ac3e486210baa17642f080170b22164c397816f004e20dc395841f13be16d20c4c3cd0a3a06d406285d90bc21cbc396872b0cca1e943d1885b0e2616d43c388e91512062434141b587020f34328878d0f2e1c3c3788059055905461ca84f3106e2402040c11b08b600043ef87f9010219bc233891d1676234a040c7f9023600043ef825904ae08c43fb85b313021fa40a887ef03aa153c45c88d3075a0a5c0dd81b50f5e0cbc07e8973015602020eac7f900021f7c198838f11fa2ca20dac7f900021f7c1d681bb106e1ebc27981b482a31fdc2d987e90ff2116c00087df0b56128c0bb8b3b1182108c0f684b3110a1f2402080ab0f5e03643dd82c100fd046e2d58231044e05440e887f7023616cc3fc87e913160fa20e8cb5d112e077208dc1d102a2095c11887f70b6626043f48a8b07d2108c2d588c10c9e128c00087df0666084441b802915ea12cc239889507921ebc1d589f5023505463f7864103a200043ef85ab0ff207543fb866f123a288c006815083ab1fe44c585ab0462074400087df04ae16cc4c087e90512234c1d681bb005a19743d783c7108627d41de87690fb507460e887ef165200043ef81d501d600043ef86410ff20cc432c41d593162dca08dc11b0fb507462d58231044e07443fb81d516ba07762c88b4f04c2239c21c823c83ab0c8421d41d18b661fa404f83e9039b1f444c58af0838b083c3e441bb875a29c203fc07f0fa106e60b7832a810b133c04241b593ea1f6a0d8c2170f9106b61e18b3900ea025446282448343177443381ca833f0f341b0419b87aa060640b833a82a30ec41e34137861e1f2209ac53d05bd04be1cb87c881bb0eb40ef83310821036e1d787c881a30e240ae409191a20f0a036c135012204da023c20b01b501063f7800b0f92011c03687df0fd201043d780d10f5e0ec4096854111ce1fc413487d3137e117457587d513ea1f6c0a9829c81b3134c37b8741038d03461d880610fee181c3f4812d0a8203643ed837b08462cd406887f1015627f44fa87a50faa1bfc58f800481b31fa42a082dd13162cd43a5822080db01b43f740478fde011c036c12f0fbd011e0208151049e0602020c7ef01b2150400587df0fd206c444a81ad01ba011c036400b8fde002c3ef83b1025a04bc1d88041030221b43378b570fee1f0c3f88aed0f9506061918add0f5d0106127804102a30014191814d95ae1eba020c3b10a822d5c0d881d101b200840bd80a705a604cc020806d08ea12ca097c3b1025d002e00583b10fbd002e005812f8a821f440728a171061023e26e87ae80171f7c0cd800b108e10fc436866f0a8211cc4df81b9162203445a785890b1e07ac0a88009011e2d5c0d8843900da01d414f861b025e1fdc3ed814d044e1fc456a823c829b1f543f8854f08a904be097834303e9023e2a0843f08e606e458889bf01a22d3c521814d03d61f241e2819f030201b403a808f0c960fb4206419f8a8226fc21f886d08e603445a78a43078a06e4264858f0b12105c33781d50816013c13f85d50c96239c3fb845f09121f0c178862b08921ddc01e881d07f503462a084b28017034407180090fbe066c2a087c90016211c436866f0fee1f6c0cf89bf131616cc2d6815316061f0c14e84050482099a0cfc54100c21f6c3fb87d3137e0b74244845d0baa276c581854903420ef431183bb0c0e239a005c0e301b202ac191837b00c21ebc0cf87f70912211c2ea81b500161f541e6884310c626020dac1ff05e21bec192419f8b5610fc03087f70b6616b43e1824104162a520cec0050fa9066e09687de832f123431541958a3a24e20c5ca090f0905fe1c484ae82ef0c84216417187c22472098c355082204c4207413f83be22643258411082a0f7c1ee809903ba14041cf4131839a23ba097c541076206c406c8b25011e06e4036412d86620f9a095c9010fb5045611588ae812f14ac256405d869e0faa02cc05d00b205fa021c3bd079a0abc206400580861f0c002823f062e224c3fc821b025a1e62021c7c315d6010c18b800516521fbc3e882430016170c08a834300f6025c57883e1123a062c29e83c2812f170c57883e10826025c0c5411596521fbc3e88b3d0bde2bc203dc35505c6104a030c3e100e1002e3e1812b15d6010c18b800516521fbc3fb8a8b0ff2002c1d781970c961fc456a87e90bf6223a005c24316522a2c3fc87f70fde1ebc03d800b00c20ec453c840c80c31f243e887bb07221ebc05c844d16521fbc3258a9d0fe2271456a87a50fd21bfc03080da80f7090c1a18039866201ec1f88412800b001401c88d280c7085c20c8049875e2b9201cc0050f860c5c0218aeb02561ebc08a87f900c600e41a380f30f5e192c3f8812f032a02fc03c89a700060124465804f04ee04c41a48a10826306540f183b10b16211a097c7d1082610341f0833107621fdc54e84d3089a1eec427831a80930d1c05185c5112e17e40da40398f5e018c01c80490b8a09f201cc7f90fd201ec01c87f70233192c56a87f080f70784198841280c71fe41ee81190016) (ReplayFast.packedGroup 6 0x8ba0d5c15515d5060611f87da82e3119c5b941558b5e1fdc086c0010fbe043423387f900261e62098c35513220fe4098414587b20552086c01311a5040e5a487ba81b314ac0b840b796ba0fa203fc19b04b101063d387ba8027000400985ab00fe0102056c51d0a9e134c1a980fd04ea210c52e80b7015a0f543a8875d103a1a240c0404187d2010404f8177039901061f4826908462bac3ea89810fbe128c08187f9063e1e2c4c58b3b0082242444287bb01561ebc1a989fb01b21f6c16081450fa1040e1f485d504d2108c57587d51302193c54588ab0ada08440d587af00522d741a989fb108612cc3ed83bd00b60e54580407f80021f7c00985ab0b5e1fdc44b85ef16ba1fe403f809d91562a2a03fc8c1112e17543d7809d15ea190c03f409d82ee132427087f10a9e2a2c41b87a710c21eec1b8878e802708640098a8b0219004e2d58a4f0206164c00087df049e084441b802900260d5414b838d095e05fc04e837908720dcc12e826300f2097e0ab850684bb18dc11e8aeb0599004e0868a4f0b56040c2c988190fd200043ef824f052e051400987db0bb217841c08aeb0faa00541e689810a9e2aec4fd84550f4a1e8c3d7825f04ba1c4c16587bb0f0e03da14bc591169e074413082ce83df0b3414b81ee859f2bac0f985d28027164c41b81450fb60e0447387f1084e1eec28e86510f1a215c55d80128047239c01142c987021f6a011c4390fe208f45758227004506ae108814500521f6c25983810a121944575878d13020fdc3ea410396ba052c52780010fbe04342d58aeb13021f5400a81030b1e2a2c1128211028a00a43ed84b309620e3421284c901e61c2c19f41039516008e2ca842b05921f545ae814b0fd2093c1678b1900a61ebc26a803d01fa008c3ed8b0f04e6015438480ab0d760cbc09283ab02ca1eea011c5950856052c2f881ab00460e5403781f30206112c47781e101350b3e2a7845502550b263ea87cb06a61f4458c87ae8517093c2d881930fcd043608682198fee16cc3f4410d800216ac3ef8a4f0ff219bc141828b0bde0214214809184c2024410c406d821a01b20ebc39503ad0b1e4c5844e858b17a422e407d873a01f428342c386be23fa15fc355062d05d61ce817485770a0c5b942b985062bc215bc2630c6d0a0e1418339071e2472141c283062d0abe171837707810a0e19c82830bca203c0ec88d28507117419c835d123903de1b08a89050603da072c0e50f7509e62708af4830b20dc19640af815e0614526411d85a209e2051c04501460472156c23102921b644128808814f029c1b742a9870a0e4402087ba85430d6c3dd429f85e21774358429d85e207fc5af41d98662113a0ebc35503ae04c2097c12f041e112c0ec81e285370eb4096412789ba1adc0934297888e18e214ac0d303c90a4e1e687da811b1054046840e83af22f40f081d680d307fc0d9839100d10a46001805101450a3e2d8893484fb170c582427b8ada1e2c2cb4277926e27fc5464275836601344ff8aee84e70d4c4be41ed882a259c16781ec84e32d8c3e4414585420512011c2a10045018e03187c880170a84005404185420102024c0490f9109be150841c84db17fc3e4422384461f22046c08d0f91099e18587c884b31d343e441c18542070212bc28f0f91095614b87c880b70a8402d40a5814a1f22050c0a10f91080e10187c8816302c43e4425385fe1f22122cb1b0f91090e150829c847f0a84279422d94361f22115c8a10f91088618087c8843b22743e4406f854201ba10bc2930f91084e1508600841f0a443e4420787721f220fcc3090f9107b6150831c83d70a8414d41e785761f220f1c2b90f91077615f87c883b30c343e4419b87521f220c0cb07030106460cd833c807f0ef401f88bc82eb0e1c1d1407780ee07243b7413b89c605d2057c191015d028e09c80a3027507563ac8484837f0ed43e4419783da1f220c6c2f7032d06262ea85dd0ada165a0bec225049a24420a8c2130f91052e2f987c88237181c41288570cc616bc3038489091e153c2a8843282070f6c1b64085851624743de82a88103040c1954055879a0e0447488e106c5009e05580e5010a1fba00ac5ab0236115c22d80810c9e00543fb85b30fd2009c1508601112e1e62013c0010fbe1f244508a8a802b020408d823100021f7c113824f004e0d5400a87db00aa1f2418781e680ab1f6c00087df0b560a8402a80230f3105161ca8452804705dc1c681450856165401184b2828b0e341aa845711ce10e40df823d00de098c317862d05c60e7c1d2834f06ca014c22840558542015204ec35507ca18fc1d2836511dd0156545839508a6164a00ac027010208c412b8015103a23a400087df02a22a2a00ac3cd004e1884040811b09f6115c11880010fbe095412982570b561acc37586430fa220ac3e4838102a223a438187050e221e7c1b08363050e04f404e8055055a17542f080170e5e1cac2da843f002a0e340a54055879a00043ef805900aa03160ec87ba813b02041e682310b5620ac3e4838106c604f41b08287004e188408d84fb08ae00043ef825504a6095c114822d013a0ab402a837507c9027626485ab0baa03142f085930d8a1cbc39688370e5619ac04e85b5031a0514340843f0d060054230834f0f5d01561e680010fbe015402c87bb0756)))) (q (q (ReplayFast.packedGroup 6 0x1ebc3ea842307d209a4473898b03ee1fc448481c301561bdc192405d87d205dc14482c480b30e2403e40558086128c3c5820307d201642b6814d062e1ebc15d87c30fd21f4406d8197007a015403840598f16088c1f4820300860bac2cb804b029a1f4418b87af05761f0c3f487f7032e00f402ac509035606cc05c812680971e2c0df82950cba0024255821c8087193c00b40378b861fda00bcaf115d61fe418b87d1002e098c3d788ab01be015402c8b19069e077c01b804b00ba08941088a7100a2024c1ca87c300ea12c40b080090b1e16343a7843908f2180c3ea80b70086001c2ee82f1137501663e8801704c61ebc02a80df11561f540e687e90f861f6c11783cd011205f428e8059034a19443fb85d50bc21764146818f106e02143a8806d0fe213442a788db036e1e9438980f680db138c03640858e1e215c15640598a3a1f6c1e6822f0f1a1e4c38788570d9e01640cf836313d2031c43a85bd053e0a1c0a0872d132602142f0841b08d5022645a8a0480ab037c12888f90192082400440178ff20c5c13387d100aa1f541a98007049e03141b8819b072a1f6c044809f0fd204943f8838901a200a4193801701d21e0c3cb87a5039603ec43a847d0a1215241d08409076503461c4809f0faa05fc018850901d603ec068878c81d71fdc05b8233042210da062c05501120314073ca2b0051005e0148211013e1fdc17c8233086e0a342ca838d0952005c3198198818b027c3f4803d0faa0d4c1278b0903ca0e4c06280b705e2039c4c381f7065d039e36d86e1104e1aec07d850902d205fc3f840b78fee0be405b40c5871a05fc25987f1085604940c08008816f08cc0e88b5d04320922044c7d5015a260202ac17d03de03943ea835301120a84062817f02f61fc409e80fd00aa1f6c0a78a0481131f540f7811f0112177405b81ef05e218840728b09000e0cbc0fb8837053a053c1f480eb01ce084a0f7c0e503c9022607287d5049e1fdc04480b78fb627ec4c040898466022412b832f106e08fc0e880b708ba2d7413081ee84cf047c3e887c304a223e410d8269065a09b454a41fb836607ea0b2c36312e22aea092c3cd06a600f426a80fd04e624ec38187090e221aec1b18165024909660cd826704b200a215fc0cd0216017215dc7f901b604b2071c96101c50ade0a9836a81c30e6c5858ae701c10a5e37b885710e907b619884a3030e0a5a089c8db10fa15a206ec33103da044c06e41ed86620eb40ef81ed01b9060e1d6818283731f0c0be87ed03710ac60be87c30fda1fe40b788b6855b0dfc43a819f13d21534063897e810b1f6c117808480e31fdc03887ee81c7038c004429d8f5e1fa41a9895e852f193c596865a814700840ed80a281af035c195427f8f861fdc3e883f50fd107860f0834f014509b6120802884d7066c0c1416981fa07cc26a816884c700543d7425f8d9e297a01ac03504d505d61c781df02e9044e1588113164d024e0498b78804b12ac012425d879a03da12dc25b0bc611dc1c6845c809f18f413f8373009d096e15d87ee847b1f6c3f88aa70f5d08be16487f882af11740ab867884330c1c15b409184320ba4048421988d20eb446940718cde01c2048c66f001902161e6870f10ae031c0cf882113d20a1c33b876a801b0a0c04285ef0466003404842158cde2472103c8d503a5080621884d5088907ce26a895283871d0407e854f09a612f20b1c163079101be0b1806e80d7058c035415f82c6057a0bdc17b0f75070610387ba836b0d5c3dd40e381c61eea0d5c5410f7506461d387ba830f0ec43dd417d87561eea067c0cf0f75035e06b87ba82a7054c3dd414f829e1eea07bc37f01ed05c61a582ac80b30dfc02c41558b620802089c39b0381018e0fc8062821f044c087412f838a04ba091c391053904361a9821481070d640414109872a2242075c02908e503062f485d2816714f41364023818602cc4094017857e1f0c14187f9018200a425484ab002e08440cc862d004503061968837057e163c31b863f052e098c1b9838d095e01e41bc825e81131164044408b82ee108c2e088f301121172005c0b90182002c3dd408381720b0203fc8ef0632042201bc34f00630e342574027841e0dba00ac015000201fc3ef401596ee000413387de8027022c09940078026234c00380130fde086400081710fbd001e00980010b5605543ef87ef03561f5400a810d036a19143e880eb049e1f7c3ea87af06a62604041817d01fa1fbc267843f000e20dc004832f015626840b18027085e10d411e872503e61b4401887090d761bcc091812112e600dc0c3854f038500c6587822f0679009e07e84cf06a612fc0138747006e00c442d8b170321001e3d787d501fa133c1a9824f000e096c12482ca84b71ebc3ea80fd099e0d4c03a825b05b20b5412e425b8faa03f42678353049e096c0f982cb847a10bc4bc425b86a62dcc12d836913161f6c4fd827586620e3c47e425d847a10bc22584bf0fb61d1c42d8b0e81071ebc3ea87ef0c06097416b8b73075a096c04187db161e21044f4425d8f5e1f543f7861b0b9a17445b9825b875a203c1988aa7108608be4b287da836b004c46980010fbe0b2c3dd810d0fee06ac3ea801500261fbc00087df03761fe411585dd0a4203ec178878d103a07343ed8b0f04b606d20e6c901072a) (ReplayFast.packedGroup 6 0x401280110846003c276805b0f86025c3fb80071316181c2cb8171038a0192040c00100420e6c48381fd095a12c412580cb1209017646a81ab09690096008802500ce0094023c8d300220cc401a8177058a0762012c0470f5e000404987ef0022119c3fb8607004a008c0d985170c9602443f840258002004423387f70c0e024c3f784d90faa007c0d98517017608ac01287c30b5e0d4c04182f10d661b643a88777141204844f18a85100e189407a85d7102500964498010803f000423387f7075a193c1f782b107fa1f6c012805d1316007c5ad83d90476030414c816f0101024e00883ad01ce22da045c4690fed011e02388d2810700042d781b3104a046c08081150ae227fc0c5403f807e0daa023c0010022016c023864b0fee1fc43d787d1000a153c269808b0366024c026856f0a12046c0cb86f70105024e535800081170004002805500860bc42ea8864808f000402d80470022022c3fb86070fe21ebc3e887d50f8608c42d781710d26015435981288117000402d80470846004459a82790fee181c04585ab16761ebc3e887d50f862d4c1fe81710fb6036c052822c81172cd429e852b063e117202dc423170e0042023c01105ca016c12787f10f5e1f440ce843d008d016e1728b3b166900463fc805b0021019605a8a12802300443cc404181621f6a013c2db046d0046000809f012608e4013832115162ae400885ab011605dc211804100ca14241af87f70c0e0272032c02700c9027e5458ab90f85024e0008027064205dc2118041166a0b0c2848a8b15721f0c04986070b5e02760c4809d01f60bc43bc409d82a21172049c08b0fed02464fe887d0099009e3fc802700b702743cc40278ff21e6458a802700821fc43d78259072600040d9851d009a153c3a8875310ae209c4e286510fee175459e40278ff2192c3cc8001151601042118b3504f2034c55c87af0faa1f0c014883705fa165c3fb847702c6116c281805b03360ff401387da810f2ac4000404196e6010203ec00106a608c408b878c808301043f7405d82fa116c02e404180822c52023c04701c6040c21184b280032bac000402382fa0ca419580cf106d004e32c865b071e262a000c01300020c5c01188d300cf0cc413a898b101d01760a98243120100d62fc82ee80630cc40da81870cb500b619882708027008c3ea80010fde0c5c04887f7006206ec44987af0f860d4c01687e91282004c3ed89f51301004e18b8013006a262c0a9826e806b1fa400087ef062e06ec3d784d901221fdc00f850911ce1fc42b48685038d00b618b80230062224c3e187d503761ebc1a980010fde093447387f10a9e27ec42189510fb60ef45598153029e262c01640318002234a012c0870489008e0008b6c802f02ac12240138f1609541d6865d04f611c4012832a801b263c0e481110aba05640d1400195d6000400b803500460d241a780f900ce1f44006847b00261f5418b833103be07b4163817503d20e8c01884390fb61524055807d0f860d2c14b82c0806b005c00081bb062d008e03387e9002e1f4400687f70912004c25182a90faa0c5c049898b008601743e1800703fe0d2c17888e70fe2153c01a8a370c56180c30285df013e1f6c1cd865d0a122cec2b485d30eba1d4c14086ff0de21b8c15382c113c6059c3518022813f153c1a583cd1576115408987a50452143c04f405d802e0c5c4c5804300ce00343fb87e9002609442c88b4f11ce17243f8805d0a9e13443ed83cd1576044c3d287a30a361c4c3ac81b701ed024e00b80670fa200343fb83170fd212243ea801309f614ac47387f10a9e024c3e1800706960bc401a8a370c5618142ea85df008619741cd87db157611543d28229013f1bfc01182c0806b0bc41a581ff09a2153c3bb87830f0220743a088570dc61d6407f80af006a0522049c25111f2019c21c845b002e1f44006801309460aa400080930482082c15e8b3703e9024e3f8845b08ae02d400481570776251409e815b0fb60f340b240858356081a03ec25108b6002417d824104160472033c0170002108c276824d05120c7c04b845c80bb094447c839b00020a1432e85910a56129c0048b4f01460512009caeb002501560d581c10f21004e0098316801b0f840064013802e1e2c1f48091032e076428487d50fee1fa400987db079a044c4c04013802e065c29e852b0f16036c1388223000204bc00488e7019a1d24033845d044222f4203821703ce029c009400195d60002025c64f0f16065c15d80430a1207ea021c1ab030e1972019c78b0446012c13d4001802e01543ea8001062e1ebc021834900ba076409681ed05361fa44c5839b029a1f4400580590fb61fc41e680fd09aa0f8c01789770e0606bc01987110699010e00b831701221fdc3d787d500aa010c0c183ad000e0d4c178807d0fd202140fb829d130e239c4a386e103aa1fc2042c317030601f43f4803d09ba0d4c1d680910fee239c3f8854f065e02ac07281f30366118a03ec42307d20934514898b00522422021c017062e02443d780010faa015402184a3029a1f44154807d0fd2002c044808503ee0c9437b81c3130102263e887f70f5e128c3e1827f000e07fc1788b2d030e251c14e408589ba0aac4c588e70fe2070c07e884313ea1acc15983bd0fb6064415b407d80aa128c3e882a9029a)) (q (ReplayFast.packedGroup 6 0x181c17884da8033001401187af0366001c3f4851d002e1fc4026800f0ea1005e3258002802b24a4037400980ae0012001c0030ff200240dd800480131f540048003000a005400b80110ff2000400282310c0e1ebc00f835312821fbc01982f1028e28da00bc0670ff1005600287c31126000c3fc400b80160eb43fc400b94e20012004c003000a1fe423387f68007000400280030012002c00a81cd0faa0a4c17a400b8faa000400180090b5e181c0028011001607dc2b685dd05e218943c186e3021a1eba005c00100060024002800b04c60ff4020400b8002001417a83cd025500260008003049e00240028007002e077c3f487d5039a1fdc11887db14e2002c1128327106e01fc232896705220144264838702661fc40798431097e27e419f400b800a002c00bc0030012193c00280070fd21f543d780170fee075c00e401785f21fdc002819b029615b409b808c8007001400187c30436002e58c8798800700040058005000e000c3e181090fb61fa43ea8383010e16b43d2879d0f421c4c41386cf033e19042ed87ef04d61774143818d04b9000e0048005000e1fdc1aa87c3043600dc13e8a7b062a02f400b804f0006006c0c24017804e0002005c1b900090026008800b00121f541278005039a1f6c00b87990fe2001400380df09c62c64478806d106d005e000854f103e2aea006c17d01ad00260008011001616c4009851d001212240068393034100360008009002614740058011000a098c3ea81b306a60ff413b80170fb5002600080130a3a002c008800907261f543d7823106a60034086810702aa0a9403e8650801b000426e851d0b621b64370882510ae1d6415a800d10110026009800b00220014003856d0336098c3ea87f7015a052c09b87f103c6077400480190b2d0026002826306a6066c2b68007052a088c004859703ca083c25480ab0fb624640ae86b2801b000430686110a3a06cc0068311150a21ca00ec00106a608c43ed822f05e60f343818707066e1c44343819f0546041a005c00100220074009851d004a002c00a8004804b00143e1821b000e00dc02f88d710690076000801100261474012801d001703ec2ee800a804b004c00887f7003a1f0c3ea87af000206cc047851d000a001c11a821b021200dc53d82270fb608f41e68a6d0a92009419f80f3098e069c1e54025836614741e68a6d07261c0c38487050e221d643cf819f018e22240ca401d84560012009c0230009004600387e8801f00042a787410f99002e12f8792800b1f440058005001e00443108af111a60cc401a81df000e0d3c1a4839f093e025403a809902720d1401c400f8002002c00387e90fa21f5400886070b5a004c0b8800b000a004454587f90c421f0c4698331006a077c003834f001e0d240f0849f073d004e0168af08023002c3e882b90fed001600387e90fa2002c3d78011000a2a2c3fc8283005a00c41fa87f6802300043d787d1000e1fa400587d515161fe4141833100261fdc1cd86070b5a1f6c1e688d3069207644c580590fe210c41f18a0b0b41003e1988175058d002e594800a801b122c0de400b8fde000458a800b0666001c006864b0fd206743f8887f15aa153c3fb8071042a0e6c06d8b3b001e180c078828e801f000409a82150bde19bc01080070182092c06588ef0c760f0c04a807503b608340f581f116a500360008b1500160ccc00387af0fa21fa40ce800d023201c2006c18700d2036a005c7ef00022c5400587d1001a001c00786210326181c3ea87c30f9627c40b887db01b6065c59d821707b208ec060400f80022c5400587d1001a001c3f487d50f8601c43e581870736036c3ed81ff079a05e438187070dea1c4434382c11216030c01d834c801b000400380110c0e1fa43f787d50b5a2b54244800f0fe2021400687db079a021c43187a50f42177c2eb87130d9e097417b8628801b007406680b5117600340708b3a801b0e6c271865d137e00342568313008a1624462401d8736138c0e98077043e2cec1ec80788023000400387f7006e19bc2f78215062a18fc23781ac801f00043c5805501b602cc0fc81b100922b7c0f1806b048e018a005cb15000e053400587d10f5e1fa43f787d50f86003c03480db009601c2007c7ef0c9e001c0c3805500c20222005c001029a2c54003800b0fa21ebc3f487ef0faa137405c81b3001e181c24485ad00220aa400e802b0c520b9c2ef85d705ee0a944c48adb0649007600087770f06209442b86890b46199419a82b28023000400387e915aa1fc40cb81f90362142459d893704a602843a887db094e0572007c001000e1fa426e82350fee022c01b866f0bde085418a80d9026a0e6c517863f0fb6129c1e183cd00e61c0401783bf01e62d32005c001029a2c5400383ef030e022c3d787d10fd21fbc3ea85ad0912015402182a9001617544c5802b0eee1e0c40e88570dfe021c19287db040a054c01f400d89c604ec256801d169e003403c4007802200940038283005a0cc400783ad118604fc06e400f808e001e01280110376234c000800f0fee181c00380050b5e1f440128011084613b4325805d01021fc43ed854f13fa1e943d187a10e261bc4367805b05e2048c31286290bae123c07b83d1079e21cc287814309fd016e211810500c9003e3e8805b01dd001e3e887d501de) (q (ReplayFast.packedGroup 4 0x400384d5002e1fc2000c00100060ccc0ce85b1000a08ac00587f6800f0044009800d002e1e640028007044a2b22003c0010fe210c40048005000604c4199819d0f5e00f42d8824f000e014c00c8227003e1c9c100841700360c9c0698597002a165400786310039007e0028009000604c400d8327002a003c0e78346802b001400a822a803b000c20980bf068d006e0048005000608ac1968837088223bc00d825b06be0e34037845d001e0abc209401b800600141968009095e12cc221858d0b1e18fa00cc00100060ccc0ce824f000e014c3f88009000a04c43d7803d0b6208ac00c86d90e4e080420b801b064e00a406985970b2a17c4318806f001e01ec20980bf02e5006e004800504560cb425881f704ca0b84259835f01da01bc0074019800210c40018333033a16c4182400f8012000c09883dd07fe100404d400d800200440048005000608ac199800706aa06743fb828b00170bc42ee816b08621d12004c00d0012002c002400d80020014001800900421f0c0038a4f001a14743f481cd10fe1f6c32587f10a9e10c45198641001e299c0b6860d0fde1d4423f848b01be20bc19681a9106e21cc085810f015213ec0af400d801a0012004c001000e000c199819d149e1fa43d78005004608ac00c87f9075a119c00487f70fde) (ReplayFast.packedGroup 1 0xc5c004800500ce1fe400087990012001400180df16320d3c15f84b104220352000c0110f5e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h58 h60 h63 h64 h92 h114 h122 h123 h124
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z876,Z1635,Z2803⟩,⟨(R u7 Z339 7),Z1023,Z2024,Z3327⟩,⟨Z512,Z1210,(R u101 Z2304 101),Z3572⟩,⟨Z704,Z1509,Z2484,Z3831⟩⟩,⟨⟨(R u65 Z68 65),(R u114 Z908 114),(R u114 Z1750 114),Z2859⟩,⟨(R u1 Z398 1),Z1076,(R Z2061 u103 103),Z3393⟩,⟨Z569,Z1234,Z2348,Z3619⟩,⟨(R u71 Z751 71),Z1533,(R (R Z2615 u49 49) u59 59),Z3884⟩⟩,⟨⟨Z181,Z947,Z1831,(R u58 (R u57 Z2952 57) 58)⟩,⟨Z456,(R u7 Z1135 7),(R Z2195 u59 59),Z3445⟩,⟨Z605,Z1384,Z2374,Z3716⟩,⟨Z778,Z1556,(R u114 Z2685 114),Z3987⟩⟩,⟨⟨(R Z270 u5 5),Z991,(R u37 Z1906 37),(R u63 Z3231 63)⟩,⟨Z483,Z1182,Z2251,Z3514⟩,⟨(R Z651 u69 69),(R (R Z1469 u25 25) u61 61),(R (R Z2433 u103 103) u127 127),Z3787⟩,⟨Z804,Z1590,Z2773,Z4077⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z892,Z1648,Z2813⟩,⟨Z360,(R Z1046 u5 5),Z2028,Z3339⟩,⟨Z520,Z1219,Z2329,Z3578⟩,⟨(R u7 Z716 7),Z1513,(R u114 Z2579 114),Z3866⟩⟩,⟨⟨Z141,Z919,(R u114 Z1755 114),(R Z2884 u64 64)⟩,⟨(R (R Z436 u89 89) u105 105),Z1098,Z2158,Z3424⟩,⟨Z573,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2359,Z3654⟩,⟨Z762,Z1537,(R Z2643 u113 113),Z3943⟩⟩,⟨⟨Z186,(R Z964 u67 67),Z1844,(R u123 (R u121 Z3040 121) 123)⟩,⟨Z467,Z1151,Z2223,Z3452⟩,⟨Z626,Z1395,Z2382,Z3735⟩,⟨Z790,(R u63 Z1563 63),Z2700,(R (R Z4014 u60 60) u124 124)⟩⟩,⟨⟨Z293,Z995,(R u37 Z1912 37),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z487,Z1187,Z2260,Z3524⟩,⟨Z665,(R (R Z1495 u89 89) u125 125),(R Z2456 u64 64),Z3795⟩,⟨(R u1 Z814 1),(R Z1603 u127 127),(R u114 Z2784 114),(R (R Z4111 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u114 Z899 114),(R Z1655 u92 92),(R u63 Z2824 63)⟩,⟨(R u71 Z365 71),Z1054,(R Z2033 u39 39),Z3372⟩,⟨Z526,Z1224,Z2336,Z3591⟩,⟨(R u7 Z725 7),Z1517,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3875⟩⟩,⟨⟨Z155,Z926,Z1773,Z2898⟩,⟨Z444,Z1114,(R (R Z2167 u105 105) u122 122),Z3430⟩,⟨Z581,(R (R Z1340 u92 92) u122 122),Z2366,Z3668⟩,⟨Z770,Z1542,Z2657,Z3958⟩⟩,⟨⟨(R Z190 u67 67),Z973,Z1869,(R (R Z3182 u61 61) u64 64)⟩,⟨Z473,(R u71 Z1165 71),Z2228,Z3475⟩,⟨Z632,Z1400,(R u63 Z2392 63),Z3758⟩,⟨Z796,(R u63 Z1569 63),(R u101 Z2742 101),(R (R Z4031 u60 60) u124 124)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1002,(R u101 Z1936 101),Z3306⟩,⟨Z492,Z1195,(R Z2270 u124 124),Z3534⟩,⟨Z675,Z1500,(R Z2461 u64 64),Z3823⟩,⟨(R u65 Z843 65),Z1608,(R u114 Z2791 114),(R (R Z4144 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z904,Z1723,Z2839⟩,⟨(R u71 Z370 71),Z1067,Z2056,Z3385⟩,⟨(R Z541 u67 67),Z1228,Z2343,Z3615⟩,⟨(R u71 Z740 71),Z1529,(R (R u114 Z2593 114) u122 122),Z3880⟩⟩,⟨⟨Z159,(R Z940 u3 3),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2908⟩,⟨Z452,Z1124,Z2177,Z3436⟩,⟨(R Z597 u92 92),(R (R Z1364 u25 25) u59 59),Z2370,Z3690⟩,⟨Z774,Z1546,(R u114 Z2676 114),Z3973⟩⟩,⟨⟨Z261,Z980,(R u101 Z1892 101),(R (R Z3206 u122 122) u125 125)⟩,⟨Z479,(R u71 Z1172 71),Z2236,Z3508⟩,⟨Z641,Z1408,Z2409,Z3762⟩,⟨Z800,Z1581,Z2762,Z4053⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z1018 u92 92),(R u101 Z1940 101),Z3321⟩,⟨Z499,Z1199,(R Z2275 u124 124),Z3564⟩,⟨Z699,Z1504,Z2476,Z3827⟩,⟨Z865,(R Z1630 u64 64),(R u114 Z2796 114),(R (R Z4165 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z878,Z1636,Z2806⟩,⟨(R u7 Z340 7),Z1025,Z2025,Z3328⟩,⟨(R Z514 u3 3),Z1213,(R u101 Z2311 101),Z3574⟩,⟨(R u7 Z707 7),Z1510,Z2485,Z3832⟩⟩,⟨⟨(R u65 Z69 65),(R u114 Z909 114),(R u114 Z1752 114),(R Z2880 u64 64)⟩,⟨(R u65 Z415 65),Z1077,Z2117,Z3394⟩,⟨Z570,Z1288,Z2349,Z3620⟩,⟨Z754,Z1534,(R (R Z2616 u49 49) u59 59),Z3885⟩⟩,⟨⟨Z183,Z948,Z1839,(R u58 (R u57 Z2953 57) 58)⟩,⟨Z457,(R u7 Z1139 7),(R (R Z2196 u41 41) u59 59),Z3446⟩,⟨Z609,(R u123 Z1385 123),Z2375,Z3719⟩,⟨Z782,(R u63 Z1557 63),(R u114 Z2686 114),(R (R Z3996 u60 60) u124 124)⟩⟩,⟨⟨Z287,Z992,(R u37 Z1907 37),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨Z484,Z1183,Z2253,Z3515⟩,⟨Z652,(R (R Z1470 u25 25) u61 61),(R (R Z2434 u103 103) u127 127),Z3789⟩,⟨Z806,Z1591,(R u114 Z2780 114),Z4105⟩⟩⟩,⟨⟨⟨Z35,(R u114 Z894 114),Z1652,(R u63 Z2815 63)⟩,⟨(R u71 Z361 71),(R Z1049 u5 5),Z2029,Z3341⟩,⟨Z522,Z1221,Z2330,Z3579⟩,⟨(R u7 Z719 7),Z1514,(R u114 Z2580 114),Z3868⟩⟩,⟨⟨Z152,Z921,(R u114 Z1758 114),(R Z2885 u64 64)⟩,⟨Z440,Z1100,Z2161,Z3425⟩,⟨Z574,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2361,Z3656⟩,⟨Z764,Z1538,Z2647,Z3944⟩⟩,⟨⟨Z187,(R Z966 u67 67),Z1865,(R u123 (R u121 Z3041 121) 123)⟩,⟨Z469,(R u71 Z1158 71),Z2224,Z3455⟩,⟨Z628,Z1396,Z2383,Z3739⟩,⟨Z791,Z1564,(R u37 Z2716 37),Z4017⟩⟩,⟨⟨(R Z295 u69 69),Z996,Z1931,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨Z488,Z1191,Z2262,Z3527⟩,⟨Z670,(R (R Z1496 u89 89) u125 125),(R Z2458 u64 64),Z3820⟩,⟨(R u1 Z817 1),(R Z1604 u127 127),(R u114 Z2786 114),Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z901,(R Z1657 u92 92),(R Z2829 u39 39)⟩,⟨(R u71 Z366 71),Z1058,(R Z2034 u39 39),Z3373⟩,⟨Z531,Z1225,Z2340,Z3596⟩,⟨Z728,Z1520,(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3877⟩⟩,⟨⟨Z156,Z932,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2901⟩,⟨Z446,Z1117,(R (R Z2168 u105 105) u122 122),Z3432⟩,⟨(R Z593 u92 92),Z1341,Z2367,Z3670⟩,⟨Z771,Z1543,Z2666,Z3961⟩⟩,⟨⟨(R Z191 u67 67),Z974,(R u37 Z1876 37),Z3198⟩,⟨Z476,(R u71 Z1167 71),Z2230,Z3500⟩,⟨Z635,Z1402,(R u63 Z2394 63),Z3759⟩,⟨Z797,(R u63 Z1571 63),(R (R Z2748 u113 113) u125 125),Z4035⟩⟩,⟨⟨(R u71 Z320 71),Z1003,(R u101 Z1937 101),Z3310⟩,⟨Z493,Z1196,(R Z2272 u124 124),Z3543⟩,⟨Z676,Z1501,Z2466,Z3824⟩,⟨(R u65 Z849 65),Z1627,(R u114 Z2792 114),(R (R Z4150 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u114 Z905 114),Z1725,(R (R Z2856 u103 103) u127 127)⟩,⟨Z386,(R Z1070 u69 69),Z2057,Z3386⟩,⟨(R Z544 u67 67),Z1230,Z2344,Z3616⟩,⟨(R u71 Z742 71),Z1530,Z2594,Z3881⟩⟩,⟨⟨Z160,(R Z943 u3 3),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2909⟩,⟨Z453,Z1126,(R (R Z2191 u41 41) u59 59),Z3437⟩,⟨(R Z598 u92 92),(R (R Z1365 u25 25) u59 59),Z2371,Z3696⟩,⟨Z775,Z1547,(R u114 Z2677 114),(R (R Z3977 u60 60) u124 124)⟩⟩,⟨⟨Z262,Z985,(R u101 Z1901 101),(R (R Z3207 u122 122) u125 125)⟩,⟨Z480,(R u71 Z1174 71),Z2238,Z3509⟩,⟨Z644,Z1411,Z2412,Z3763⟩,⟨Z801,Z1582,Z2767,(R (R Z4062 u60 60) u124 124)⟩⟩,⟨⟨Z334,(R Z1020 u92 92),(R u101 Z1941 101),Z3322⟩,⟨Z500,Z1200,Z2276,Z3568⟩,⟨Z701,Z1505,Z2479,Z3828⟩,⟨Z866,(R Z1631 u64 64),(R u114 Z2797 114),Z866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z881,Z1641,(R u63 Z2808 63)⟩,⟨(R u7 Z341 7),Z1028,Z2026,Z3333⟩,⟨(R Z515 u3 3),Z1215,(R u101 Z2317 101),Z3575⟩,⟨(R u7 Z713 7),Z1511,Z2486,Z3854⟩⟩,⟨⟨(R u65 Z70 65),(R u114 Z910 114),Z1753,(R Z2881 u64 64)⟩,⟨(R u65 Z418 65),Z1089,(R Z2139 u41 41),Z3395⟩,⟨Z571,(R Z1309 u25 25),Z2356,Z3651⟩,⟨Z758,Z1535,(R (R Z2618 u49 49) u59 59),Z3886⟩⟩,⟨⟨Z184,Z950,Z1842,(R u58 (R u57 Z2956 57) 58)⟩,⟨Z458,(R u7 Z1145 7),(R u123 Z2216 123),Z3449⟩,⟨(R Z621 u5 5),(R u123 Z1386 123),Z2377,Z3722⟩,⟨Z787,(R u63 Z1560 63),(R u114 Z2689 114),Z3999⟩⟩,⟨⟨Z290,Z993,(R u37 Z1908 37),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨Z485,Z1184,Z2256,Z3519⟩,⟨Z653,(R (R Z1473 u25 25) u61 61),Z2435,Z3791⟩,⟨Z808,(R Z1601 u127 127),Z2781,Z4106⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z895,(R Z1653 u92 92),(R u63 Z2817 63)⟩,⟨(R u71 Z362 71),Z1050,Z2030,Z3351⟩,⟨Z523,Z1222,Z2332,Z3586⟩,⟨(R u7 Z720 7),Z1515,(R u114 Z2583 114),Z3873⟩⟩,⟨⟨Z153,Z922,(R Z1760 u97 97),Z2888⟩,⟨Z441,Z1102,(R (R Z2164 u105 105) u122 122),Z3427⟩,⟨Z577,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2362,Z3663⟩,⟨Z768,Z1539,Z2653,Z3948⟩⟩,⟨⟨(R Z188 u67 67),(R Z969 u67 67),Z1867,(R (R (R u123 Z3050 123) u124 124) u127 127)⟩,⟨Z470,(R u71 Z1161 71),Z2225,Z3458⟩,⟨Z629,Z1397,(R u63 Z2385 63),Z3752⟩,⟨Z794,(R u63 Z1566 63),(R u101 Z2729 101),Z4018⟩⟩,⟨⟨(R Z296 u69 69),Z997,(R u101 Z1932 101),Z3304⟩,⟨Z489,Z1193,Z2264,Z3528⟩,⟨Z673,(R Z1497 u125 125),(R Z2459 u64 64),Z3821⟩,⟨(R u1 Z823 1),(R Z1605 u127 127),Z2788,Z4133⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z902,(R Z1658 u92 92),Z2833⟩,⟨(R u71 Z367 71),Z1060,Z2054,Z3382⟩,⟨Z538,Z1226,Z2341,Z3613⟩,⟨(R u71 Z736 71),Z1527,(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3878⟩⟩,⟨⟨Z157,Z935,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2906⟩,⟨Z447,Z1121,(R Z2169 u122 122),Z3433⟩,⟨(R Z595 u92 92),Z1358,Z2368,Z3675⟩,⟨Z772,Z1544,(R (R Z2668 u50 50) u60 60),Z3964⟩⟩,⟨⟨Z247,Z977,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3204⟩,⟨Z477,(R u71 Z1169 71),Z2232,Z3501⟩,⟨Z637,Z1405,(R u63 Z2401 63),Z3760⟩,⟨Z798,(R u63 Z1572 63),Z2753,(R (R Z4047 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z321 71),Z1006,(R u101 Z1938 101),(R (R Z3315 u124 124) u127 127)⟩,⟨Z496,Z1197,(R Z2273 u124 124),Z3545⟩,⟨Z678,Z1502,Z2473,Z3825⟩,⟨(R (R Z859 u89 89) u113 113),(R Z1628 u64 64),Z2793,(R (R Z4159 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u114 Z906 114),Z1730,(R (R Z2857 u103 103) u127 127)⟩,⟨Z387,(R Z1072 u69 69),(R Z2059 u103 103),Z3388⟩,⟨(R Z545 u67 67),Z1231,Z2345,Z3617⟩,⟨(R u71 Z745 71),Z1531,Z2601,Z3882⟩⟩,⟨⟨Z161,Z944,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2910⟩,⟨Z454,Z1127,(R (R Z2193 u41 41) u59 59),Z3439⟩,⟨Z599,(R Z1366 u59 59),Z2372,Z3708⟩,⟨Z776,Z1553,Z2680,Z3982⟩⟩,⟨⟨Z264,Z988,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R Z3209 u122 122) u125 125)⟩,⟨Z481,(R u71 Z1175 71),Z2241,Z3510⟩,⟨(R Z647 u69 69),(R Z1418 u60 60),Z2421,Z3764⟩,⟨Z802,Z1584,Z2768,Z4070⟩⟩,⟨⟨(R u7 Z335 7),(R Z1021 u92 92),Z2011,Z3325⟩,⟨Z503,Z1201,(R u37 Z2291 37),Z3569⟩,⟨Z702,Z1506,Z2482,Z3829⟩,⟨Z869,(R Z1632 u64 64),(R u114 Z2798 114),Z869⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z891,Z1642,(R u63 Z2811 63)⟩,⟨(R u7 Z344 7),Z1032,Z2027,Z3335⟩,⟨(R Z519 u3 3),Z1217,(R (R Z2325 u105 105) u125 125),Z3577⟩,⟨(R u7 Z714 7),Z1512,Z2487,Z3861⟩⟩,⟨⟨(R u65 Z71 65),Z917,(R u114 Z1754 114),(R Z2883 u64 64)⟩,⟨(R u65 Z424 65),Z1097,Z2154,Z3397⟩,⟨Z572,Z1331,Z2358,Z3652⟩,⟨Z761,Z1536,(R Z2619 u59 59),Z3940⟩⟩,⟨⟨Z185,Z954,Z1843,(R u123 (R u121 Z3039 121) 123)⟩,⟨Z459,(R u7 Z1148 7),(R Z2218 u105 105),Z3451⟩,⟨(R Z625 u5 5),(R (R Z1388 u89 89) u92 92),Z2379,Z3724⟩,⟨Z788,(R u63 Z1562 63),Z2692,Z4001⟩⟩,⟨⟨Z291,Z994,(R u37 Z1909 37),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨Z486,Z1186,Z2258,Z3521⟩,⟨Z657,Z1475,Z2440,Z3792⟩,⟨Z811,(R Z1602 u127 127),Z2783,Z4110⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u114 Z897 114),(R Z1654 u92 92),(R u63 Z2821 63)⟩,⟨(R u71 Z363 71),Z1051,Z2031,Z3359⟩,⟨Z525,Z1223,Z2333,Z3589⟩,⟨(R u7 Z723 7),Z1516,(R u114 Z2586 114),Z3874⟩⟩,⟨⟨Z154,Z924,Z1765,Z2889⟩,⟨Z443,Z1113,(R (R Z2166 u105 105) u122 122),Z3428⟩,⟨Z579,(R (R Z1339 u89 89) u122 122),Z2365,Z3665⟩,⟨Z769,Z1541,Z2654,(R (R Z3957 u60 60) u124 124)⟩⟩,⟨⟨(R Z189 u67 67),Z970,Z1868,Z3158⟩,⟨Z472,(R u71 Z1163 71),Z2227,Z3460⟩,⟨Z631,Z1399,(R u63 Z2388 63),Z3756⟩,⟨Z795,(R u63 Z1568 63),(R u101 Z2736 101),Z4019⟩⟩,⟨⟨(R Z298 u69 69),Z999,(R u101 Z1933 101),Z3305⟩,⟨Z491,Z1194,Z2267,Z3531⟩,⟨Z674,(R (R Z1498 u89 89) u125 125),(R Z2460 u64 64),Z3822⟩,⟨(R u65 Z840 65),Z1606,(R u114 Z2790 114),(R (R Z4137 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u114 Z903 114),Z1712,Z2836⟩,⟨(R u71 Z369 71),Z1064,Z2055,Z3384⟩,⟨(R Z540 u67 67),Z1227,Z2342,Z3614⟩,⟨(R u71 Z739 71),Z1528,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3879⟩⟩,⟨⟨Z158,(R Z938 u3 3),Z1799,Z2907⟩,⟨Z451,Z1123,Z2170,Z3434⟩,⟨(R Z596 u92 92),(R (R Z1363 u25 25) u59 59),Z2369,Z3689⟩,⟨Z773,Z1545,(R u114 Z2674 114),Z3965⟩⟩,⟨⟨Z259,Z979,(R u101 Z1891 101),(R (R Z3205 u122 122) u125 125)⟩,⟨Z478,(R u71 Z1171 71),Z2234,Z3505⟩,⟨Z638,Z1406,(R Z2404 u39 39),Z3761⟩,⟨Z799,Z1580,Z2757,Z4050⟩⟩,⟨⟨(R u71 Z330 71),(R Z1017 u92 92),(R u101 Z1939 101),Z3319⟩,⟨Z497,Z1198,(R Z2274 u124 124),Z3563⟩,⟨Z685,Z1503,Z2474,Z3826⟩,⟨Z864,(R Z1629 u64 64),Z2794,(R (R Z4162 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z907,Z1749,(R (R Z2858 u103 103) u127 127)⟩,⟨(R u1 Z392 1),(R Z1073 u69 69),(R Z2060 u103 103),Z3390⟩,⟨Z546,Z1232,Z2347,Z3618⟩,⟨(R u71 Z749 71),Z1532,Z2613,Z3883⟩⟩,⟨⟨(R Z164 u3 3),Z945,Z1818,Z2911⟩,⟨Z455,Z1128,(R (R Z2194 u41 41) u59 59),Z3443⟩,⟨Z602,(R (R Z1367 u25 25) u59 59),Z2373,Z3715⟩,⟨Z777,Z1554,Z2683,Z3984⟩⟩,⟨⟨Z267,Z990,Z1905,(R Z3210 u122 122)⟩,⟨Z482,Z1177,Z2250,Z3512⟩,⟨(R Z649 u69 69),Z1447,(R (R Z2432 u103 103) u127 127),Z3784⟩,⟨Z803,Z1585,Z2769,(R (R Z4076 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z338 7),(R Z1022 u92 92),Z2022,Z3326⟩,⟨Z509,Z1205,(R (R Z2299 u41 41) u61 61),Z3570⟩,⟨Z703,Z1508,Z2483,Z3830⟩,⟨Z875,Z1634,Z2799,Z875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
