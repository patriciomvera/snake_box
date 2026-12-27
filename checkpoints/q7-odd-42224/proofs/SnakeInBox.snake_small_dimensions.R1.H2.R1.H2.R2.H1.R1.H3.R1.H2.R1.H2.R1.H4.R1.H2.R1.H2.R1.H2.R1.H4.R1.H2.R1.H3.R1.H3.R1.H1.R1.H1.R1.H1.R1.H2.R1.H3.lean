import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2483420 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3359035) (lf 286739) (lf 286739)) (lf 15503646887) (lf 11953940561512599404548) (lf 130307766132901)) (node (node (lf 14027071633) (lf 3391859) (lf 14027071633) (lf 14027071633)) (lf 7449600047) (lf 53331750395921) (lf 1135037413930598572)) (node (node (lf 1269787) (lf 125354795368476) (lf 1269787) (lf 1269787)) (lf 31339772796967) (lf 9076798002144061472918) (lf 16577650871)) (node (node (lf 15100813471) (lf 15436611686) (lf 15100813471) (lf 15100813471)) (lf 9298023808194401697964) (lf 9298154428528259072156) (lf 9445881521099197104318))) (node (node (node (lf 10000375941) (lf 3244363) (lf 10000375941) (lf 10000375941)) (lf 32438613270563) (lf 118761216065732) (lf 13208364209916567142438)) (node (node (lf 1220629) (lf 3408255) (lf 1220629) (lf 1220629)) (lf 11879702701) (lf 14430150867) (lf 1076488969238724782)) (node (node (lf 981886983952621714) (lf 138550008840236) (lf 981886983952621714) (lf 981886983952621714)) (lf 1107986125593821334) (lf 1843417) (lf 17114833147)) (node (node (lf 6644080675) (lf 15436636262) (lf 6644080675) (lf 6644080675)) (lf 140200686117051) (lf 8265145767599913156766) (lf 3252619))) (node (node (node (lf 9887797121270329483268) (lf 3539287) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1053944579064422562) (lf 1794243) (lf 1908967)) (node (node (lf 12147925125) (lf 1597447) (lf 12147925125) (lf 12147925125)) (lf 12550840499) (lf 12544200348022960848916) (lf 1007667)) (node (node (lf 8117288054694580748428) (lf 102266795671606) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1548349) (lf 53332555817045) (lf 141304224768237)) (node (node (lf 29140078338053) (lf 17046683727) (lf 29140078338053) (lf 29140078338053)) (lf 9371810785588751483038) (lf 141302345474265) (lf 3277079))) (node (node (node (lf 1187975) (lf 3539301) (lf 1187975) (lf 1187975)) (lf 103915728511117) (lf 13758931085) (lf 1941613)) (node (node (lf 12282224791) (lf 15436144742) (lf 12282224791) (lf 12282224791)) (lf 11363446580124630417428) (lf 1761367) (lf 2056371)) (node (node (lf 14966595743) (lf 13893058618) (lf 14966595743) (lf 14966595743)) (lf 103916399665309) (lf 121510733455517) (lf 2089087)) (node (node (lf 15369281669) (lf 139653010145376) (lf 15369281669) (lf 15369281669)) (lf 1153027620231053472) (lf 15772459235) (lf 3244331)))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (lf 11879637157) (lf 14295801989) (lf 9003074085041039229124)) (node (node (lf 1543675923) (lf 3449251) (lf 1543675923) (lf 1543675923)) (lf 16040468655) (lf 15101206733) (lf 1957999)) (node (node (lf 50031738724379) (lf 98967589650476) (lf 50031738724379) (lf 50031738724379)) (lf 11437260579666835947558) (lf 5973401685) (lf 852024)) (node (node (lf 15100813469) (lf 1695811) (lf 15100813469) (lf 15100813469)) (lf 9298023808193998979228) (lf 69825498701911) (lf 141304359002305))) (node (node (node (lf 13221666949) (lf 3244369) (lf 13221666949) (lf 13221666949)) (lf 129204361732267) (lf 127557846040772) (lf 9076870068535266394278)) (node (node (lf 46731190509573) (lf 3539327) (lf 46731190509573) (lf 46731190509573)) (lf 11879686289) (lf 14430134419) (lf 7449944145)) (node (node (lf 33537319477269) (lf 12886376500) (lf 33537319477269) (lf 33537319477269)) (lf 1531963) (lf 6376087579) (lf 17114816747)) (node (node (lf 12013838499) (lf 14227767375) (lf 12013838499) (lf 12013838499)) (lf 140200686117039) (lf 53332690018385) (lf 3449251))) (node (node (node (lf 112710479126669) (lf 3277151) (lf 112710479126669) (lf 112710479126669)) (lf 33538393350181) (lf 1679437) (lf 7449960491)) (node (node (lf 117108525670533) (lf 1695751) (lf 117108525670533) (lf 117108525670533)) (lf 12282388643) (lf 121510330785941) (lf 1666398938913718322)) (node (node (lf 8117414157133615890572) (lf 12214460470) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 33539064438813) (lf 68725987057749) (lf 139105067180221)) (node (node (lf 10773348923200854310916) (lf 125358553464916) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 106115691421857) (lf 9445746397716005191888) (lf 3522845))) (node (node (node (lf 1433735) (lf 3457383) (lf 1433735) (lf 1433735)) (lf 6936768500368374268044) (lf 8707854109071898083468) (lf 7315693613)) (node (node (lf 118209782145171) (lf 94568469331996) (lf 118209782145171) (lf 118209782145171)) (lf 103915996995733) (lf 12617996333166656897094) (lf 9224480056518695862450)) (node (node (lf 12819095703) (lf 125356808634426) (lf 12819095703) (lf 12819095703)) (lf 139100906021021) (lf 123709890928797) (lf 1720444884831944766)) (node (node (lf 125906229436549) (lf 138553901154406) (lf 125906229436549) (lf 125906229436549)) (lf 581699) (lf 15772442787) (lf 3178801)))) (node (node (node (node (lf 1335443) (lf 3227973) (lf 1335443) (lf 1335443)) (lf 11812520100) (lf 8412670172895966150788) (lf 9003074083391570215076)) (node (node (lf 10403094675) (lf 3391869) (lf 10403094675) (lf 10403094675)) (lf 12819226791) (lf 1008921229322190992) (lf 7449927727)) (node (node (lf 120407194837147) (lf 13087637548) (lf 120407194837147) (lf 120407194837147)) (lf 11437260579116744491030) (lf 14564384981) (lf 8523849851)) (node (node (lf 12953329809) (lf 14228676692) (lf 12953329809) (lf 12953329809)) (lf 69823216705583) (lf 123710025195735) (lf 141304291885248))) (node (node (node (lf 188423) (lf 3391829) (lf 188423) (lf 188423)) (lf 102816082649251) (lf 876623) (lf 9076870067985174806694)) (node (node (lf 12147925139) (lf 11543830572) (lf 12147925139) (lf 12147925139)) (lf 1466419) (lf 51133264076883) (lf 1657385143260479568)) (node (node (lf 85837127663781805736230924) (lf 13893009460) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 94905178124557991190806554) (lf 14832853203) (lf 16846119099)) (node (node (lf 15235080355) (lf 15033172047) (lf 15235080355) (lf 15235080355)) (lf 140200551866551) (lf 12986944728738332016672) (lf 3244301))) (node (node (node (lf 774704907479523460) (lf 3408225) (lf 774704907479523460) (lf 774704907479523460)) (lf 90673421238059478307651596) (lf 5167947789) (lf 15906726115)) (node (node (lf 1237015) (lf 14228185172) (lf 1237015) (lf 1237015)) (lf 6863008549520194945170) (lf 121510330671253) (lf 2007251)) (node (node (lf 6375612447) (lf 123157516910646) (lf 6375612447) (lf 6375612447)) (lf 68723570810925) (lf 68725987057693) (lf 139104664395965)) (node (node (lf 99517413499043) (lf 123159664394326) (lf 99517413499043) (lf 99517413499043)) (lf 106115557105825) (lf 9445746397715736690848) (lf 3326241))) (node (node (node (lf 1187857) (lf 3195245) (lf 1187857) (lf 1187857)) (lf 8707709974640019669132) (lf 778319) (lf 110016824868412175078228012)) (node (node (lf 14563860629) (lf 12886179868) (lf 14563860629) (lf 14563860629)) (lf 846776247694688404) (lf 122610110881943) (lf 16443547861)) (node (node (lf 53328528793629) (lf 1572931) (lf 53328528793629) (lf 53328528793629)) (lf 106115557073053) (lf 139103053717709) (lf 141304358887615)) (node (lf 56628540203047) (lf 1630403) (lf 57731139264549) (lf 3424565)))) (node (node (node (node (lf 1089541) (lf 3293511) (lf 1089541) (lf 1089541)) (lf 15570698406) (lf 15503909063) (lf 61029808365639)) (node (node (lf 12013723795) (lf 3506557) (lf 12013723795) (lf 12013723795)) (lf 1450033) (lf 5704933395) (lf 131407411994799)) (node (node (lf 120409073868947) (lf 117659287601196) (lf 120409073868947) (lf 120409073868947)) (lf 135801968320663) (lf 1777879) (lf 8523833451)) (node (node (lf 8265006124671624773776) (lf 15033983072) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 11732412989545260630046) (lf 140202833862815) (lf 3162371))) (node (node (node (lf 1368199) (lf 3359063) (lf 1368199) (lf 1368199)) (lf 837765199746654370) (lf 1794253) (lf 860263)) (node (node (lf 117110136283283) (lf 12214919222) (lf 117110136283283) (lf 117110136283283)) (lf 3691405331) (lf 48933972254741) (lf 1657385142991847472)) (node (node (lf 121506572181645) (lf 125356405981236) (lf 121506572181645) (lf 121506572181645)) (lf 9224227824150620029082) (lf 16846151899) (lf 1711436586065690684)) (node (node (lf 1351717) (lf 15435874383) (lf 1351717) (lf 1351717)) (lf 140200551833759) (lf 123710025212065) (lf 3260687))) (node (node (node (lf 647185) (lf 3375461) (lf 647185) (lf 647185)) (lf 95119232770189) (lf 15906513101) (lf 16846282987)) (node (node (lf 10256777031044682629126) (lf 15033491552) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 33538930286613) (lf 9003002018649834406036) (lf 2023635)) (node (node (lf 6375858207) (lf 139650191573046) (lf 6375858207) (lf 6375858207)) (lf 106115557187757) (lf 123709890978005) (lf 9445872513900345000124)) (node (node (lf 11611185285) (lf 139652339056726) (lf 11611185285) (lf 11611185285)) (lf 869299194305052832) (lf 7181475939) (lf 3211559))) (node (node (node (lf 10805715085) (lf 3441009) (lf 10805715085) (lf 10805715085)) (lf 7449485359) (lf 1827023) (lf 139104127590605)) (node (node (lf 118757994446996) (lf 13892812828) (lf 118757994446996) (lf 118757994446996)) (lf 9002857884217955877012) (lf 9076798002144061571270) (lf 17114783959)) (node (node (lf 10805829789) (lf 14228652116) (lf 10805829789) (lf 10805829789)) (lf 139100905971885) (lf 9298167940976811344076) (lf 140203773386943)) (node (lf 12282290339) (lf 55531042086981) (lf 13134568226422340206628) (lf 3359031))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3440955) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875298467) (lf 14295867589) (lf 134705812644037)) (node (node (lf 14027202705) (lf 3424627) (lf 14027202705) (lf 14027202705)) (lf 11879702699) (lf 5436448785) (lf 1067481769849749676)) (node (node (lf 17044376608787) (lf 126454307012636) (lf 17044376608787) (lf 17044376608787)) (lf 31339772796951) (lf 9076798001593970114710) (lf 1144050110474928310)) (node (node (lf 123708011454623) (lf 16913006716) (lf 123708011454623) (lf 123708011454623)) (lf 9298023808194401697948) (lf 9298167940976408625308) (lf 9445881518900173848766))) (node (node (node (lf 11074117765) (lf 3342667) (lf 11074117765) (lf 11074117765)) (lf 58827831877675) (lf 127557309087940) (lf 131407277777095)) (node (node (lf 29139004465171) (lf 3441023) (lf 29139004465171) (lf 29139004465171)) (lf 106114751783085) (lf 14698586323) (lf 1144045712696787118)) (node (node (lf 1286173) (lf 139649520484396) (lf 1286173) (lf 1286173)) (lf 1107989974220062870) (lf 1794139) (lf 16980599019)) (node (node (lf 2886000675) (lf 16912449603) (lf 2886000675) (lf 2886000675)) (lf 106115691372719) (lf 9371954918371161129118) (lf 3293443))) (node (node (node (lf 86321394720901) (lf 3359067) (lf 86321394720901) (lf 86321394720901)) (lf 1417261) (lf 1925315) (lf 1908965)) (node (node (lf 14295408773) (lf 1105987) (lf 14295408773) (lf 14295408773)) (lf 12148170915) (lf 12544200349672429617172) (lf 811091)) (node (node (lf 8117414157133615939732) (lf 12886392886) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064504365) (lf 68725987057755) (lf 141304224768221)) (node (node (lf 55528894341157) (lf 17047347326) (lf 55528894341157) (lf 55528894341157)) (lf 9371810785588483047582) (lf 141302345474257) (lf 3326231))) (node (node (node (lf 1302673) (lf 3359079) (lf 1302673) (lf 1302673)) (lf 130304812916909) (lf 15906611405) (lf 8389501035)) (node (node (lf 14429708439) (lf 16912449543) (lf 14429708439) (lf 14429708439)) (lf 11363464594523139899412) (lf 52232775721043) (lf 1859795)) (node (node (lf 10671579287) (lf 116560715481146) (lf 10671579287) (lf 10671579287)) (lf 139100906021045) (lf 139103053766813) (lf 69827243663423)) (node (node (lf 99517413499013) (lf 126459138850916) (lf 99517413499013) (lf 99517413499013)) (lf 1153027620096835744) (lf 15369789603) (lf 3309867)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (lf 15637733541) (lf 15369543813) (lf 9003074085041039229092)) (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (lf 11745452199) (lf 14027432081) (lf 7449960551)) (node (node (lf 10404368998033204142098) (lf 100067101294636) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437260579666835947542) (lf 6510288983) (lf 720952)) (node (node (lf 106113677893777) (lf 1597519) (lf 106113677893777) (lf 106113677893777)) (lf 1564735) (lf 53332690001951) (lf 141304358772929))) (node (node (node (lf 13221798021) (lf 3342673) (lf 13221798021) (lf 13221798021)) (lf 102815948431523) (lf 647245) (lf 8781695141208057757862)) (node (node (lf 46732801187861) (lf 10469212167) (lf 46732801187861) (lf 46732801187861)) (lf 106114751766673) (lf 14698569875) (lf 7449944113)) (node (node (lf 51131384602653) (lf 12080144436) (lf 51131384602653) (lf 51131384602653)) (lf 94905178124558541550665770) (lf 6107586587) (lf 17114816731)) (node (node (lf 15235063971) (lf 14228774996) (lf 15235063971) (lf 15235063971)) (lf 140200686117023) (lf 12986944728738600517712) (lf 3514795))) (node (node (node (lf 112711552868493) (lf 3318163) (lf 112711552868493) (lf 112711552868493)) (lf 59926672416805) (lf 5436448837) (lf 7181459499)) (node (node (lf 117110136348821) (lf 1105999) (lf 117110136348821) (lf 117110136348821)) (lf 12282388627) (lf 121510599237829) (lf 2023669)) (node (node (lf 1302559) (lf 13893025846) (lf 1302559) (lf 1302559)) (lf 68723570860077) (lf 53332555767837) (lf 141304224653533)) (node (node (lf 11611185315) (lf 126458065109076) (lf 11611185315) (lf 11611185315)) (lf 141300197744829) (lf 8302034753247350751392) (lf 3178785))) (node (node (node (lf 1433759) (lf 3506535) (lf 1433759) (lf 1433759)) (lf 8707709976289488486564) (lf 1695823) (lf 8389501005)) (node (node (lf 118209782210711) (lf 98966515908636) (lf 118209782210711) (lf 118209782210711)) (lf 103915996881045) (lf 12617996333166656897046) (lf 16980549861)) (node (node (lf 14966579351) (lf 126456320278586) (lf 14966579351) (lf 14966579351)) (lf 106115557138605) (lf 139103322218701) (lf 1720444884026638398)) (node (node (lf 8412526040113556504708) (lf 139653412798566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 680003) (lf 1876069) (lf 3326257)))) (node (node (node (node (lf 1597587) (lf 3162439) (lf 1597587) (lf 1597587)) (lf 127555161342116) (lf 1630279) (lf 9003074085041038983332)) (node (node (lf 12013707411) (lf 3416479) (lf 12013707411) (lf 12013707411)) (lf 16040452263) (lf 1728595) (lf 8523735087)) (node (node (lf 102814874558611) (lf 11543371820) (lf 102814874558611) (lf 102814874558611)) (lf 100617327796375) (lf 14564384981) (lf 8389615723)) (node (node (lf 15100813457) (lf 14362001475) (lf 15100813457) (lf 15100813457)) (lf 69823216705567) (lf 140202833862875) (lf 1157564759124213952))) (node (node (node (lf 319495) (lf 3424597) (lf 319495) (lf 319495)) (lf 129204361715875) (lf 12175328519692063703106) (lf 1908841)) (node (node (lf 14295408787) (lf 12080021511) (lf 14295408787) (lf 14295408787)) (lf 3691421747) (lf 48933972369477) (lf 1657385143260479536)) (node (node (lf 121506572230805) (lf 116560312827956) (lf 121506572230805) (lf 121506572230805)) (lf 105015911211163) (lf 16846135515) (lf 2072701)) (node (node (lf 12013887651) (lf 15034081376) (lf 12013887651) (lf 12013887651)) (lf 140200551866543) (lf 12986944727638820388896) (lf 3162383))) (node (node (node (lf 918820095555379332) (lf 3440993) (lf 918820095555379332) (lf 918820095555379332)) (lf 90673421238059478307602444) (lf 100344827939109294114897932) (lf 16846266603)) (node (node (lf 47832446984211) (lf 14362001415) (lf 47832446984211) (lf 47832446984211)) (lf 1482805) (lf 134705007206549) (lf 2007219)) (node (node (lf 6375596059) (lf 125356540198966) (lf 6375596059) (lf 6375596059)) (lf 68723570810909) (lf 51132995575837) (lf 139104127525053)) (node (node (lf 125905692565667) (lf 125358687682646) (lf 125905692565667) (lf 125905692565667)) (lf 141300197728433) (lf 9445746396616225063072) (lf 3178789))) (node (node (node (lf 3288604689) (lf 3285391) (lf 3288604689) (lf 3288604689)) (lf 8707709976289488437388) (lf 909391) (lf 139104127639781)) (node (node (lf 14563942551) (lf 10469531676) (lf 14563942551) (lf 14563942551)) (lf 1098981675319574692) (lf 122609976631447) (lf 16443547829)) (node (node (lf 53328528777233) (lf 1597632) (lf 53328528777233) (lf 53328528777233)) (lf 139101174472877) (lf 121510330736797) (lf 141304358756543)) (node (lf 10846928735012479320070) (lf 1728707) (lf 59930430971973) (lf 3473717)))) (node (node (node (node (lf 2483200005) (lf 3342663) (lf 2483200005) (lf 2483200005)) (lf 15570698404) (lf 8486466157489704943750) (lf 13208364209916567371846)) (node (node (lf 14161207443) (lf 3539325) (lf 14161207443) (lf 14161207443)) (lf 3288719405) (lf 6107619411) (lf 140203773485231)) (node (node (lf 837756402579759250) (lf 123156845821996) (lf 837756402579759250) (lf 837756402579759250)) (lf 855784546461073558) (lf 15101272277) (lf 8523833435)) (node (node (lf 1335331) (lf 15301640259) (lf 1335331) (lf 1335331)) (lf 106115691405495) (lf 140202699612375) (lf 3187075))) (node (node (node (lf 1630343) (lf 3408215) (lf 1630343) (lf 1630343)) (lf 1053937981860438178) (lf 1925325) (lf 860261)) (node (node (lf 10537312389) (lf 12483354682) (lf 10537312389) (lf 10537312389)) (lf 3959840803) (lf 12544200349672429731908) (lf 1657384043480219696)) (node (node (lf 121508719730837) (lf 126455917625396) (lf 121508719730837) (lf 121508719730837)) (lf 9224227824150619963546) (lf 14967070875) (lf 1711436586065559612)) (node (node (lf 29140078338083) (lf 15436734566) (lf 29140078338083) (lf 29140078338083)) (lf 7084410014100092207262) (lf 141302345490641) (lf 3326223))) (node (node (node (lf 647199) (lf 3391845) (lf 647199) (lf 647199)) (lf 130303739125925) (lf 14027432077) (lf 16040943787)) (node (node (lf 10671546515) (lf 15301640199) (lf 10671546515) (lf 10671546515)) (lf 31339638464533) (lf 9002984002601856041108) (lf 2023603)) (node (node (lf 10805829787) (lf 12886425658) (lf 10805829787) (lf 10805829787)) (lf 106115557187741) (lf 139103322218715) (lf 9445872513899808129212)) (node (node (lf 15369347237) (lf 125359358771296) (lf 15369347237) (lf 15369347237)) (lf 1153027620231151792) (lf 7181492323) (lf 3227943))) (node (node (node (lf 11879456909) (lf 3457393) (lf 11879456909) (lf 11879456909)) (lf 3154468903) (lf 1958095) (lf 139104127590573)) (node (node (lf 14496743572) (lf 116558702215196) (lf 14496743572) (lf 14496743572)) (lf 1098981675319459988) (lf 8191327264458147414166) (lf 17114783927)) (node (node (lf 106113677910173) (lf 14362869846) (lf 106113677910173) (lf 106113677910173)) (lf 139100905971869) (lf 8265136760400524181660) (lf 9445881521099734106334)) (node (lf 15503515811) (lf 46734412128261) (lf 13134550210374361710628) (lf 3408183))))) (node (node (node (node (node (lf 1106053) (lf 3522875) (lf 1106053) (lf 1106053)) (lf 127005875364007) (lf 15369609413) (lf 130307497435301)) (node (node (lf 936845490254913676) (lf 3506547) (lf 936845490254913676) (lf 936845490254913676)) (lf 11879702695) (lf 6510223377) (lf 1135037413930401964)) (node (node (lf 32437673631771) (lf 138548935098396) (lf 32437673631771) (lf 32437673631771)) (lf 34638441930791) (lf 1777753) (lf 7047159865)) (node (node (lf 10805813393) (lf 17047224446) (lf 10805813393) (lf 10805813393)) (lf 9298023808194401632412) (lf 1826911) (lf 9408965512754617893054))) (node (node (node (lf 13221601413) (lf 3490125) (lf 13221601413) (lf 13221601413)) (lf 10994736874783114616866) (lf 127557845958852) (lf 131407143297191)) (node (node (lf 46732801122323) (lf 3473791) (lf 46732801122323) (lf 46732801122323)) (lf 12953460911) (lf 14295916691) (lf 7449976937)) (node (node (lf 18143888236557) (lf 100067638165556) (lf 18143888236557) (lf 18143888236557)) (lf 9076653868811560468630) (lf 6241869907) (lf 16980599003)) (node (node (lf 11208532131) (lf 16913031292) (lf 11208532131) (lf 11208532131)) (lf 106115691372703) (lf 9371950412022486253726) (lf 3326211))) (node (node (node (lf 95117487743109) (lf 3211615) (lf 95117487743109) (lf 95117487743109)) (lf 26941055131685) (lf 1925339) (lf 1925227)) (node (node (lf 14295670933) (lf 1597575) (lf 14295670933) (lf 14295670933)) (lf 12148170899) (lf 121510599237843) (lf 811059)) (node (node (lf 8117414157133615939724) (lf 12214362166) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 33539064504349) (lf 51133398294557) (lf 141304224768189)) (node (node (lf 55528357404677) (lf 117661971955796) (lf 55528357404677) (lf 55528357404677)) (lf 9371806279240076607646) (lf 123709890896033) (lf 3195163))) (node (node (node (lf 1433745) (lf 3408231) (lf 1433745) (lf 1433745)) (lf 103915460010125) (lf 14832738445) (lf 68726792478821)) (node (node (lf 14429905047) (lf 16912539772) (lf 14429905047) (lf 14429905047)) (lf 11363464596172608667668) (lf 48934106587207) (lf 1859763)) (node (node (lf 12819095707) (lf 117660227125306) (lf 12819095707) (lf 12819095707)) (lf 103916399599773) (lf 123709890928845) (lf 1720444884832075870)) (node (node (lf 125906229502117) (lf 138553766936676) (lf 125906229502117) (lf 125906229502117)) (lf 1597507) (lf 15772475619) (lf 3375405)))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 1204359) (lf 1204359)) (lf 15637815463) (lf 125908377247941) (lf 8707908163813707907236)) (node (node (lf 82814444134824463330082835) (lf 3219847) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819226795) (lf 123709085556881) (lf 8523735147)) (node (node (lf 87421711769747) (lf 102266124582956) (lf 87421711769747) (lf 87421711769747)) (lf 11437233557518980268054) (lf 6510288981) (lf 6980042808)) (node (node (lf 123705863938193) (lf 1695939) (lf 123705863938193) (lf 123705863938193)) (lf 34638576148527) (lf 69825498701855) (lf 141304224555201))) (node (node (node (lf 882795696851353733) (lf 3342675) (lf 882795696851353733) (lf 882795696851353733)) (lf 129204227498147) (lf 745549) (lf 9076843046387410583718)) (node (node (lf 46732801122309) (lf 10470088732) (lf 46732801122309) (lf 46732801122309)) (lf 12953460881) (lf 8043744303020015894674) (lf 7315726417)) (node (node (lf 51131384569877) (lf 13087703092) (lf 51131384569877) (lf 51131384569877)) (lf 94905178124558541550665754) (lf 104576584825608357357961242) (lf 17114816699)) (node (node (lf 11476983971) (lf 14362001487) (lf 11476983971) (lf 11476983971)) (lf 105015911309487) (lf 12986944728738600517664) (lf 3547567))) (node (node (node (lf 95118293049477) (lf 3342687) (lf 95118293049477) (lf 95118293049477)) (lf 59927477755949) (lf 6241787981) (lf 109412288176133265261609002)) (node (node (lf 117110136283269) (lf 1695879) (lf 117110136283269) (lf 117110136283269)) (lf 12550824099) (lf 121510599237781) (lf 2056437)) (node (node (lf 2214846487) (lf 116560447045686) (lf 2214846487) (lf 2214846487)) (lf 68723570860061) (lf 68725987057741) (lf 141304224653501)) (node (node (lf 12148056227) (lf 138552693194836) (lf 12148056227) (lf 12148056227)) (lf 141300197744817) (lf 9445746397716005191840) (lf 3211553))) (node (node (node (lf 1695903) (lf 3539303) (lf 1695903) (lf 1695903)) (lf 8707655931444491223180) (lf 663631) (lf 8389500973)) (node (node (lf 7896026205551422750854) (lf 100066027552796) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 134702859460773) (lf 12617969311018801217558) (lf 16980549845)) (node (node (lf 14966841503) (lf 138550948364346) (lf 14966841503) (lf 14966841503)) (lf 106115557138589) (lf 123709890863261) (lf 141304358985951)) (node (node (lf 1368103) (lf 139654889193596) (lf 1368103) (lf 1368103)) (lf 811075) (lf 59930430972003) (lf 3375413)))) (node (node (node (node (lf 1597603) (lf 3211591) (lf 1597603) (lf 1597603)) (lf 127555161342116) (lf 12027664488512300269574) (lf 1892455)) (node (node (lf 14161191059) (lf 3441021) (lf 14161191059) (lf 14161191059)) (lf 16040583343) (lf 5839167571) (lf 69826438291503)) (node (node (lf 120407060603027) (lf 13892943916) (lf 120407060603027) (lf 120407060603027)) (lf 105015642742935) (lf 15101272279) (lf 8389615707)) (node (node (lf 15101075617) (lf 14362894422) (lf 15101075617) (lf 15101075617)) (lf 69823216672815) (lf 140202833862871) (lf 141304291655872))) (node (node (node (lf 581639) (lf 3473749) (lf 581639) (lf 581639)) (lf 129205167055019) (lf 1695949) (lf 7047274597)) (node (node (lf 99516339626131) (lf 12080701492) (lf 99516339626131) (lf 99516339626131)) (lf 3959857203) (lf 51133264076869) (lf 13577299093589848621104)) (node (node (lf 121506572230797) (lf 117659824472116) (lf 121506572230797) (lf 121506572230797)) (lf 7010609527555859234970) (lf 14832853147) (lf 68726792364093)) (node (node (lf 15235113123) (lf 15301640271) (lf 15235113123) (lf 15235113123)) (lf 140200551866527) (lf 123710025212121) (lf 3211535))) (node (node (node (lf 918828891648401540) (lf 3490145) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318390292645) (lf 14027432133) (lf 15906726059)) (node (node (lf 47832447049751) (lf 14362402902) (lf 47832447049751) (lf 47832447049751)) (lf 31339638579221) (lf 9003002018649834406084) (lf 2056439)) (node (node (lf 4228112407) (lf 126456051843126) (lf 4228112407) (lf 4228112407)) (lf 68723570745373) (lf 68725718556701) (lf 9445872513900345131228)) (node (node (lf 125906229436579) (lf 126458199326806) (lf 125906229436579) (lf 125906229436579)) (lf 141300197728417) (lf 1859683) (lf 3195173))) (node (node (node (lf 5436088337) (lf 3375473) (lf 5436088337) (lf 5436088337)) (lf 1433647) (lf 1712335) (lf 130307900350637)) (node (node (lf 10738647188) (lf 13087506460) (lf 10738647188) (lf 10738647188)) (lf 1098981675319574676) (lf 118211661586583) (lf 16443416757)) (node (node (lf 1297054836638056464) (lf 1572943) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 139101174472861) (lf 139103053717661) (lf 140204578824383)) (node (lf 10847144907794593103878) (lf 1859779) (lf 57731139018789) (lf 3506485)))) (node (node (node (node (lf 4630683653) (lf 3162443) (lf 4630683653) (lf 4630683653)) (lf 1400875) (lf 15638077637) (lf 13208364209916567371814)) (node (node (lf 14161240211) (lf 3359103) (lf 14161240211) (lf 14161240211)) (lf 3288702993) (lf 6107586579) (lf 140203773452463)) (node (node (lf 981871590655615122) (lf 125355869110316) (lf 981871590655615122) (lf 981871590655615122)) (lf 1107989974220161190) (lf 15101272277) (lf 8523833403)) (node (node (lf 2617548835) (lf 15302418532) (lf 2617548835) (lf 2617548835)) (lf 106115691405487) (lf 140202699612319) (lf 3195139))) (node (node (node (lf 1155085) (lf 3424599) (lf 1155085) (lf 1155085)) (lf 1053944579064430763) (lf 1794255) (lf 15638257893)) (node (node (lf 12147990677) (lf 1572871) (lf 12147990677) (lf 12147990677)) (lf 3959840787) (lf 12544200349672429731860) (lf 1007715)) (node (node (lf 121508719730829) (lf 138550545711156) (lf 121508719730829) (lf 121508719730829)) (lf 9224218816401005428890) (lf 9224371956933029675162) (lf 14020088513050138345532)) (node (node (lf 55528357404707) (lf 16912449615) (lf 55528357404707) (lf 55528357404707)) (lf 9371810785588751548590) (lf 123710025113761) (lf 3424531))) (node (node (node (lf 647215) (lf 3424613) (lf 647215) (lf 647215)) (lf 130303739125901) (lf 14832738501) (lf 15772442795)) (node (node (lf 12282159251) (lf 15301927012) (lf 12282159251) (lf 12282159251)) (lf 11363464596172608782372) (lf 9003002017000365523092) (lf 2056419)) (node (node (lf 10805829783) (lf 13087752250) (lf 10805829783) (lf 10805829783)) (lf 139101174472891) (lf 123709890977949) (lf 9335178535360133824700)) (node (node (lf 12148056197) (lf 126458870415456) (lf 12148056197) (lf 12148056197)) (lf 1153027620231151776) (lf 6913024035) (lf 3309863))) (node (node (node (lf 14026940557) (lf 3482023) (lf 14026940557) (lf 14026940557)) (lf 7449468971) (lf 1712209) (lf 139104127393965)) (node (node (lf 14496825494) (lf 117658213859356) (lf 14496825494) (lf 14496825494)) (lf 1499191) (lf 9076798002144061571222) (lf 16577781975)) (node (node (lf 123705863954589) (lf 15033958496) (lf 123705863954589) (lf 123705863954589)) (lf 139100905906333) (lf 9298167940976811344028) (lf 9445881521099734106302)) (node (lf 12282355879) (lf 55531042021381) (lf 13134568226422339960868) (lf 3424567))))) (node (node (node (node (node (lf 1204357) (lf 3277119) (lf 1204357) (lf 1204357)) (lf 8486322024707295297670) (lf 15369674949) (lf 134705543946405)) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (lf 12819243183) (lf 12396644407632502292496) (lf 1135037413527748780)) (node (node (lf 32437539397651) (lf 139648446742556) (lf 32437539397651) (lf 32437539397651)) (lf 34638441930775) (lf 53332287348821) (lf 852056)) (node (node (lf 12953329821) (lf 647235) (lf 12953329821) (lf 12953329821)) (lf 9298010295745849426076) (lf 69825498701915) (lf 141304359002337))) (node (node (node (lf 11074183301) (lf 3178833) (lf 11074183301) (lf 11074183301)) (lf 102816082665643) (lf 127557846040774) (lf 9076870068535266394310)) (node (node (lf 29139004465157) (lf 3506559) (lf 29139004465157) (lf 29139004465157)) (lf 12953460909) (lf 14698602707) (lf 7449976913)) (node (node (lf 18143888187405) (lf 102266661453876) (lf 18143888187405) (lf 18143888187405)) (lf 3825655861) (lf 6241869851) (lf 16980598971)) (node (node (lf 11476967587) (lf 17047249022) (lf 11476967587) (lf 11476967587)) (lf 140200686117047) (lf 1843297) (lf 3350935))) (node (node (node (lf 95118293082253) (lf 3244383) (lf 95118293082253) (lf 95118293082253)) (lf 59926403964965) (lf 1053962173398220994) (lf 7449960547)) (node (node (lf 99516339626117) (lf 647175) (lf 99516339626117) (lf 99516339626117)) (lf 12550856883) (lf 119311307530437) (lf 679987)) (node (node (lf 8117414155484147122316) (lf 13087719478) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723570860085) (lf 53332555767885) (lf 139105067180253)) (node (node (lf 55528894275589) (lf 123159530176596) (lf 55528894275589) (lf 55528894275589)) (lf 106115691421873) (lf 141302345474209) (lf 3244315))) (node (node (node (lf 1302663) (lf 3424615) (lf 1302663) (lf 1302663)) (lf 130303739076749) (lf 15906480269) (lf 8389501029)) (node (node (lf 100615985488019) (lf 17046757502) (lf 100615985488019) (lf 100615985488019)) (lf 103915996995749) (lf 52232775721031) (lf 1728691)) (node (node (lf 14966579355) (lf 123157785346106) (lf 14966579355) (lf 14966579355)) (lf 139100906021037) (lf 139103322218709) (lf 1720444884832075838)) (node (node (lf 125905692565637) (lf 139653278580836) (lf 125905692565637) (lf 125905692565637)) (lf 565315) (lf 15504007331) (lf 3522861)))) (node (node (node (node (lf 1335431) (lf 3195205) (lf 1335431) (lf 1335431)) (lf 15637815461) (lf 125908377182341) (lf 9003056068993060733092)) (node (node (lf 10134659219) (lf 3375485) (lf 10134659219) (lf 10134659219)) (lf 16040452267) (lf 15101206673) (lf 8523735143)) (node (node (lf 102815008792731) (lf 12886310956) (lf 102815008792731) (lf 102815008792731)) (lf 11437260579666835849238) (lf 123709622509781) (lf 2056315)) (node (node (lf 123708011454621) (lf 14227767363) (lf 123708011454621) (lf 123708011454621)) (lf 69823216705591) (lf 105784551419033653416149022) (lf 141304291885280))) (node (node (node (lf 1105927) (lf 3375445) (lf 1105927) (lf 1105927)) (lf 129205167038635) (lf 745551) (lf 9076870068535266164902)) (node (node (lf 10537312403) (lf 11543085063) (lf 10537312403) (lf 10537312403)) (lf 864788446912544912) (lf 1744981) (lf 7047094321)) (node (node (lf 85837127663781805736280084) (lf 12080242740) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 94905178115550791936065562) (lf 14967087323) (lf 16846250171)) (node (node (lf 12013854883) (lf 14362992726) (lf 12013854883) (lf 12013854883)) (lf 105015911309471) (lf 12986944728738600452128) (lf 3383707))) (node (node (node (lf 112711552966797) (lf 3375457) (lf 112711552966797) (lf 112711552966797)) (lf 59927477723173) (lf 6241755205) (lf 16040960235)) (node (node (lf 7822230220957683957892) (lf 14227767303) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550824083) (lf 134704738771093) (lf 2007267)) (node (node (lf 4228128799) (lf 117659958689846) (lf 4228128799) (lf 4228128799)) (lf 33538661785629) (lf 53332555702301) (lf 141304224522429)) (node (node (lf 15369281699) (lf 139652204838996) (lf 15369281699) (lf 15369281699)) (lf 141300197744801) (lf 9445746397716005126304) (lf 3277089))) (node (node (node (lf 927837191354318982) (lf 3457387) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707709976289488486540) (lf 647239) (lf 68726792429613)) (node (node (lf 10805764245) (lf 102265050841116) (lf 10805764245) (lf 10805764245)) (lf 134702859460757) (lf 12617996333166656798742) (lf 16980549813)) (node (node (lf 1318945) (lf 139650460008506) (lf 1318945) (lf 1318945)) (lf 139101174472885) (lf 139103322218653) (lf 141304358887647)) (node (lf 56628540137507) (lf 1614019) (lf 57731139264581) (lf 3391797)))) (node (node (node (node (lf 873787397950718084) (lf 3227975) (lf 873787397950718084) (lf 873787397950718084)) (lf 15570616484) (lf 12027736546106338197510) (lf 61029942616103)) (node (node (lf 10403111059) (lf 3473789) (lf 10403111059) (lf 10403111059)) (lf 8781505959783715651750) (lf 6107603027) (lf 140203773485287)) (node (node (lf 120409073885339) (lf 116559775957036) (lf 120409073885339) (lf 120409073885339)) (lf 135802505322647) (lf 15101272279) (lf 8389615675)) (node (node (lf 123708011454609) (lf 15033172035) (lf 123708011454609) (lf 123708011454609)) (lf 69823216672799) (lf 123710025162911) (lf 141304157438144))) (node (node (node (lf 1237127) (lf 3490133) (lf 1237127) (lf 1237127)) (lf 129205167022243) (lf 1679555) (lf 7047274597)) (node (node (lf 117108525670547) (lf 12214255623) (lf 117108525670547) (lf 117108525670547)) (lf 3959873587) (lf 51133264076821) (lf 1657385143260282928)) (node (node (lf 121508719763613) (lf 123157382692916) (lf 121508719763613) (lf 121508719763613)) (lf 9224227824150620029098) (lf 14967070931) (lf 1711436586065690716)) (node (node (lf 8338730055520019054755) (lf 15302516836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200551833775) (lf 123710025212113) (lf 3244303))) (node (node (node (lf 918828892453707908) (lf 3514795) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318390292621) (lf 14832771277) (lf 16040943843)) (node (node (lf 10256632915856606773254) (lf 15033171975) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 33538930286629) (lf 8117540287063797563540) (lf 2023651)) (node (node (lf 6375596055) (lf 138550679928886) (lf 6375596055) (lf 6375596055)) (lf 106115557187765) (lf 68725718491165) (lf 9445872513900345131196)) (node (node (lf 12148121765) (lf 138552827412566) (lf 12148121765) (lf 12148121765)) (lf 141300197630113) (lf 6913040483) (lf 3162407))) (node (node (node (lf 5436219409) (lf 3408241) (lf 5436219409) (lf 5436219409)) (lf 3288719399) (lf 1695943) (lf 139104127639725)) (node (node (lf 118757994446996) (lf 10469629980) (lf 118757994446996) (lf 118757994446996)) (lf 1098977826827436180) (lf 122609976533143) (lf 17114783975)) (node (node (lf 1297089471455674384) (lf 1695936) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 103915996946589) (lf 139103053652125) (lf 140204578693311)) (node (lf 11745419427) (lf 1613893) (lf 13134568226422340206660) (lf 3522869)))) (node (node (node (node (lf 4630814725) (lf 3195211) (lf 4630814725) (lf 4630814725)) (lf 32438747504683) (lf 1044953874766020804) (lf 13208337187768711561254)) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1369121227842879504) (lf 102157552558725185994768402) (lf 1144045712696983758)) (node (node (lf 981886983952629915) (lf 126455380754476) (lf 981886983952629915) (lf 981886983952629915)) (lf 1107989974220161174) (lf 1777877) (lf 8255135803)) (node (node (lf 2885984291) (lf 15435874371) (lf 2885984291) (lf 2885984291)) (lf 106115691405471) (lf 140202699579551) (lf 3227907))) (node (node (node (lf 24740957888517) (lf 3490135) (lf 24740957888517) (lf 24740957888517)) (lf 1053944578930204834) (lf 1925327) (lf 15638257893)) (node (node (lf 14295474325) (lf 1572999) (lf 14295474325) (lf 14295474325)) (lf 12282405043) (lf 12544182333624451366932) (lf 1007699)) (node (node (lf 6936696433977169445004) (lf 139650057355316) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9224227823600260169882) (lf 1810525) (lf 1711436585126035516)) (node (node (lf 55528894275619) (lf 16913129596) (lf 55528894275619) (lf 55528894275619)) (lf 9371810785588751548574) (lf 123709890961617) (lf 3211543))) (node (node (node (lf 9961593105864873607174) (lf 3457381) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 130304007577765) (lf 15906480325) (lf 9224444023324234498218)) (node (node (lf 14429642899) (lf 15435874311) (lf 14429642899) (lf 14429642899)) (lf 11363464596172608782356) (lf 9003002018649834291348) (lf 2056403)) (node (node (lf 12819112095) (lf 12482895930) (lf 12819112095) (lf 12819112095)) (lf 103916399665325) (lf 139103053766869) (lf 9445872510601273245884)) (node (node (lf 15369412773) (lf 138553498501216) (lf 15369412773) (lf 15369412773)) (lf 9445602264933595480224) (lf 15504023779) (lf 3195179))) (node (node (node (lf 11879587985) (lf 3359091) (lf 11879587985) (lf 11879587985)) (lf 7449468967) (lf 6510223437) (lf 1135037413930598604)) (node (node (lf 14496825492) (lf 123155772080156) (lf 14496825492) (lf 14496825492)) (lf 34638441930803) (lf 9076770979996205891734) (lf 16577781943)) (node (node (lf 12953329823) (lf 15302393956) (lf 12953329823) (lf 12953329823)) (lf 7084401006900703232156) (lf 9298167940976811278492) (lf 9445881521099733975230)) (node (lf 15503581351) (lf 11953868503918561476612) (lf 125909316706469) (lf 3473719))))))
set_option maxRecDepth 524288 in
private def p2483420 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18ec48085df0c5a07ec0ff8427084a123c205806f002e165c25484f895ab2eec31988f5115a142447d863b1202177c378840715aa07843074bc181c201ba527ca4f10012efe5188ba6977b128c26a4bbb8c72240a5dcc5e10c112ed6384870b0c72240c282850d0a1623ec5da88fc976f030c26d4bb5894218cc47a88ad08321bf458780df1766005c2f381fb0c592ece2048424943328645d8c40309a92ebe03f828900dd207641888910e6e1afc38a8713097a12ec21980ad08022074445880c8f371e6c40e8432975b175c2fc4bab890a1aea5d4c64108352e9e3888738974b0ad41a382e314621ce25d1c88911292e8620c8b0f0dc618b25cfc49509d52e7638e832a97371b043b44b978a922e5a5ccc293051208625cbc7a905c61b04363873b09822e5644a8b07911220ca3d4c7f10fea1ea43d58895106e2c1a5b4c2a716d12e4e1c7830a95ff065457f475b8eb61b343af4b91806e0374070801700de07e40e582a104212c4e2908b12971f124c27e4b8d970201bc08783af06712e061138b8096d7089c5b54b8b854a0f6414882189713101c3044b878d1e1ac25c2c63b0e1929fe3c48a7e9707178c305481f903e10ca5c0c3ad066d2dfe1d7806e96fb077c17b4b7b8df60c7a56cc98d15b12de6193870896ef18cc3834b75864e253a5b9c3b3076a01ba5b8c7270e5a1e3a5b7c63b12fd2db61c7898494cb0b245324b6b821e01ba5b4c1cb04212d9e286870a96cb08ac19e4b63817e15d437684a109b12c4e0c480f695b32b643218b1295d70e745754b618b121da2596c15b16592d7e3198708965b0ce419e815f16592d76150806e96b70da43ac4b598d961d625abc3b1063d2d5637184d896a7061c0c4897c96a312242e94b4f8e461c942234b4d8dda2d2e2ba83750eb12d26285870a968f0e941ec4ad58c862b525a2c769168729b44474b418f120f7459fc3a9075601ba59ec219034a086a59dc5490b652a26544886296730e6c18f4b3783f20c8259ac1fd00dd2cce115826a966314840c480fc965f0b3c1668016965b0a340374b2b839e085a594c5df0c112c9e1bc8b2583a20be2591c67b0c152c7637781d116392c8622f845d0ea92c7e1008216963b0de41794b1b8e421d5258cc6f70efd2c5e56c8425084e10142484b158a121c1a589c43508ea11dc208842096231cb419f4b0f88321bf427f4b0d8e222c2e337873895ab147c20386f115aa073c00b80b3094a136a56ac6f115a92c2638b873a960f130435f873a960b1b5419c4b038c761c22580c87d112d2bfe3c683e295fb1bc4203860e95f707e4164832095f307dc1084af783f20842170c2b3064e0b822fdc5d70c6e17ea57ac3a70df61df2579c01715e30fbc1f8842495df0f8c1ec83a70f1d2bb6134826b08ce014a575c39f00dd2ba642f887d10692b760fe8add07462b9e36d832295cb005c571c1f905920c6a570c28715bf057c0374add87460c6a56dc2a503fa086256cc47508ee109a3d6c7ad0f912b5e418889310ed2b562038aab0c1d2b4e152806e95a321dc42dc89310b52b3e10d8219034a07aa566c1cd05e52b2e1d0833895930b0c1794ac789461362562c427084a11542084aab8de21b8c2f18aab09b52b0e20c842695831be427e4abf8f7e2af644687c495771bbc1b782f495730b1405882f494f329e44184ab7854e075c108421583b6190c10a4ab58a3e02cc07d4ab38a9614342614ab183ae24724c8c991002d2abe284870a955b18e43844aab8166005a554c4950a1212fa553c4a5013d2a96444885c9547257445d801695431e1c4be4a9f92fe06544ed4a9d8a422a6e0ca80fc95331e342e94a97818a147c07d4a958dde1bd44e64a938c86077c10b4a918df21dea547c765151b29b44274a8b82ce0472544c89f10e92a1e1c78768950b017c21987b5111a207a541c4450afd2a062ba875894ff1c843ab485590ae215253ec5ad14f7224453cc89310a129de25084fe94eb28a443b4a7394da21d2538c2c501720bd2433c88910cd29be06e831e94db227c44e4a6b8bbe18fc3144a698b0a1d92533c1a914cb0b2c00b4a638aea1d72530c8a314bf22243fe4a5d89d6296e451883d911220f252cc1130679295e2b6855d088d29563d687f694a7128427c4a518d921cec43f8a4f913e223a526ca2f0fe9292e05984a509b129262aa873a948f06e410d4a45832601ba521c87f0d9129060878338947f032c17c4a3d8032000a51dc53f0e6d28e637a80c505f51e9e02f87a70f7528de1a88a3583860b72519c1ad040d28c65048894945f1eac41b4a2d856a0b7a515c27304de069c1204a2991262242513c89f10c5289644f87f8825f04c4097803f020e04143d8c00300be1e7444687b4808304c40978041020e1ec4511c0030f431e843cf4a218bf2287e3f98a1d90fa217a50dc2b305bd28662af8571088d285e1d383b106fd285644988309427156c2b584469423000c219879f110e2082507c5670ea928361b78756941711142c04a098f521fc2503c7170e711fbe44987ee940b1ecc44587e894070d94199826e831b1ca4395844682fb06340be806e9403069c11d89ff8886005a4fec5630aee111a0f8c1f10d2218724fdc9c50a16271a4fcc63912a927de31c89dc93eb101c26a49f38c7618e44f149f18c76254a4f7c2f305ea02c406081cd002d) (ReplayFast.packedGroup 6 0xb1c1c3813b01e930c637d831d06461b8407280e10efe14bc2d0485d8a7e31fc1938951074e1bec1a8866d0e7e2254444885d1136202c3fb8c8313b6070c31d87070bfa30c425c82e2990723644cc8c8113ee1c1c282850913a2190c072831f01f603f4532802707ae086a640c63f04020c745e88a6498ff23644cc84af0e661c2c282850913a21c2431989f70c7610644ed8427162e115c1568c350b0531f65d182de98f722ec0374c798cda30925d1c7f117461cea63bc3f7085131d632d823a891b011c639801703b20214134848d045e111a639c1cb045609a2638c2b5068e0b8a637c3270e1531b6388876898d7011c0c281488f2f25f4285879698c3222c3cc80029023221c408479797a61e5a62ec327128520de0558174906303f407f808f01d91e5e3cb897d12fe1bcc494850b0e161c1c19386330c72250c4c0881d840208623cbc97d0e660a6462e897f0de21e5c4bc850b092a15244188c61106e16ac40e8c698d521c1a41bc6cb0d9e213c44f883909d21c1c20986330c72189c4c0483185121a2414c897f0de225e42a484950a161bcc49486cd0d961b3c45f89770c86207463486610cda243c0ed82a90c1a01bc1fb84bb106220dc449885710a222642d58c3b0b0a16244ad8985076a1dfa634c5490d6e21ec43e8897106a1cfc61682d90e1520764bf86430de225e42a484950a161bcc49486cb0da61b3c4ba897108fe31a440e8893107621dc359870b0c720c9c4c0894304020c8431680d1082613b2634c6ad0e0d319e5cf85ab0b5a053424284010f9b05d4407888d0f99319636586cf18c718f43134c618d9a1b2c2c285890ef6261262fc421175210a262ec97d18b7142c5e94c598dee179c3744c578a0a1c1a62ac4ff0a02129c2d14c53854e0f6a526c2df149a12f2628c46500a5313e38b88238aa21cea219c8230865313625084da98970b041af82f898930acc1864c478db21352622c57509b1310e250851109b131062af853c95bf0c8418f829115bd30fe6168b950e7530f63978bde98770d1c5844c398dea0bdc37384da89bf0db417844d789ae1b4426f4c378daa0c7261ac18701fe2cf4619c0bb015e005a618c6c10d8a1cf4617c85f0bf130b62a484bc985710645e286270bca111a614c6bf097930063798c00984f0acc5ee4a2d868e28b2612c73d18472e5425e4c218e5e1cc42234c1f8e72307653a86ba96030aac151806e940b0a7c502805e90bf2c0442f4c1b86d60bca60cc6670e71305e3da805e982b175c30d4c1386de304606282f494331c8402489cf0a3e2862607ca1f05c530361c583e09817032c17a40498e4201244c24c0982ce04823a1c6790e85209e02f882711161eca603c0df013d3016100831c93df0a441e2404980920dbc37086cd0e42269c47389ee980718dc3834c0183be0bca5fec0e906412086410843297e7039427f4b4f812e2fca509c6dd0d9a190c30549fd81ca0c7a2f8c63f0c150126390893f0e4201244ec89fd134e270c5a787230be21c2c28689e1142626124fec7211386239c37086d5064e25644c280e515ba0c7c1d2806f03221d7e28c80fc8e8b18ec4f345f18e4201244ec85f10e82269c4e18b4f0dba1b3438486330c76279c3a1c4050c1117c639089c30e4a1b8436f86d5064e25644c280e50f1a0c7c1d285a30a3213f2024c7270e4225bc28484950ebe01244838345015617c45fe84bd0a962782024c75f0e861d143938721134e270c5a788e70e4a1b8436a89fd155e0c9c4ac80bb015e005c0fc8985063a0c840c3816907462fcc0378049028927f63af87430e8a1d0439089a713862d3c28488e7134e2614557832712b2061c0a484611802300a3afc721134e270c5a787230ebe0284055890713fa26141ba81870eb6119c0a4475f8e42269c4e18b4f0a121d7c33c8c0397a6279a3afc7210ebe279c3d5c63b16291d7e390872712de0ad43668723134e270c5a7875f0f560c9c4ac84950a12239c60083f70be212fa509ca13032a1eba600c6e10dba1b5436686110c12073c10581e106422ffe06e80168f5f14845a847ab892a142438786dd0d9a0b7c3f687f50f5e1eac43f88370d921c3455485ef0c660fdc30489e68ebf270c4d38341068a0d0c483892313fa19f43af4bfd8f1a261250cc721134e270c5a787230dbe1b3450c45f18e4e1c844b782b5134e270c5a7870f0dba1b3441788370f5e1eac43f87f50d921c1c17186330be206e44f386790c152fee0fc831c97f307b430f4bf7809e09ca5fac6df0d9a100c28884d497e7058c0904bf18816183a522c18114892fbe07280fc97db03941904beb8bbe1bf420c863d0c592d1638b838f168a1ce217dc63f04250bc617886d305f52fa6018803306192f9e2fc86bd0e712f8e374833f09462f8a5f2c337066a1cc45f1c16302392f2e2af8bca97c3227c41c4bdf858e0e6c19c4bdd86a20b725edc0910a6a04725ecc191055a0f825ebc6f317ab0d5c16082f297a718ec3834bd183c2085a5e7c161179b01fc03741d383ce074c00b4bcb894613725e4c36f14fd2f1e1b787589787177c203863d0c1d2eee37881e1081e183a5dac0e309f908e637587210bbe1a5c33986290efa197c30581fb03fe0e840ed823895ab1c245da870b11fe2eec56a8bc311f92f162c884a709f12f0e37e84190a0a18cc47c88f5115a)) (q (ReplayFast.packedGroup 6 0xe6429f83510cda1cfc45f897712e6148444a88891066190434c897b092a142441884bd17a6080437f80a112fe086407f8c81050e291234cc5210dfa10645e28c97084e30ac22385b7091e1a6464d8500885b1a3c31c87650ece1ac4359815900ee0a6c02f87bb10122134415858f085a121a650c6410c4d29a637e84190bbe189c28088078d1229a21ccc53f06a219b439f8895111220cc12384af032a14841cc8807092a142425e8c9d814203fa403c53f06a219b439f81950a422b64561889b10161fdc121873305a627644ca871101fe03f404788071416033c014802718be11f42e18457091e1a14569838715d60f8414c8c1f0c6618ec30989d295a70f741f1816915a5201e290819501fa03fc04780a1132a0d442b6855d027604cc05d8447002e201c193894f03f230f44b28c710372070c10b864313a5201e51682df12ca0ac4397823706790e6625781950a422b64403839895b31ccc21a843d0b022b6464cc0bb01fd2b0e01b8a9c900f14845788a9d0c6603943848327128d0e6629081950a7e0d44336873f1136202c3fb8891112621dc447889f113a091c16980ff01420e641938a1a87332a7407281950a4203fc336873312b222dc4a4871119321d943b3815907321acc35b863313f211f456143998716090c14c829d05360f6402f813b0f720e1c4398329100e0e6264cc6890d1e255437e8641083230ac64bc45d0849180e1d283a300dd17163c586f90b2a174422b848f031a3262157c3ef07e2107a123c2470b8a180c15745b5855a2b4a157c2af032a0e9c5ec83e1054a32542db85b5192d325637d87810efe11ec3708659063a080435042af99220aba3bcc3b7077201ba157c8bf12ee25cc37d82430e0e18cc31d863912fe26042ef8201190214846188629043229143bc82af1927123c2e84c91917e25dc37d85050a1225ec2ca80e501fa13f40c986e715bd180e3c585c10b8e180c3838b198a122fbc4bd4603917e25cc37d86330c7618e44bf89810bbe080464087710c51171612385c50f16170c64945c5848e12bc6488b19106216dc2df85c504861ccc1698c9d04861ccc1698603106331bc4a14603992a180c03188308c0711d43014c9f98de253a58ccc91048e16dc2df85c508ea090c257873305a6142464f897b11aa123c301c0ff0c062cfc15283dd02762c6264fc4570b6e16fc2e2847506a2090c29f873305a61be464e8973117e250c0c6866d064e0acc247877f0ef61cfc14a889b00de202c07187f701ee028416f4c9d8b7e171464e82ad17b20f8c07f83a102760e1a64ec5c508ea180c1528a9d006e326e071806e99332cfc3bf4c91848e090c649819519220ab41528521192d2c663c0838714161cb458c86a0992f174423c859900de325601b80fc9927250c193870b0e12141428486330c7225ec561898099231ccc169819507c20f8c1d08387027a0214301847912961744647c3270f07141438547818f061b543c0460387c20f8c1d083a907560e1c037813b0c05282e21d8a0a991b073c0f08bfe8c0700dc07a438187420f82123c733095e3224123850d0afa14fc301838119172f4c4bf438186a219b439f888f113e200445f89770a1a090c39982d3190e18cc31c89810dee177c618870b064e250c640820107160ec41dc82170c5208644ad838100de06e45d782b50e2e2e94196807b0142040409f48378c721c1a301c733095e090c641853f048e14341a88603037220dc5bb861307ee19b439f8895111220cc26182db0e15321e286870690bb1cec35f84ba8c27184c367860c906f06e42868707106e31bc4f848378c662c7c4f94603848e14343018837074e1bec383863313e618ec46e89b704020c8c56d821901c20ab403744ed892a13b241bc70b064e27c438346038a7e0d44123850d0e160c9c39984af0afa061c6448c87116e25144a4894b11722ddc336873f111e224444a889f1126222441c88511066322c30a86f70bbe30c430181cf03c2005c057885d07ee03d406880db01be01bc4a78071092a2e7c2768c2d0b16104c20b8423102611f444588370b65322e4fc8706990f091c39984af0afa061c1218c8319120e9c37d87fd0c061b3c37285e3063e00dc06e80170816190c30947fd8e6612bc1218c83191214342be8c87063e0c7401b80dd034a1ff241bc7cb106d321e37286d30e0e321c31980370c1200ac5324c89886e11042bc4c87864600e4642ca65172f02ec07a46038a1a1ccc25782431906180c22e8c848c0714fc1a8850d0e160c9c39984af0afa061c1218c830af21114220843d0e5614bc64283f7172e02843018b770c15180e1fb86d30d96180c42e83a7063e0c743c2803701ba0a4c35082030816005a42ec8b90cda1cfc44a8889106612ec24a8707129e27e442e851908322c5a642cb770c19320e2318685088a15e263fc0e101e930c60ff869d0c51217615680f504362cf406f87fd83c2005a123c24712f9160e2ef8626848f1ccc257857d030e21744d988d906a2090c29f82d31862254419382b30b060e2c1d083a90756259c0378717055a0f8c09d80f501a20c2c3fe87f91112227c40188950fda0cac39e8247184d160e39984af0afa061c4d988d917b20f841ee82a5027601bc07a80e3155e27422bec583087215f2618c3a70df62f6461881fd00de03840bf831f07ba) (ReplayFast.packedGroup 6 0x9bc13480a10cc206e45d2417d8736258445d87bb0c0504d657780ad091a04d4577897712e6295c45f80ad0a7e0e2c143817d05521de45bf898512b61c440c68b43187504d657780ad026a123609e850912f60394598413d917e25cc41b8bd318f904d60c4897712e6295c45f853f071604d41b2813d0276256c38b8c3b111e227c44e818d130a1de404285bf01fd063645f897712e61d9c344868f13021bfc10085e50c6218a45d4851717dd04d61c5818912ee25cc52b88bf0aba15b429f848d12b60ad438b83471876223c44f88010656087409a89850df61de40c68047010a09bc2e185b70c9e1dea09ac53f0aba25cc4bb88bf14ae12344ad8c3b111e227c44e87170716062409a87670cea193c328868f12fe26045e986ff040218c42828bef175218a2246c189058e1cbc1178b7f14b2123209ac71112ee25cc52b88bf0a7e04d44ad82b5068e30ec447889f10022274196832b0ece040410e868904de09ac09c804d0396299400b80dd013e1b8c36f865e990b2c0c4bf4aef990a0a9c6428371015a12bc399845115dd321639984af1936322405688bf12fa143441b89810dfe080465a82a1055201bc0bc80e1190a0c8265ac20117a625fc0ed82fa96ff0d941638b7e99672d9c4be4c8d8456005a640c63712fd31f64c0897f0dfe320261ac41913012dfe5c686d510720eb45bf48738e5e193c32a88730ef906be0d881af0dd12b0e1a9834711dd21ce36d83369063047419c413594ae08bc397826f06ca04d23e5c3d907c60e843c745c58b8a017a3d9c05f02ea17163d9888b0f9502b61238831015a21ca19dc06500c60f12056c53f095e1ccc22880ad122222c448a890b064e0acc19d88e90e162fa4284871112321714491433b864e2b0c19d4b5f8d2e1df2561c91511620a94156806f153a038c557891886770c9c45889110a422d7c61a40ad8e6612bc056852108a20b4c1938ac3128e0a9c07f8a9d011e0cec50580cf00120764010821b0422190c3208207051609b4231867e86770a9c1b8813901760f6400b833b18570a445b440ad854e02b25f4c353015631f256cc59709f1140623c84750ba102b625780ad0a01257661d889b10161fdc56a80ab14591406399852108a20b4c07f8a9d011e033c0ec8b5f043502b639984af08a202b41b883d889f713ec36c8500815b148439984af08a20b4c65580ad12ba003401b8005019e03da4aec733095e32b45058b3f15d61f5444d880b0fee2b541a980ab05be28b415989408fab14fc61d8c8d12de0d4c34cc7110e7502b6561856d0e1614241698733095e32ac1c585210a7e2b6405689471296253c4a08b3f0e2e30ec4ac888f113e22743b387090d1218cc4fc827b8dfa30aa056c5090716148429f84af0e660acc659888f1136227c40587f910021fdc1848be90e1218cc31d86390d321c5c1a3832b145a0b740cf827b015a07d40e487d9111a1f5234cc96112ba259434c896a996730ec4b0895d167e25bc38887370cce25a4658c643186932be37e84190a012b661698733195614842288ad915d532b621a843d0b0132ae2908451091e02140238045153a03fc04780ce994f31bc4854873848e21cc4858c67123521ce41882a710621ccc2578ca70afa0dc422883d88f7321cc3dc4ca988ae1242653c2a7194e1ccc257857d06e232a446c8c67117132a639984af08a2326c59f878f07c5329e39984af0afa0dc42288c8900c201941558047010a115c2bc8535027e02bc05d80170677072c59e8b6904d21904519433586761b8419a4ca58a1a14244e84ca396d609ba64fc3f708fa104c2114c9b886a10f42bc4c978e220acc63e441187de1042646c95d14ae23ba641c1230b01171628a85c498cf14346374831928620c45bc4ba38e5e111a09ac04d026a2cbc19e4b3581be13f2418c943106231ba3ddc047010918360ed85df0c191a6634c87ba906318cc45f897712e61434284897d12f61a644184a67892a12f24fbc0a101f10b5636382d5097920e618f831d01c22cd2415c71117451ff61cd838688a3061c0ca857c885b009c067439987161a243b342478a7e0d44336873f112a2224419889b10161f9c448889310a2223c44f889d1072091c12184af0e660e642be8c89190610b43fe84950a121c2c38384bd09762f4c1938633014202b416d83f7105627dc228895893ef1c442c487650d5216aa228c3e70246080437f82190532094c2288c670b1226144e188e713ce061c56d82ad190203d40b4806e905723645a989db12a2177c3068c8d01e91ff629f824707321ccc257857d085a1ff428689d10c821eea3fec53f048e0e6439984af0afa10b43fe89d116ee1eea3fec53f0e6612bc1cc82470afa10b464486410f7625ec4d788d5193e061c10086ff15b62f4c10c821713a60ab40f08a670ffa01bc0b483208f77146437e8419192e15e4298c5310a5e13e2216c3510cda1cfc448889310ee223c44f889d0f7610b4286882a885b19b446b89b113c22774388842c905720ac3838187106318e44c0482b8e161c1c193863913f227543afc0e50ebd1eee1a8866d0e7e22544448833111e227c41c84950a121c1c25e89f70c7202844c089eb030e162407a80d109d50e6629f83510cda1cfc448889310ee223c44f889d048e169c1cc88bd12ea261438887bb130218e458a842c8f77))) (q (q (ReplayFast.packedGroup 6 0x2ac159835305be1fc444488950aaa1cfc3d487090cc217cc1fb863312fe076c30940ad928602b4120825d12b608541938c6f0a0a09b461d889b10161fdc64e8a2c84db0d1c38b8327096e28b43f88889112a1c2439c86330c7618e4330897f13020aa4306840504d909ee44f8a4284bb25cc4bb88bf048209ec10a825c84f70d940278257009a1e8212ec977117e25cc1b2832700021ccc0a481450ffa045c396872f0f22111c3d78cb284830acc193825d12b6319c4be8ae50482013c637850912f609b461d888f1136227c40587f90fee1c24516863b0c7202844bf898116262fac06881ed061909b6637850912f61414633897d068e1c5c1598327117e25dc4b984b7096228b43f687f1113e222443f88950d921c2439c85d50bda18cc31c866112fe26040ed827b17d6106437e860b05261b4456c806e8483256c6338b5312fa0c9c0008c6f0a0a14244bd82411876226c40587f70e1228b431c80a11302050458984190dfa2f145a742418a1225ec4ad83470e2e0acc19384b7096228b43f687f1113e222443f88950d921c2439c85d50bda18cc31c866112fe26040ed860b17d610641368c6503fe07ec32d824095cb319c5a9897d008e123c04247938a0a0ef624785d284bb08541b288bf12ee25cc00087330f260ef43c8872d0ffa31ac0a4826704b91ff61b280af0176005c597822b066d0ef61b283bd0f8e1ff4027804d04b21e823fec365194605123e3c365008e31ac13780af017632323c9cc6712fa0c9c00087c684bb1e4c027825c8f8f22fc4bb89730e161c24282863b0ba625fc0ed8489091e09761b283bd0f26013412e87a1965e0cd419b811717451e4e1b2814516d609a21dec36504e6011c1de44518e5e0cda1dec36504e609ac5fb804d044e08ac1178b2f00de005c223810f015e036c255809e815b02b4143894300020ef41dd815f02d231bc28280fc877b0a1c45f897712e60ef41dfc2a900dd0ef61b2815f02ca05140278257009a2cbc610833c8667042c00187a10f8d02b64a1832712ee25cc00080ad077a0ccc38587730ee21414286850912fa2d4c4bd85cb0e121224319863904f626021dec943015a22fc4bb8733077a06240c28b730f250ef61b28943015a0c9c45f897712e600041de8b73008e31ac09c80af03a632121dec7330f210cce1df806b0779091e24785ca842b319c5a9413986ca051409ac33304d102b6193800118ce25f45a988bf12ee1c2c38485050b9a174c0b6848f00de18ec148821512fd00062578733048e02b409a890f11622454000857d027211443fe85c114cb0ab4152806f115f038407e47fd848e02b409a890f000204e44578733095e0b4c22883dd070e0b1c12380ad026a243c09c88af121e245445882ad0ffa20e2457c91511620ab4301413980021ccc257857d122a22c416981390b86171c2e087fd055e180c41c83d9058e0e1a3fec6ff0e02247c48c87c58a1220da157c08501fe1194010805682730004257873305a611441f087fd07c5000615787c507ae14fc0918001122a22c448882ad054a04e403780af0176038457247df8b0a13e23e2c2af0a7e048c00084af0e6611441ec813b0f8a170407f47c59236143441b891f0f6b08043208218855f14fc0918001095e1ccc22883e107ba04ec45889150e6612bc2288139855a0a9463f806e800324544588913115e0e2c1d3839b0c06248c48680710e220ad41a38c3b111e227c400889d173a0cb43b38c6d0c9209f40a9852900be1ed444687c50fbe042c0008224826b02b409a8139054e0aba075c70101d60c7a52cc6e10efd295e299852f0efd1f8664a877f03fa1b8418e42af8e6612bc656857d08a21f841f085c30b820b4c2578a3d14ae0abc2848a9d01fe039406e899518be00a406742af8e0e18cc1578a9d0852086c0158b9094af021407e80ff008a037406747e185a612bc3998451147a32b43f08602947b003401b8005019e03d23f0c733095e15f41698caa827328f40568135027222fc39984af195a15f41508a450fc128f629f80ad026a23c41a980ab0faa04e445f89730e6612bc656857d147a29140c981fd107229940ec8210947b02b409c87e18f7604f23eac6fb0e0226144bd8711092a14243e4cc230e751eee2828b18827304e4143838b026a23c40558353117e25c44b988bd0e6612bc6568a0b0afa02b412382a90ef201bc4c283af02d21c444ad87d5056a223c44d889f1016200444e87f706560cb43b38c71020e1a4c324868f033e260411286ff0f3f08043f08321110e29943cf8a3c82630d4c45f816f148a0a3461d889b10161f243fb813118e200f40dc8268827304e44ad8717056a1ccc09a82d307060e2c47880ab06a622fc4b888bd095e32b405682470a7e1eec3bc89851876223c44d889f1016200444e87f706560cb43b38c71043a067c324827d020e06e41128aed0fc2006451147bb815a1ccc25781350afa04e403280630782324433acbd312fe076c2dfcb77043504e61c5813511e20d4c056853f058e0ec44c287110e76223c44f889d0ece22fc4b9868f13021bfc10082110642072c0ec8bfe826b02b45778135054e04e2246c0e509f506364b08c7a82730dc40c783d906e2063c29f838b07c6170c2e0817d056a1c5c1a38c3b111e227c400832d0656040410e818d027203fa0c6c717027e) (ReplayFast.packedGroup 6 0x1832448c4a3188121fe28f8bb290c718dc5d6483387e22ea2402c2c7170120061618b268ffb0adc5c941f3806607ca06bc03101ad07d601981f4893f0fac24f440187ce10022c7c4710b1d0ffe1f383fe882f00d420b4415806a1052243c46d090d036601880d88ff311d465447f788f62eba3f8c6f117851f5623c8bce8f971bb45e547c785862c723ccc6f514e1124623a849081db00dc07646a3851628ca350c47b0d41081e01c82068d3f32944fd45a388f2168a256c3f3095917d623d869e8b4b11ec35145a188f2169220dc4790b410b561f8841a82fb0a3c63a413382662f6a098c47908ea17d2056c0ad000204c40be82d50f321c14284850d0a0a0b4c3e385090a0a12bc3e58a9d0faa03944d747d581fe03f404780e501c2033c4ca80270052084462f81fd0fa7123c03747cb8a0a2fbc65247c7864e12bc16988ed128225444a78555187619d44478a9d01fe256444f80df10c6033c013821b0422190c32081ed12a625543dcc68f0bae187216ac7990f7215540558ac30e0e0b54319863b0436076c4b447bb98521cea16acc3b1136225440588890fee20cc16a47b98f320c9c4768bd31202076c38388370c66240c10082128f430e9c3cfc78b07c11e6638585050a1a142456a855512ba259c4b2867512de1c440e982b317de250233ac78b0b2a17320bec131015a00041ac817d064e0f641c5839b073a0e7c1d0894b11da01bc4ac83530aaa02ac388873b111e226c44a889f1016222444e87f7106631b42c282d50a0a1434123895085ab1c1c16a8633148e0b8a0bec0010cea05f2260c6fd0832189a0bec0ad06b205f41cd83d882fb04c40be87110e161414284879911da253c1a985550156074c39d86c7112a22244198709098218cc4fc83f70f3b106421247998e220acc0e98ad484db1ee402f41d38aaa2fa20bec0ad06b204c4257873305a61c2c282850907b21f2c57583a113b203f407f848f01be033c0108084827b07fc14b41398f3a000a098c0ad06e2090c000813d064e0f641c5813108f211d44648989129605f409c89b3039314842e5413186e20f64399813103a61ccc098837107b20e2c1f183270486251c45b8945128204e44a8878b04da011c02681c90a12253c598816901be01bc61580168393251c5e981c912a51e4e10e866104d507262908cb082730d1c38b82b50a92143461d888f1136225444f880b111220043fb8833065a0cac08081c90142050a098c37107b20c9c1cd8aeb128e011c63587c7027202bc05d8130827b000409e867588f211d438585050a1a17d62e589b28bdb2d9c4d9413d815a0dc40008733027a0f641cd81d387460e94301804718d6051405780bb024210e422284411456005c33f81d304d206b45b4413d815a0dc41ec80ad000204f2221cc3b0202226c19683bf9016201209ec371027a0efc03781690f0603f21dfc7090c662e2a136c145029209b40b28091078a04841468439088a110413481d30cfd0e0e399878e861b169c3c7426d828a09bc0b2828d078904f609e838b06e20194031804718d60f140a280a102022d9c136878b07c509b64a8896705661c5c1a38a2d065a1fb40cfc89f100104f61b8873315d6011c6358139028a02bc05d8a030263021463981db08b2005c221867e815b04c405688bf12ee067c13082a1148a04f44be426180fe2b820cfc131015a22fc4bb819f04c223c41a9855501561f5415082a900de0384136832284c3067c09880ad117e25dc4b982a1055201bc0708b9715c6005c05780f4827b143409e419f826202b445f897712e225cc45e824307160a1c13088f106a6155405587d5061a256c15a87171876223c44d889f10160aa4400889d0fee1de4037832d065631c44c280e1020e067c3b386930d1a1a3c112879f130109860988287015a22fc4bb80010e6609844be82a90ef201bc3c8816d0a421732130c30d12b60d1c38b82b502620a1c1c588bf12ee25c445e8243000215242868c3b111e226c44a889f1016222415488010fee20cc037832b02ca0724050814104c2050a186c131050e02b445f8977075e0efa132c6c50bf10856074831e826308544ad80ad117e25dc39982d304ca0c34286850912fa2d4c4bd8a4511e20e0c38080e503fa1554055813106450c3618688bf12ee06140bc806f03fa12de38386330431099605687bb042a256c132830d91e215540558c3b1136202c3fb8c71037216fa132c0ad04ca1c1c45f8973048207640e5801701ba02bc29080f884cb08544ad80ad027a25f42a48c3b112a2224419889b10161fdc447889f10020d1c38b82b512e222f4121800107160cb41958101039202840a1814104ca16fa120c633043507262a48c71185a130c643819f093217d400f800303921e6444587d2842b02b416388bf12ee085412088f106a6155405587d5061a064c52283ad10710c364bb88bf048223c42aa82c712e625f4286830d063e0c7406e81f9002e07642df430d92fa05bc1c583b1130a1c4439d888f1122227c449889d10a21d9c63485b2848306145bf4215815a0b1c000821511e20d4c2aa80ab0faa090418e826d84021eec13642418e66090433a426d906e260212ec63318ad0906286897d117e25dc1d883ad075e1e443c9806e842b02b445f897712e600041b28b7f008e31ac6398c32815b250c19380ad11e2)) (q (ReplayFast.packedGroup 6 0x136a67cc40f07dd33de19f833706b6047267ac7b7112933ce14882930ef933be1458cee99e30b3c089833899df06b411d4ced975217da675c3f708412ce61638b388fff1ef43ff4ce9813203b2650c6db0dca32823e9c5cd0ba616643e94ce78ab2164c2e64bc1928e117457242058c060c7418f82051781339615f832099c70b2416583ee99c31bd40628c4a99bf1bc4203860f19bb1b3c37184da99b70db44774cd98eca335e53986b099ab1a6c3be4cd3974e29d653a86b299a3287444b8738999f16243b24ccd8e7229d43584ccb86da0bd20abc36b02ad2a3e54785aa9993246c1b888fe998f23ac1b88908818f0bd417882c5058607940f4884a816b240c06380b4998b23b4063888282a304240a84cc3912a2c1c25d4cc18832274205ac903016a21c20abc3dd07c60aac59f414d829a055c2d64cbf818e02d44454a498e2e0d345244cbd915623cc5424cbb8dfe179c101862898ff0bcc17882c5058631fa60dc6f303ca306a65cc347125132de1c7876696f70e9c5bd4cb586da0dac4744cb388da11c42d54cb1858a220a2f8c5df0be1236e4da899b11b62a12655c4a70dd12f1e3778bc699531a2c30d4ca5809a00b2413c6f313c909fe35986bb04fe209c24348b1935622c2651c36f12b5326e3918725165932563918725165d324664888ea9127224c4874c9186ea24a2646c9090cfa19dc5974c89872e0e5460b4c7f818e2a8a63ec1730b6531ee1b7837b11e131d615f82f495432a843c4878d13c12a86550898498d711b423986b898cb0fcc1fa86e898bf0dbc1bc890e897f11fc2a385aa889f12f422784be825704ac25e4c4187162e02619c93f0f1224a2296c67b0dd61d720a8c4970a82161c296414f829e05443b44c3188e611c43b243ed87d60fb413d4bf78e3a16345fb4c2b8e3a0e4434987669847078c1784c2187160f62603c68f0ec92ffe24b854109792fde1c9876897d3101431e8608975b2eb44504bdb8202161429e4bcf94e61aca5e5c7230ce61d72458c00b11610cbe083832e965b25dc5964b1380162c4a5e2c7bd0fe52f0e33c8673165f24c45974bb38c9e1a825d7c94b002a002c0098882975b216c2fc4ba995a21aca5d2c09b0dd12e8e38e8b6097431c745c04b97857e0bca5c9c6270c5a0a4c2d24b918eca296c2744b8f85121a825c6c5410a8e10ca5c0c68f0ecd2dfe02f8817082d2dae2c3858d15092c9e0058b2696ab126425e4b2f802a004c005887c965b0054009800b1101224e3ac87250eb619f433b8977165a00544494a6194c21d9a3b7c4fb09fe1dbc5974b4f858607441794b3185862212597c6e30c4d1f8e16280b505e9192606887fc844b11fc54240038c92000c3f18224965b1d643ad87230e4a19f40054b27802600544254abf8116042c55f80d8963b10643138b198dc613e2589c015002621ba588c585171d22c600a88b08f63087c3d84b05905e213c26185b307ee11f42144af18dee1a5c3134aef82c6025c0764ae58d9a1b7c26c4ae18d9e2d5256cc39b15a70d64565c2a707b12b16115845100292aae55589b295871b3419c48f5856623d416f87ef0ff52aae28589ae94e30b1c1d88b1094670b3c166844093eb1bc44fa49a78166301a4d2c46308be13724d0c73111820ce24cec2c7076226663968336932b1cb4565499186b20a8c155898a931b1b6c582498b95d601bc0878334918b14d439888c512e70b3419e49478d9a1b7c26d492d81fe03d428980ec92231b4c37384dc91eb0acc18548d185660c22462c73108822304167833c8c5718ac36b862e9183046422048b18026222a456c3ef09b9227e4bb822f001625dc115822f1127004c44042398c7e08e2448c3651465223638b8ba480db019c036401791b2005a442c8e51109220e45c8882910322fc440487d916a21f2445c8d1132121ee46a887a90e32384438486f915a21ba434c8dd10d1215e4738856909722c442548898e4a2242419c477106520063778800888f2334223483f919620fa404c02f10110fc601d83f087cb230c1f24887852a29c2351c0390d450b5623b82d490872334421441788de105a20ac46f0829105e1f48416882b0fa420a4447918a111a00ac015088d002e00584468027004c22340179332005a442c9a5002d220e4a38016910325cc00b487d925a005a43dc995002d21c64d0801690df23d400b4869933a005a42bc9a7002d212e48880169087263400b483f9316005a404c8c1002d1106220801687e30fc400b43e587ca005a1f9c3f3002d10de21b801687df0fbc00b43f587ea005a3d2c8090f491fae40487ea8fa320243e847c390121f0a001c84b0005206642588188fb7221c3ed4817910e205a40fc88d103d04e6446813890272234438480f911a203a3ebc88b0fad202e44588128fcf202c3f347b791121eda046c88901191e8e44987a288a7215c229482d90ae20fa326c87d0c99209643e887a8f7b21f4434452d913e14b2364c8850d911ede44186c88f472204364464d90de1932296c8430a59127e416849e88a72094229408d8f7a023202fc7b700bd000e3d180028f4b1e940014a718ee2193c2d2412f869204ba534c63d14d1290e01b8ad284731bdc11c4a33858e2e324fdc5090e1901b60368b2c93f30fd4555498995e22b124aec50b0e0d22de37e8ba0913b1bdc618460d8c7e) (q (ReplayFast.packedGroup 6 0x32a2707c227066d38360608e0b83ba0bda704cd291c0f05740764e05845e0cf2701c6770ead04ce0b281329c03198439f4d9994621cfa67bc063134303b407e4163867e058c67b46b789ee13c4210411982320b3c0088007088a26846cc833c80e701d403986b69bff1b5c365860a9bfb0f641f0835d0f1d37ee321840b1b7a36cc3094d3b87360b1c18e4cd799ae1daa3dac6611a7503ae32086ff040210643da862d055a0a940754bd18c862f426fccbd3127137de32186089beb101c5dcc643177137a633386691bd224f26f9cddf1a32180a681c63f1a0537c633987569bdf1c4433387369bdb219c4518ba081d71b940754ad18cd237945688b8681d7180c075806e875b0b1c0fe83ad063937ae26a84d90052023c1fa4de986e624226f3c6e709f137960e18de38cd2218a629c37318a53786156821a9bbf0f6c1ee82a502f537760048d4b0052086c30782850bbe081a6edcb43174137662f381fb0c51361e6c388a09baf0fdc3074dd586ca044c0a34dd3864205a418e4dd18e221d926e7c3e307b60ea40bd4dab887636aa3ffc7ff0621303e33481c3181e218a6e6c35103860b8a544ca890d61372e2528dc90dce0bda6e4c1cd03ba0fca42eca15145221726e3c4db09b20fdc29f85f71b8b217c39f4dc3806e00e41904dc18cce33446c94dbf83b2086a5fdc2c917f536f620584229b7708041904db79b6e24f46dcc343124136de1a3834b121136863368ba6987b0b1c1cd835b063e0c740fe81f91b420a9c156806f1316058c61e823a900f1064260880709f136d60f0821a9b67116424842db8a920b5c16d873f172a30b26d8c5070a921624388889510a6228c39b85ab0d4e333a6d7c1cd03ba215a566c2c3159936b61c78ba29b5711142bd4da98cce334a6d3c6890d6d369639382c106c60ce26d1c36d18e9356e3338d5b1b2536861ad817b07b1367e16482cb1101367629f8a8c9b37136426a80b907dd3666146823a9b2f0e6c1ed4d958caa08ea6c9c66710c536461828b809b1f14fc0b785ac9b1b16245f08a6d173e0c1c5b04d8b8cce1c446c287369b130ddc1784d8794522c326c2c68f111e289c6c04d1b8b121a3c6c0886b10ce20b44518d1b09d5360e15b838f062136062eb86350c3935fe05f851f09ad35f644b8825111e29b431a868f170e16a43b24d7b8592080c1904d7984ca0b8a3ddc7f5141228bc44a87ba9aef0b241f8479792f61e5c4c14d75888a196c19e8097023935ce336888c9ae30d4c4c148238e22208a5fec2cb17f92c4e2ef81e1039e0fc43164ae791f22c4a53cca790b550c6e573831a979b056c5e6462f8dfa190420c862e9adf0a3414881b699571cac37c8caa95931bcc0ea8ac89adb0d2419642d1802a0b42255c4ab012214f2168c0130016111c1688c649ad730a439b46658e26199439c4d0d864e1c32551c1ed04210ef61de8b0286470ab4152860300de03841914a6581ba2ad245dc0e50e02144c53b43bd8c76256c1de8967064e250445d8706941f028417148bb92c222ec282850d0a16258c4b280e5141e03f40c88602877b256c581832712820ef44b683530c7606542908a650f4225bc5e98a9d01fe023c07289650a12258c68680c304320844551864103722da44b5890d0bae35a63338c2f16190ef64ad8b03064e250409182d30a421e340ca8961117629941f0860301fe03f418a808f0422009c0678567077929964b088bb14c9359e37b8d6695ff0dcc1538afe840b1bfc1024c6198c220341ff4d678d3a0ea43be4d0d92c222ec0fe81f9148a343407f4a0f8a3e039407d8ab515c6030c551415d81fe057407d42798dda283a13bc27904ee18726b2c5df03171bac304417b831605ec0374d63828604fc232805498ff0d4463f86f3124d31fe1a0835106aa249c47781df18fd358637587589abf061c1f14a59874e1bec1ee83db14b21fda68ec52f14ae34743bd4b898de22e226aec90d0cde25a26adc85f174d1ffe3ff861e9ab30b0c1628aa28edf10643b74a8d8ed22a342d64bcf979e1d9a6abc8a110b617da676c66719d935565c0868f179d2986316862703da1a2453088d09aa7177c2f182069aa3061c05f80f89a9f05ac0764a5982ba058452c4c1d983a1cfa6a6c6bd0e6d1a4e349868d150930fe24a8549187d29f653e873a9a97009c10b4d498056085a6a3c771052a0f026a2c1df0c15350e5148ba68ee703945f984fb0dce1dcc18f4a7b8e6e29ec2d54c158c6a1a3c60a47b98c6a1ee26a0c0d102de03f269fc0c5187134f62108d3b87ee17da5cbc36b172d296652c831e9a7311742084d3797021af430d4c5589f613fc62a86e702da03aa52ec31d06420e2c0688a5d0ed534d607f808f01d929e653c84ba9a5f1c646974d33892a13a2698c4a109a92dae3478b810ed61c645b54d2f8e362a12696c0bd05e91ae643a86b89a5717943744d29818603ea693c55f09b1349638d87649a4710245db4225890a0892690c41309dd347e35c8a899512186a68ec3a90d41346e35f8cce9a33062c68bc2ad07c534562a58d13892a12f42748a1510752ba62fb8ae90975344639186829a1f024c3744d0d818602cc5514d0b817203345514d0986de3002683c1dd039a2a8a682c1dd13fd33e617b8c39058a0b0c67c4d038bbe18b2680c6e709b133fe0ef82f099fb144426d4cfb8a3e) (ReplayFast.packedGroup 6 0x25dc399847508f21d8421a878f032a04c44988277135600040e442778ec21ccc21a878f04ee147420f413184ee1d8439984350f1e23340ef81311356147471f413192ee09dc0ef8e59087e1d8439984350f1e06542d384af18ae04c221ec5df18c5107e23b84750c86107a13bc43d126226dc3b08733086a1e3c4bb847508f2065413b89ab0002172c2828bd288d70a9c056427792ee1d8439984350f1e065421e8931136e18ec23a84790a3a38d447c870906a60c9c13b894b13760a063208280887b26dc3b08733086a1e3c2d38bd30a0a10f42358583818a03fa235c5050e6638ac098443d92ee1d843998435032a1e3a21ac977119211ac4988435136e12344d985210a0110d64bb84af0e6610f421a81df1cb210fc2c087070bda14344d9443f8c6610fc2c1448d8c76321a235c48d135e11ac38588c9091a26bc24a846b000225dc2f689b31b6215240aa8b0705b212f22f6c47508f206542e7448d8bda0c9c4a58519091917b64bb85ed05620ad4159896112960e6c380831d040238ca2f6c8c900021c440e988f9119225dc23a8479030e173c2f648c9935623244d78915136e36044988dff12960c9c71386fd1c672ab44dd4e279b0224c44a583270b061c226ffc8c9135e24544db87011c4e160c7334d81919a077c2898e3e922b23244d784a10e2225dc23b84790c7637fc4988915111e289c53687070e12141427c86fd0e0226ec4a5868f1b2236026ffc8c9135e356c4a58e271c8a2f4a6adc63b16f1232623588c8984f0c9c61348c988ee11d43838bd30c6626dc203842288d71384723897684ef18d42eb8667119211ac3888ba70d1e356c719888f199a070c5138a6d00ee09dc6038b8102b2281221fc1df12ee1ccc21f84350db637fc60d86848b0711dc23d86330c72160c4dd428184020a02734c4950f9119ae33585570e7d28fe3368738825b1bd451f4129825a04a42d64e679c8a1c1a732c48502e616c2731c18707b104ae094812a891b11dc23c848c9cc302f463a4e5f8942395e06284da95572aac37c8e569cbb12941f94e5b81820bc272cc0bd09bd302e37a8c0a9caf26cc23b84790a0a2aac2868a531355395606e83209ca71c044fe4e5186c60bd2721c23b066d389e23b84790a1e390a625c6f303ca312a58ccb190c61245637a89151ca21e645668e26922b0d041b58b0d1229394637a879905e22b340ee88429c9f075c1784309856e0c22726c47708f21bf4725c51314a5368e06586f51b45391623b84790a0a3912724c0bd1b45391e2828501155539162468aaa8a0306542804e438e02294a71fc0c5197938ee31b8708883f101c20f4e219c421fca713c0cd1085377e3778acc975318e45bc4b658ade1d625aec6691bca18d45d4497386b634645758dde84e3389c431426792e60d94007822b04ce2d94639826103962d74138810f1c7d2d961b2822b04ce38ec19a497386ca099c115800f00122d9400a8e3b12e539063f98a09143a22545f342038dfe080c18e4e3f88c605123efca2714da305460384130fbd38f614485a4958b2de44a14267801e00245b28365009e099c56243c38456003c0048b6506ca0f0c5628335009e38ee0878b5c9c671a3c6d44b5d801e31cc1548b5c8787099c1b2800f18e60aa413082871c660f0a71ccb7912a938de3768a809c6b15a42e548918e222d821e1c22b001e00245b28365028a25cc2b9801484cf08ac007800916ca0d94166804f008e00545758b730bd225cc397816511220f0c6b7829504ce197a719c16500dd38c633e8677002938be5c0893a9c5b199c2fe4e258812032426d4e238eae118c3ac41478286051c03c805486130e3c1844a8388762a0a662c55f0ae22eba33dc37d0cf61c943ae4b6586ca045c3988a3316c927c609189f1129a1e6437a80cb198a388c17a49f19c4a1bcc4f88c8712a2063c38385051c5702f407f499987422662714c39d0669389e3478ba89c4b34b409187e3198a388e0ee8cb0998b0bc417982c31989388650e88629c3f08dc4b94e1d80aa04440a24e1b822e05126e6c2b51b9932c61618cb09c330e7411a83369c2f08d419a4cad942a28a46b549738e5e25ca228c65508a12cd62548b34826332b40984e158b2a145c2e64e138a9602ac24a8507149938463978655067d33763788cdd0c1137ee5c484070a3e33726fac6ed0abe1d526cdc6cb0db634b213fc03304fd34763958d1c8d0f1b3c6cd4119801a0462140c47708f618aa0aac5490e221cec4478a6d199e141c5f084950b1213a444c885516c20a045cf815508e600c42d685ab00ea017c40b868f082d1a06340843b0d0d09fe635827e900f1bf44034d8d8a0e363268ec4451a391a4e2398692844b11b411247d38a021f4a6f5c1e11bf535d63978d749b371b8c6f54cf98dea366a61fc507187d31861f38c608edf1bdc3b74cbd8de233e263fc8f71979262e1ad898a958b0b345624adf9b862b7a589c63f1625313e1a68c4e8e3f0d2c63f41518e3e054211cc7890471046639881189b7b1bc46fa4d598c8636f2663c6431b692fce3808bf2818f1bcc0634be98bbe2fa265fc509173d269e25489a680db018c0364bfd8e022ff265accb5198d2f2e3758bca9953032c65f4af18bca2bc2593c915164d20ce1608d58892f00ec41942d580760b52219c49709321e9440d8433082a))))) (q (q (q (ReplayFast.packedGroup 6 0x34a44bd4eb78a16152c40c882f160e2f844298cbf1a8216b2758cafb01f62ad4718c0c3110134a62858836988b1bb46224b1f930233943808ea51d6634a437686eb163d34a638080e519ca2bec7188d29163f25fc75889789627080437f863f16262c7a52ec2010dfe3154535868914b926de10086ff01ca26dc5fe8e7315f637cc1f84eb39d4a02bc7594eb5880e190c2124c45817e3112758c637190d3aa63218b2b084e10942058af319c6037407e808112c134a60728ab51a5138c607280fd1d623adc71882611d6a331c55a8ea89d6f039407e831f06361b9c5e681fd09fa1f546634eb58c86039407e82c70e4e17b44b082610102331c10d8429019e17fc04a86e89d67039475289b715f602ec1f84eb1806e00e40338069148609dc1e04eaf81ba02bc07d48f98d821af447c4ae5817e2b924dbc0e5136d2a9e06e8aa69d5b1bfc0728ea5136e35ec05880c107e137fe0878dfe9d57321c4bc4ea98e4e1bb4163870101ca128413b8dc318ca06c474f4ea78dde0d8c1794ea581ca03ea751c84310452b96376857506fa2b943ae4ea192f616246034e9f8e4e1bb43744bcd8dce2f345f94e9d8dd6183a74dc1cb04220a84154806e9a2b02ac68a4e3182be38c41e0408b8116284274cc0051cfa0a840ec8e9783fa084274ac1cd03ba005a749c0c1002d3a3e05d8e8e9d2304e43ec81f29d1f02bc00b4e8d839a07744404e8b839a07744454e89816203044454e8781820bda672cce513023a1628288369cfb02ec0c280f502f201ba456c3f3115906160c280f4987b290c61e831a9c1704ac2d64c1183d2075400b43eb8dea30421f4c3e907d6264c2c484e89bff05e409f4031806200d42774d058ac6050a090c12102ca04fa672c6ff1bfe0afc6e1820119ca0c7407280dd01e2382c24b82950b4a39f40e68d049c171b3c2f38e0b07e93a0e05880c11101299e2c48cbe9033152c0558a66850325ec2c482010dfe2f8453688190d7e1c74275828112b537fe4be89851252080437f85051bfe25ec741895b056a1c7440c88a1114e20b438386330a3e25e424a8e7f0f46104c2ea862c9d07080437f850504ee037432082171626322a6ffc2010a0a03945fe8d7b110200145bb8dfe9d0302ec43e49738dda0df44b948198b12080437f8b610eca0e2c344831d0dca125a3eec8190fb939fe2c48d3296ff11bc5bf47958f2a1d6273dc0bf1cf535ee37f8d7a9cfb190458f4e518dde39425d1c7270ead296e2c48ba314b62e7a73dc0af0176222a73cc7231a5539de05c80cd18c92cde072851311762ad407d80c3179a2cdc4384e758226027a737ce6f0efd34a60728513117634a41f84c5584022f4462a4a45874e290c5224bb78de22eda681c2011bfe340c5e683209ce7080418d4bb7881e2eda738c20106452d7e3948b5e9cdf167c0374e6d84020c8c10c4c2f985e1ce2735c0a101e9399e0c8817f00dd393620d87809c8f039459c4e4581be03ea591c0bb19491dbe37581db164511d631f851908322fac3b7842503f6037c23a4e418a262d8a71ac4050c1d38ce0058013002a21a23bbc6e10dbe0c7c3bb84fc8ef3370c3bc8838965707e4595404383c2010c0164e3180ca0662713c18501fd29d653a87389017105c405880c9bff080418d881d1a96098407a4df381fa03ec1308dcf804e0842661ccc30d31125e31884970c5129163c48721148936c60068005001e22026c0c95b068a23c26bbc375137526fe4df80391a7535c631f85df177631543744c638ae22d5a192c3b1058e0c9262ac201179a340a61ec1fd00dd2f361658d7696e7159428d8b50889b159c250850f0dd211346984b578026002c00a80169697004c00a8870881b103c2068b41888e2cfe009801507dd2c060098015001621c2575c78916952b7e1638b569557390416e4a818812135a52cc037007613fa522ca5915e9290e01b8039063525ce50c8a809163158c4584477894211da098c13112e5099e098826681d704c407545b5826216d2510c1311c6127f60988dce878704c41e149c382622f32191c13106450b4609882d0937f04c461e49bb826237ca4dbc13118a905ee098817a82af04c40ab420582620812005c1310015004e0988012936704c45804991826226424c5c1311315005609880148c0704c43014261826209823bcc1310ef126be0988b72935704c459f49778262290a41cc131107125860988ade929704c4522493182622d0248ac13115d501be098806e91f3288416e48cd82da05a427e4121827e052429a81209193260c1a8890e908735c447842fb96260bea415c4d500521362280c5df17962e4a23cc82b05b911de28889f488eb102c1f7444d89b200a4671441f8b5a11342d8428181a209de16383208263107c4d5813113661434385883713760a0413b894a82631484098850112ed04c60988477137d107e09889bf083e11d423bc78d12ed107e23b841f135e22ec726894b137618e4384827792ee0c9c13b8930883f147c4d9850b17a6107c4db4475826226fc23a84790ace146c2e4464d857e34222f6c701058e27f223dc68d0c9910fe2428c7c887b0d3c50d4435830e2b2a13bc131137e0dbc3778ddf1572210c0e4c1dd1cb504c613b8131138620dc38389bb0c761bdc0e489b684ef04c44e189770a0a2aac3c58500839311dc23d843c8263) (ReplayFast.packedGroup 6 0x8bc1354a618ac6386a52ec3f90985296e2bb867d0eb9036606c8984946f02f46c449a7946e19bc6cc48c9818207a417847bf959a2ae46d78e5b10ad1e5e05880c110ad14ce06189f881b303644be44818aaa23fa1fdc0c5058a0b0c704801687871a3c5138a6d1a6d0cfe00b830b858a02c417b42819572005a06cc0d9117e0c2c06286f50f823b3c1a08281130612044bd851f09b214fc2c48711018a142c19f8a7c8503036418586f5018a22fc3e08281128639444ad838f0a3e0fec26c897b0a7e162438e850b151a0cfe0b780fe86170a044a180d912520c2c1938b49191e0c9c64b89830e220acc4bd84a107860e2c1c7895b067e1b3c378897f0f2e14cc47888431046223c53687090c6618dc3df47979306243c4648a3714622c32299c79703b21024652433f894222fc26d84d91a46101c201853f12fe296c3cb857f0a6a14cc51989a7067e08ac1f74a5b9306243c46481c308f10f0e4bd832713061c441e186cf0d961bc44bf87090c6618dc4c0841914c10f0e4c1832712f6128464b84db09b2348c1fb8407080614fc4bf8a5b15660f0c4ad8c3b111e28945368a5d1d712ace4c1832712f623c4421857f104614bc4478b1914ba260252dc90f1192070c52d430b861625ec140894314bf0c9c5a448d18dda128c69347958c7e3a72185c0d90a262d8c250828112860c9c52f80a10166030c440879514361fb45128a6d0e1218cc185838f12b6234410b81fb0362260457e8c8091a312840e781ab12fe3a7c31b8ebe861718cc19388d1061607b44c082170c6e073c4bf4a5f8502250c19380d90a26128437684db080e321252ec3271c75127e3d2849e94b70c9c15982dd0fda1fcc5128a6d143a3af23e0c6f51b95120637a80c50a26128426d84d90b06117424081370afe14bc7628e930586379c69183f089031bd425084db05e20bd43cc8acd03ba1b6c52c83ee87f7031437684a109b63b1474986db0586296469183ee8333157c5e140d992f212041a080d90502250c45f89830a1a2d9c2a48155064e1a644bd8929111e22545128b070e0e18cc28c83fb03da1f044788a5b0436066405080b101820bbc5598af307ee07ec0d889810c1e320252dc2eb1c8a3a323e0c361017a256c07d80d11b05066607f815d00fe06623cbca5d04ce2202240c0d9050212044a189830a1a1c443cb861712523b3c3798c8a8f7f201c4c047979306152438888f118ce24a476780bd0d9e1b4437982f112fe075c487866f190e2d9c39b86330c6e223c4c08a6d1b1a201c4bd44818902250c4c187110c2e24a476785190f2d185e159832703a512064a1898311e21c442a48c6712523b3c05e86f305e225fc0eb890f0cde2d9c39b888f1b1a2c8a06cc9791d963b242868ecd12521bbc7678c7b06c6152c4ad871d071e03642c48a5b1a822a3206cc6ef1d9e0d8c4ad82b7071e0de44878c7b0a9614344bd80d90e0e18cc1fd81ed09020c4406880fd01f605bc0508b04890318cc38e8a5f11461d9c3448b6f170226042ef84c087f718cc549821712fe3ab431b8c3481b325ec15b838f0e3a0d0428688bd12e225d4512819f14da05446b68b9d17ee1d9c083821f0442088c2408851142a1c1c30b8d8301b21efc09c881f01520fec55946178d1207b430b862f130112060838bf712f60e3c38e854b0a1a22f44b889751da6360c06c87bf0f82207c136848118f93b4e3b3868903da18bc5c089809d9b14347664ecb9d9625e2768cacd1572222c7458e5a9d973b2c76489290dde3b3c63d83630a96256c28c838f0e3a14144bd8589092a296c3858d8d151a0344417816f1cd612f2767cacd157207244404d2d8dde34b2766cc6f1d913b2e6478ec899cb0da46724ec98502250a5aec68f16b93b0e0f08ec29d8f07640e588829d8b02c47224ec3839e220a64bc983017e325c2a888f0992f028405f8843192d38c60598e309d8308942d54ebf8dfa260275ec30b0bf626023cac6ed11e20d041a78d81121e1c9c16687950456157c7584eb9861626021e1ca5d07862202758c3371d620cf274fc2cd1d3d0c2e587841906153ace205861296ab1dac3b4871b0d2502960528b549d63059408e4c238182308a757c0e309f52cce16781131c0a004a0e8c1d116653ab64c4802b08492c665368a25083232bc185c0d106150c3e0ea81e910e10c2e37e830f061607b43608b9b0ece16143448b189bcf1b6c6f34a5d815e2972631c55f18c539d60558a1a94bb0b3c52e4e518582394252ec0df14b934161678a5c99cb045c6824b238a3225ea52ec4a91ce90a06140898483cf102c0f38b22850333941408a5d1d470afc5888e9294bb25f41408ce512f214347518ead12f6162424a8a5d19153a8e4c0897d12f23a8628688369d27031437a80fb05ee383401b81cd1b920fbc26d4b1f95f63a4a588c0b101ba03ea140c28112f926de31d89da848306e4120428199ca2c7c45f892913062c444db897b0a160a04447895d1d5e3a8c4784b1193061c444948ce513023acc478884310461544447889914da2154750870101ca3a940508eb101fa25e40b7850d0f922c442d64eb3930233947598eb89d7727cc3834eb38e023aca75bcab501860fc258fcce5117e24a458f86ff136e25ec2c4850b0e0e3abc4788eb712f23ac406e8eba9d5f3abc75dcb1316dd2c7e4c08b1f1d73)) (q (ReplayFast.packedGroup 6 0x1bc44bf84d3099e1b3436586d31e3a24a401380a103720c9c4a180b3017e22040e581a715f6243c077866f072203643c8888d0b9a36ec4ad43918cde2674446895a84fb0e44195827d0ecd227e01387749087356c4a143c1804e0f040e587748783009c1e081cf0eeb02cc44043c1921e02fc4218f1d1252009c0dc81eb034a069c0d581a912fe19a4050863b16f2250c44f8981180a1bfc6bd8dd301ca125c14a8d7512b6351c1e0888d0eea31644c184c90eb135d64ce8d750b49227e31d8b791286218c42c8861154a29b452a889505c61b0415a873912b6260c4ce8727130a310419b48439e3a24a4421890f069e02fc47848439e3a24a401381cb1102024404980b710863604393833d04b61d742af8571113d3c8621c84450d053c7e39387589e3b02e47464e3d841206e44bf8985130222fc06c85211c7a352c78e80110162023c0f580fd0542252a71ec299117e03fc4a582a11c793c764c28981041206e44bf82991a9622040e58e3d84e2243a06dc0070022036c0f580b101e909c633482709bc7080406c80e501ba086471e8de29e371b64365856709a93c660fc8e7097cf19bc5f34e079c0e03ea78bc03701f53c564c1890f0696256a789c8710c6e21a26aec73b0e7e1c5c6ae4d2b8e5234aa29ec72b0a7917fe2ff86e89e231c2412082dc9e1f031428e80fe9e1b06940d4831c9c7f064c73380d88a1f077c2878e3e9813050460485cc842b0b2c10a4a31987628c45164213839e084a785c4630d092906520806e9e13129c2cd84fc9e0f14e42d045378a6e1682782c9e90dde24ea766c9e30de624ea413cecd104e24f2780c6d10d963c02781c3f70c66108a780c51509f9091e28a824694bb151c52e4eff85660ad44a04efd82be0eea2cec59d0efd3bee1d8831c98cb0afc6324ef9986a0bca632c1d705e529c62b5867d1635196e31c861c851f196c14786a08a77111c0098c6482cf29c40b3853b08352a2e2388a8a91a726b44694ef783ca09aa545c46f1a6626b24c9c53b1515234e4c988d315093bd637d8bfa9de7196c6774ef198621c444de42bb857608845ce4eef83ee06da702c72f1c0937566ea804f16653b4e133887086f71bbc1bd8ed09a5b1bbc55c8acd1dde34b405e8ed29ddf23bc6408b229cef24ec20c893499bf0afc7294b41880e1bc432181df0c1e337c36b86dd0bc639da415c82b09aa100c5a04eed8e2230626abc6351aad2e6e1998a230a9e20822c6c71d020a16345cd8d6c9dd7033437a82f69dd3070c6b44135826a04fa2edc5db0c353b9e0f687b89dc73b8c26c40c981920522772c799019a221267cc82b19f13b8e26a882b016e0fba770c2c106c2302a654c2f105e60b0c6544edf880e190c299cafd0a66337a76ec181115d2a060618a809db700ac1f74ed9818603fa510ca210eb93b5e2b9856116653b5606081e905ed34de0ee8d369b773ac429d833c9a0b1bfc6dd4c658016005463240e981d23412765cecb12193b4e68382f09a4f349c1784d2d86d20b046964ecd8dd61bbc49c4eb9818220ca3b7ceb9121118fe31f876e9d9718cc31c863b12d61dbc4b44eb98c6618e431d8eb88fbb1f7420a4433892a10ca1fdc2bf07f539b637f8e6c889b1c042264d718de235c2681c6ff1a05206628388189cff141c73f47798df61de23cec6410f39391e3808e4695d71c84575467b8dd619ea764c45708b21d6a6c4c6d71b1109c631a8270889b1bb422649a786a2269a68ac5071a2937ce0028df29ae31bfc6b84d038c7e340a74dc6f51ced37760f08ddc95a318d456847738e021dca2b6c3650ad939f60028e7c9ce3003c74d4c938dfe39c23bbc6fb0eed1e7628c879c966f1c0459b40e78596039a5bfc1931925296e1be8a5a94c30da45304a7d86ce29f23cac5df0f2900d601a8b7e9a47147c69141d186be0742599c3651665315636d8c5495d71bb457542038592080a33dc5630cf527c61b689f09d7f064407a4687806e1a1a6e5c0bd1b952dbe3798b6e98c7159c63143258df60c9256fc6fb15bd2d7e37b8b5e9bbf0dbc6ef4ebd86d6393a6cdc36d1b3532c615f8cb0903b18cc40e89f29d7324e449d876f8bbe1dba2bbc6eb0aed3ab63758bc30eb9386e2908e1a9d4f030405888849d3b2f4c48e4d579702175c6ab4bed8e022fb2740c679164d396e2b5867d0eb5391633e8bae83eb26b424a846f08e611c45c841a3834607d22b6c1130ada050a635cc3114e631aa2b6c55d0ada2cce599872f00250436590841081cf039c086809e9c57047c04f4e1b831238aa58ec6fd1639382607180fc9bc7080432082190dfe125c65d86e507ea0c746a582871b31372e0578e80992714846494da988fa10826ccc521129603fa6c4c6cf0dba179c7068c6499a3199c6688e2c9a8306e46f18c349a6f07344424d27818221ba669c901123a28de0eb8a3697cb1a3c31a8da885170a2c5f2483199de11143978830994b19b464bc68f19a5217e586866f10be218a640c1dd10dd31f624a85090979301637f8c04986b075c0e681dd10952e0e5c18a43057e0bcc17886cb0d9a02f4060831f063a0ce419b80e1035a110408e4b83857e037455c86cb063d2dbe0ea8b8296470b0475345778aee2c8a5b1c2c510952d6e33e8b2c964719e43ae4b198e4e2d6a24cc49904f52c160f68d8a956720441ff4a7d8cee) (ReplayFast.packedGroup 6 0xcdc3a181fd03f22804365831f01ba293c5c14a0186ae2f5463a8c6503ba02445004743930202d44b5835707360afc69d831b0d9603743a18b8287130f8c1ee83a50b6902d605a898113d20dbc15f82d31e0a302205acb7313aa02d428285091d46272a05ac0b5112a2c1c383863b16e627544c082bf05a6278c7668c0107120db40508903161603144e54b0b8aaa31f205ac717016a075c0ef891f13c60d2c58540b58e2e02d462c89031492272c37a8c4698b339644c04c4793022b345cb8c46816b0afc05a8c591492272c37a80b905ed316615f80b510e2292477589ca988f0d0451f891e89bf1b3467940b59302240c05a84de981b2f4c4f14b738a322dca604cab90e860bca5dcc0a11d7d2dce4c088e1057e394c301819117dd2d2e060810d0841293e0ee88708e8738340e688708e07037416581850ef119ee17880c110e115b61968a4f0e710d964f4834106a20d4c1a38981123e240c4b5818f0ad2099c0648871016e15b2064c04d019109461b2817b0289026e398872f1601026636686e1017a332a021c6330b4e010c37580991302026c36e87250e862c020f3c4070aea35fa04dc1e711c20dd40c385771602158c04d8871039e2cf46f08e1d0b69026e0578115028d0266375863311c21c8c33985e11772182c0e78edb130202bc1ba818714fe03fc07a851901ba026404d87030dd1010e20580bb03c2010c5388db31bd610a428c82d4807b00f412841e78dd619ec52d81e71695103e5e5840f0f96002a5adc8e113e6076c76f4b5185860734096401d803a100259fc573080635fa570c6f71a552ace32082169557144c38080e511762bec75b80fa94e3190c759447b8e3a088c23d4025804a11842084a6f856a1c7413d44ff8952037c27f4a1d874e337a4d7c551142d1ec61d38a6e86130f8c1ed81911229067638e832d173a041408387b08113361c448401b91220d4c4508a291045000e13e801b071e1ff41848b9d0ece02240ce8002934316d4606494b803e2aca3e9c7290efe0dfc2db87d28c471b2c62344ab8812100c59f437f8e5233520c4cedf0c863ad45dd81cf07e103de50c84ab0c46159c376851b09b21b643c384d708061b9c55582790c9e1df43bd85990eb2195420484a515c203dc5e3836303120eec0348291115a07340db4189876e146c26c86d90dce370c6cc40f78a36159c37684d90db2135c20186e715561e1c13c864f0efa1d6428d856711a229c43c386ed01ee0f2445f818912960ecc1bf40f78a36135c201840909b212942e9848f00aa03dc4d789ab18120dfa07bc03701ed188e28d84ab130a065407f44ab8ace146c50c86ed014212ac0628623127e26843c682790eb214dc330834106ba0dcc617896f1246194433986550c9e0ad44f381c305c61fcc50e8de513d618ec2fe83f71e36135469886e7094a2a0442b8b2103f606da590c1a5092d26860628a190956188c4c245378ace1bb428d8b2116a2122426a8d310a6d188e2b386ed0a361e1c13c875914e202fc52589a106fe2d6c6178b2116a2122478d8d3103261084214803b05aa188c4d7877c96b71e1c5b98181032604745ad4b738ba61734247899316b72d6c45f89ae96b7193c3be86db1c2126862b3851b0dda1e1c13c819516e630bc327851b032a159c33a87870b9a16643768a4b15ea2682538c7870ace1bb45388677185d25ce5ad890e8957169c55085670a36128c4fa86ed088a10e450c82790eb21a0c1b3897306e626142c98ce7111212ac0c0811a985f111c00a800b00260fbc1f984d495571bb446884d90db214ea47ccaab11f21b146174be38e3a32da5d6c71704f52d6e33b8b5a97470e3c47a4b2585862c921b0c36111e12df667a873c942f19b444fc3550e7d20a640888288eeb177c3f889f51776073c72e45378b92058429b45db8b1213ba269c6fb1df50e4e36686d3073a383a0a9c393065a054c3b444cf86ba2e8a226c73f0a9a20821e0c68b0bb50e46117899104dd05ee1b2817b044e38a21c4c2bf16f90c9631d8e2c85c30d1c6dc4237846e0cda101c3c107223c740dc889f039e06940e581a7035606a426784d30c6624a44bf890f00220d0405088bf017e0e241bf8727064a26143ba82e105c6250c36086c5089a25ec10189811bca267642c8a6d144e305460384e70e0d080e31986ff0406125c1c586890cd22eb43b347758fe628746f28774864b1c9c2b38787064a1d544a1866105c21fcc50e88630eeb19044c044d39e3a227c0d481ab034e072c0d2801107820e44269897c899f3c7444f81a90356069c0e581a500220f041c884cf0b4e134e26980bf0b4e0e241bf80d90e16142c4bd84a10df23a7a269c929064e250c05f80d906fe1cb4192c3250df60ec45f144cf9e3a24a444f81cf0356072c1e08391068202840dc88bf12fa134c4308aa514aa21e417082e312860ad44ad80bf0a3a0e242b38727089a1dd43aa84cf05aa06a40e78427167a123c3bc8e3c8eeb072c48781cf12fe1e1c31d8669167a0a6471e86b30d1232ea269c97d125225fc48780bf07120dfc2b38727190a0c9c4a184d30eaa2a8431d86691bca17e44c086bd1976080c344838b179e0a6459e44d3917e19844318981099f32ec6bd82030c9e285c6f143c1804e1dd437683911e3a072c05f838887230e441e086f119090e461e086ed1306))) (q (q (ReplayFast.packedGroup 6 0x147c75a447b838221344e5427d837228020e0c50d016a24ec05288e113021c2c19389550e0e18cc56d8b2b1cce03d407080dd0b6a331c43840a5814a11ec319898113e6076c153821a83770c9c4aa40a5947e272c2868707014a247c51f89cb0a1a02d4050893b133e238446f8633130227cc13e896b056a0d0c38581bb064e27a44aa8789008627ac56d89030e3a399c2a5875f13aa125463e8589105e2c1c536815104f6214c6158bf7038109f64f98a3f1396260431980a5123e02842d38b7104fa27a41ae8bcb16ce169c05a893b11c20c9c4aa82c70736212456d8e4284fb143405a893b0a920d4444640a5923e28fc4e5850d014202d449d80a512d611ec4c089f304fa1eec4f48549111b19b4385873f064e22544aa8b071c8e31f44ea47bb86ba1bac78f427d816a24ec1a78351120609f44f4447b947e321c4e5427d8dd62c62052ca3f1396143405a80a112760d0c4c08ebb014a06ec4f486eb061e1d543ac867306ea2c0448185230a961c1c0dd89e9016a24ec15a850d0e160c9c4aa8981133e238446f863315b6399c5d9892d0e3a1d7c4ea849518fa16244178b07033e29b413d885304fa054c0e0cccf0c8e3b020ddc0b512761434385832712aa260447085490f761c5c61f87c90e0e275424986330e02146407285b301fa2b743ea84fc814b02d449d80a1147e272c28683430e160c9c4aa89811372267c46f8449037627a42a4866d111a06e40528717187e1f2438389eb13aa124c31983a70a3203945608de10b3e30f2052c54906861a645ca80a4837728fc4e5850d1d761bac58b40a597fe1c741a185490cda223434c87c9014a06ec0e088970d8611ec5084b17947e272c286870713e619e420287550dba37da155c3e307ba0aac48a4a879c8e2752531c0b512760d1c1a8835312d6247c4818a41815e02ec7694a3f816a24ec47080b3018621c4426832712aa2cdc4ea850b181a073c500c51f1dbd24b64f58a190f122bd2426c70b0a16275423b857290930b340fc84d301b20e6c57180e101de16d46fe45739606278a2b0cb5b0e110e46133837111c23b5c2b9856110e22c040268390908f0ad41a382dc908b1b4c1b88915072629023e9c6f9135639ba3d2c0b51276226c52a8f1084830904384474386ba365a355c35b0736398a2d9c213016a24ec4708cc704362b6c43881b91cce03747358c70842707e4109404f808e0134027891510e2026c67842e58de2028406182e513f2282430488951c0114ce203851f0a65163e3768a62816b02d44c0458d81be2a5a2a1c7150a861cda287c71d150d120e1a58a3e88a70b044cc41a38ae204965b389ca816b068c1a0835706da0dbc1b5896b120627a448f87170cda049405a81950e72225458384530a123c3c4e5445389c20b545e989e30a423ad407f89cb048b028458540b5824a068c1ab896b06de27a438b80b512aa0adc1b5891f06da240c4ee89af111e2254583824508a615441698bd30e0e147c4f18ecd0c66272c24a81df04f612ec2ea8dd688a72774122812509c20b545e9870713c618cc0ef8de1162d0916285812593aa04944f5824513ba114c28285950f161be4470819516fe38542e889ab1a3a115c3e98b0088a7275409289eb048a27742ca878b03460dbc37c836d11c22f4c4f18515032a385428785d11416347422b8b00848b068c4ea88e1048a2f4c38389e30c66077c28c821b07a238242da424583460db41b780b50b4e275409289eb0df22384282850d13961bd425080c509b2136c54184ab0a5e34747848b3507aa038c496412593aa068c1b5891f06de27a4336835712d61c5c05a8955056e0db448183411372267c46f838f090615444d7888f112a067c5368aa50b1a2e7413e8d6d0446042411281250a0a14344e586f50942031426d83f7080e278c4f98e2d048a3072092c717135e223c0cf8d6d021229b43b382bb0b1a226442a889b0fce154433687070b661aac0b981250d26114c0ce44839372267c46f803f871e19b438b82b7174e2d142b6888f1136226408281070212067c53687e70b1e2e7415d827d108a212442682230f4a207c136803f0aae0a74241845388a6007c129467b8ab62c02187c7250e462c020d1ca010e861bd44e581a3061e12344ee430f832a19ec1f142478e2e1c444b583a113d5068e3a186f505a63c143778a01061e0e2c47083cf079a30244ee81a312d624541238e1b1205091e3c589eb0e2218ec4e585eb02462dcc4478a6d0ed21c1c2c285050a12275424780ff1d8a091c04280c114160abc23288710cfe07420d1c2d30e863c1460489dd0f1627ac3888a010cce18ec05a89550dea272c187838b056e386c4818b73069a223c383856d168a28940cf8a6d0a1204140848585173a30ac4ea858f1e02211c06887db0346360a604c7430dea272c2468a008e872ae43a14b738f1a1e2c4f489eb0aaa37ba3a1cacd039221c2187c2d30e86278c7668ab9061d1d0e2f58b7313961d0c0ca89dd0a1a3aea5c1c6f90ef91d0e3a18b738f321bd4566887103ba293e06682f08e871d0c500c9e318020b14187474393960f6433dc8e10b6a18ec38385050a1238244ea430f861e2b2433d431f84aa0a0c11d40b5857e260405a896b07360d5c3a186cd0daa2f5463a831f1e1a009c04788708e87260405a896b06ae0e6c15f88e117be) (ReplayFast.packedGroup 6 0x2384385850913aa03f406880e3134223d2021c02313ba260413c819501fe008c4ee8279130200f43c681950ace17342c28a9908fa1bb4021891f06ca02d449d80a101ee1ebc3b0830f014a1d543ac89e30cc20d740e1896b056a1c7417187ed0fe629b4412876907160f8414c89f30d7500f601e89cb13d209e401189dd1302065405a893b009e091c06b832712aa2cdc16a8241014202cc061887107020f8413e85c3013610821c0c1f9130202d449d839b12d62da4108891f037235ca13ec03d1396030c059887103f227a401189dd130206543d089eb0e220d9413c8bfb0c46084459e884d07ee06e43198cd113c5090601189dd1302065413c80fe81af013c123803d1396260401189dd0e1218cc4f9821b0f76331c0e782d5153a037c438404f84f2008c4ee8981032a013c4578954809f00f44e5802313ba013c2b489030a7e02d449d89e911c20acc19380d7123e285c4d3889b13c6295413e8bdc81af00f44e582790ac1013e01e89cb016a24ec13c804f123e2d6c71c8279004627744c08195115d013e027896b13d2008c4ee8981032a09e41c089eb0e2200f44e580d70905013e01189dd1302065413c838113d600f44e589e906ca0e7c027891f0cda2e9c06bc89b14aa035c76e895481af02d449d88e1064e309c06b8708809f008c4ee8981032a2b4a01ec9e904f2008c4ee8981032a02d449d8001096e25ac1208247070227ac388803d123e0d6456c804f12aa185c481403d804627744c0819504f202d449d80010482091c1c089eb0e22018c035829906ca23843368ba7113622543f38b070a6e240c1ad810f1316051410e803c87031e2c2cc85cc848f260447085b48483008c4ee8981032a09044f5878b0701090601189dd1302065405a893b11c202b448f866d048e2254583889b14aa1c4429b89030d56090229bc981016a24ec055861716162a1c4aa424786ca008c4ee8981032a1ce45d382470f3e27aa25bc4b7004627744c08195016a24ec47080ad123e1c5c241889b14aa14dc120c955064e090461345379302008c4ee8195016a24ec47080ad123e1c5c241889b14aa14dc31985b3103914de4c088e10e0e1476284839113a912de25b891f0e2e02d449d82b506ca09e401189dd130206544708483113629542da80ff1dba02844aa832705bd12de05a893b004627744c0819511c211aa1b2c02313ba02d449d84b713d20d9428e89ca896f008c4ee89810f1a12da28ec341016a24ec000835106a60d1c48f8903009e25aa25bc9810682008c4ee8195016a24ec47083e307ba16d4153839f123e0d0c4b54279804614844ee425b86ba0c241ee82ad1229013e01189dd13020654520804f029105f6396877d0efe06ec0be8337066a0b3c4c941bb80220b344c9833881af06e450089f2814b008c4ee82790ce6159c28e853713ea128c58040878e2e120a021c02313ba1e3402183731cb60c3a021c02313ba0dcc46f8e5b0cf61d62011c023016a24ec0dd80a5016a24ec02189e90002272c59b82d513aa1eec2858c0c80872604470839113aa142c12d8043063203842da84b6808723844c0839113aa096c37d89eb0b12142c16a82fd014a14fc56e8e6701ea03f405084cd1396010c63e8d13160e105c429881b0b56053438387c308fa18cc4f980d71ab22cac043887084b723844c08391014a169c2b989eb14320e9c522878904b61df452b8375083601ac0bf80e1115e1a8407a84cd1b5515ce47089810722275428582d50b1215cc068804313961eec60640438a1602d449d8cbf1076285440c87071206010c4f9457391c226041c889d50b12142c052853f16722b744b58e670e3a03d407e80a1099a272c63e882f160e29b4429876518d216aa1c8c0e50ebe2b74733425b8df61c841d387890efd04961b9872715b2201473340238ae6008c4f480a5024a157c2b88b01034719cc6de409b8996134407f4023824a02d449d802312d6029429f8c3b1136295442381b90345008e04d802316062d9c5a4870b13c6272c4ea8505080e1bc405f8c4c8047029439985a7150615f478580b51276008c052853f11c22c0c384870b0346278c31985050372101c1728dfa834723845818a0113c5026e4c080b512761ccc01181a3013606e40ed89e30cce04d631d88f881370a9c1ac80a50b4e09cc09a826b08ca15fc04d853517be1a8c10841a3854e0d6405a893b0e66008c052853f0b4e1984231873f0136068c09a857f0a6a2f7c4aa82b30f4904d61538359030e10d4520804f0269068e05284630b4e238412d81db03b2072c33f88c510e22ccc5414023814a02d449d88e10682008c4f4898106a60d1c1a88a63120625ac48f818704ce013c09f8dff0a6a044c4d988710346118c580822f03b209a20d1c8e11366013c05285a7072209bc2bc822708ae02140374023814a068c4c080a5068202d449d89b902460d3c1a2891f12d6008c580855f0249008e05285a71b5608bc33b82a714fa09bc01181cb18a221c40c880b3059e03d404b8e049373029448185750249267e1d08872925b0e6c163833691bf0dcc701404f84ce238402741c18a922c22052c0a50382278c46f85050a16275458180b512760c9c752895491bf070475d488d86fa163a23dc1870a3203fa0e0c47b0382272c05a893b064e255459b82d50f7521360e78af68f77)) (q (ReplayFast.packedGroup 6 0x24ee03f806e92630aac184817f109908c616682311ddd247e1568084922b004411582671d61240e24984dc91cf1bb460943898942091c3744005800a0e22472c0051aed096e002825a872300141c84125800a0492155c005055523860028a00909300144244845800a21123e9c0050fa50b9600282e48a6700142994251800a094246ec0051c7d008e002802282f700140bd44ab800a12aa46cc0051db50626002818886130014184446b800a11aa46ac005168123360028ee29197001467c4697800a1a5a3e0c0050f8123160028ea8915b0014456462b800a18aa23ac00508e9230e0028e668bcb00142f245df800a177a460c0051d3504c6002813081d7001407545b5800a16d245fc00513f922ee00289c28647001419148b9800a372245bc005137522d60028ce282af00140ab4205800a081244ec0051979221e00288c090e30014519484d800a26ca1f7c00507dd0fd600283f4888300142204839800a2bca403c00513fd0fce00283f2900b00144c84437800a10da3fbc005131502b600280ac8c0700143014261800a09823f9c00513551fc600288388fcf00143fb47d5800a1f523e1c00512611ebe00289148f4b00144fc406f800a01ba0cec34903391e8600286e70db60f8c1ee88cd0b691e7e0fd80d68f3b1b84440836f05e51e561a98a1a8eeb0dbc1f146c78aaa02ac1a986c705c61fd45048a2f112a30a439e46c78d821b1c61246158c2a2e3a147c615051d008e3ba80228ed32c8401146ff95c2008a37ecab300451bde69580228d4718545d946a1963a008a34ecdd900451a5e6c480228cf734140114641980a008a31fc63f004518f63ca80228c632c4c011462f9af6008a316ce79004518ae649802288eb11d4011462994d6008a313cc550045189673980228c1b2d7c01145f59652008a2f8cd710045179e3ce80228bcb39b401145df9a06008a24bc497004516ce657802285f70bec01145018a02008a075c0eb004515f630a8e2e8af3201c01145738c5e008a2b0cd670045130626080228a6f2e4c011451d9aca008a28bcca10045081610280228a07330401144fb97d2008a266c5f1004512de5788022827b04f40114483913a008a227c60d0045111e534802288331fc401143cb97d6008a11cc23900450e06587802283ff07fc01143658c4a008a0fdc1fb00450c8620c8022861f1a7401142d58d2e008a13ec5e700450806100802284f31bdc01142478dfa008a120c6410045081e37f802283d718f401141a18c2a1a8a0c6c6150d4103de30a820681af18ac01140b58c52008a052c62d0045022e313802280d318542fa40678c2a27ca030c5e50045013e2ef80228087185416a403d85820d5c4ca403b85660c9c51a81c31c4100e651a8a1f1bc900de3778a0c805f1bbc5e4401f8a122e1200dc3451ce90016002870b000a1c1c00d8327116a00e4319821703be00f2007c789178d003631983f70bee19042eb8022800b019c01d800f000a00dc0068505003e00bc02180170a1623542508a7709f62c3c37c85a30a5e11dc78987088087003c002800d1102141401b8a9a805f007c0078005001a222c0178708803f141400d800f000a00dc0068327117e22d407e801f032a222c2868016807b18ec46e402f8c66141401c80370a12235445b86390045007e0628f168037003c002800d110222e400d870111aa1bfc0118061106d006e45c800f000a00346d8801b10ae0e9c521401b807a36c402188b5003622e401d8039001e001401b800d003e0d041a18345109621bc017888b06421b9436986e1009e1e3400b850d106e23845bb862c809f296c3ac88df0ac6111a017c02f007600e401b832106361b943708b4d009e163a017c0370a0a354200fc03d0e3a36c4021801b1172007c01c803706420c6c37286e1005e0f2c1e786ed007600e401b80f501fa1334282875d009f20dc443863111c100be01b803906360c8437086ed0076003c00288bb11aa018401780f501fa13343ac875506e60f1c10c82110c0207aa017c38b001e0014006816f032a0f2400b87590b12367200fc8b90072003c0028037001a222c19086e7003e141452c850911a9007e45c8037007236c4021803d06360c8437086d300360e2c007800d000a222c45a802f10de28f406780ab032a007c78b402f806e0dd40c380f501fa028400f878d16c9007e38e82b51186232c017800f000a003400b851911aa12542c48b61115222844538a55077e28543d1882d05c62e741968bff1552113c0d08cbf003e192c045401b807a239445f8043116a013c45c8039006e0c6c1c583a711ce0d1c46a803700d203d400d8a9d11b1006e0078005001a055400d8e7b10dd01a60078005001a06540c38017003621ba030c0370a0a142c07e819511b1013e472800f000a0034440800f001a0014027888b007a010c45a8347117200ec01c803706420c6c3738bcd07160e9c281851711ce161400b8c6d16860702027c8b9007622ea021c8b9000a32c46e1403d9172019c0308069031a003c002800d007a0e6c440403d948622e2011c2410086008c4ee8981007a1e3413c8195016a24ec470804f064e25546bb80a51dba16d2052c3e101fa023c18a8dcf019d013e02789550086272c4c088e10a3a1c2a027c241014202d402189cb004627744c0803d0f1a0d9413c81951276) (q (ReplayFast.packedGroup 6 0x27840b386f31c9223fc3888cdf13a2139c163c0a1018a271c34f848082cf276c0b382c709cf2b7446180f4858f04d449b8637018a272c3834167826a24dc15f867a826b246c0228351026a25440b389e101b2139c16389db161a0a2c44d82070c4a295459c860312ce3afc0508dcc858f246c09a895102ce278406c84e7008a1c441a882c702fe0e9418d820115c60e4402188af0b3a03d44e887bb0a0a23fc05089c70903155473442c7826a059c321895101b21204163459d96a63a3c07a4481923604d40b3895113c2036427380450e220d440088add07222ad403789d10d3e271c75f849501423a3c24087c889cf011406e80e1134e0a2c4ed8643058f16d41098cc7002d0a2e1a886370bae3ba20b3c13512a2059c4d3897c82cf04d44a88167072225f20b3c97d026a2544021804512360a2c27388950cda04d44a883a70df6011448d83510e721314387896715ea1dfc16384d31de6059a273c6fb154a3794273883685171bec02283510cda18e41458895154a379438384e793b61414462428b874e1bec5fd80450e7e13144b382c715be134c4df87b1051623fc00b8555138e147c76c44e3955a1062265ca55184d04d6022891b0cda0d4419384cb13b6070c09a44cb864e2ab448d832703d6132c385850500462642265c0450cda0d4429f80010e7e271c44d8a55184e06e420c44c98bc60fd21c1c04507420e0a12bc04f0dd10946402884d04ae043c12844c786a6155439f44c5868e281a191c7810e52185217dcddd05030b0c162801682db05b41ee4235864213fa078c2bf1da901164be89df008a24dc1b78ddf01e2277c02289370dde030414040f1808a24dc4ef836f0dde0bd417882c51d2901164ef89950dda25f4022891b01e210e422287250abe128c11a832712a20bec4ed81c30c7619a4273868307ee1d742fe834106ba259c15a886114aa0b8c38380a10a0a234217dc4c50be108d6384863b046a276a164c7f30b3a01ba11ac4a30abe1e0c4fa422f8ce608a60f585f483471c9c1ae874307362f7c1ee82a5117506263768c63105503c64ef8995008a03c425580f107ee25f448d86ed0e46062403081a312a218ac10082071a76259c15a8343045e276c40e81c30cd217f44308a5505c6028411a82290c5a0b2c46c8210846b131c191422f840e08042f884a505f5068e6ad840713b50626078891b03122ea44a841898e460fdc4be8aab13a208bc26884cb0592068c0c4874f154236f44ed82351bca2674496871d12cd08d64ed8de5133a026c38e88c3046a259a0c4c4d109960b240d187230dda133c3ab89670312131655580430f75062655589d107ee276c0e1809b0bf6230c1e481890cfa2782164c64f0caa1d2c3a9800502ba230c2da83a303fa0a5a117caab13a21c8c4be86ed05921984339864f0caa276c2eb8de510b213143ac8af506ba27844b3871d045d131631c897d15421d34383892d13e6259a164c6390e4625f4376875d0eaa0d7455089670e3a0ad42718706831301ac34d8b831c9903c64be80f10311068e31b8dbd13b503c663180f1059225445bc863b0346276a164c51f05910c5e15d819c8593131463186ed09b602cc06180170bd20b2437484c907460c5c23044c995c6038407785b507b21d3c1f044c5898a1324191c32301fd14b630187f086471b6437388c303220e8c3f8418992fa246c376852d12a2139c37186d9094a12844e8851f03122a0426b89db002e18ec5fd832310920e9c120896713c2379433ec71d133914b637684e7094a1b8c5bc863b13b6139628f8188864707e41918b3c88c3230c07e40f18dda1b7c36a872318c62d5c26a84dd0a0a03c405980c3086e2bec6378950808b25f44ef89950dda0dcc0228c6309ca1b8436f87250e4e2d5c33e846109cf147c26a4461854e118413782731456072c46c806b051a292c05983d9086a03cc71544e592fa011463183730dda1d643ae8aa10cfa2d5c27281d90396005c28f8a4a89cb0dcc29689db0c7613945bc895089cb1bb41b9875d0cc214b4153812512ce1c7427287cb0166030c57b801689cb276c1fb898b045f18ec55585d713a226742fb4229840e0b24374404592fa0a9c1b986ed0e46237c5508045045e29f449681db13662542022c6770e46223447f86ed06e61d7422282a712ce0ad41a289e9064e25444f582291596180c1d2811f1e3213941398211008a0c5455a801689cb06e40ec82e3002e02841658aa684530a9c4618191045209ac13781d918a1138e4e88dbd13b6175c2718c07114222943d187bd09ca3052271c5d709c6139c3d18865182927ce38e8a6d14de138c60349eb8cee36f43f68a2713d20c9c4a882a713b6207438389eb0722175c60a89d109ca29ba4f5c6ed040e262c0ec81cb002e1294165862c93d32ab4384863f136d278e28f802293bb1ebc19c49d586ba0c224e5c3910d3d26e63758df0849f093c12486b2932b25f44dc899493870f342da89bb81c20c6a4dcc639106e1c2434f8327072225424d9c32713572c0c4ed499592fa26541938951134f09042f24995932a1c224d0c3d90672043c2da499592fa18cc31d89db0bca2544193870b1323271c28285090d3e140c12385e7079613fc20581fb002d262e10086fc93030384037496b868a0b8a1ccc399063925560628c4285170f540c3828b1185) (ReplayFast.packedGroup 6 0x10ac02d8059118e11c41098db5107e03741658add16f6230c4e08ef1180e2d5438e838b12be0d741ec40d988de11cc30d404d8cca1132022c359126100fe203851f0f49005e12a88048007011447f8003007e28dc49b8017064e254200bc97d008a23fc01f817901b204041218cc9030e1aac1ec804d002e07e45b440d981ba02bc0c2870300de30f41d180d882f3040402288ff007e090c035817901c239f40d680171d1e1c0c06c8cc9168d06b60e58af6820300fc153897c81e30aa4150806e808b06b44be803f054e04044ed81db0242011457b80f1126e11ac47089c682433a5c4614101835a04040908706835b0404001803f12a20c9c4be8937054e075c2df41018246040449b80030e0a00fc0eb8505008a1ccc164895112fa0a9c1b58ebd156e031406080b103da0a0400b8c0103ee06b40fd89db118609a457685d707b20f8c07e802500fa0e2c3c780d1084226642098967056e1ffa164c50516223a8c34f870101ca2c7c75241018a0a000c08089c7064e25f44a889a71556010c164817f115d0b26532803f1e32005c061840915020b1c3fc8420820312bc001832712fa272c4a840039356011400188ff0202259c38b803f12fa076c32182c9126e0ad40e984e3138d0b2601f81db1d7a306c3798b9705f50596153836b07b5052639582c8824318cc31b85e4820304044be803f06b20a9c02287330612230c1e78227155a04f4187878e820325f401f8359054e0c244be803f06b20a9c1ec838312f9000e01f897d06e20a9c0228b53146e10d46af893707160e0c4b38717068e0ad400180a11d1e28b40e587ed1412067c44a832b0f261312001c2b5008a0d1c38b838b007e0dc4121899711ae048402387f30c0627844a880030a7e050c08081650ada0cb4037866110060a34504826b0372211a001c2b5068e1c5c61d8a3108f2223c512819f14da000a090c2b5068e1c5c0a4813f0a7e110a026c00701760134090423f8de613320b3c2cb1ca9053e16181cd05ed04d622583ff1052121a01fc045026a24dc48d8167047e028405e80c10162031447f8017138e15540a789db182200fc336873f112a2c1c585883713a214144be8ac90c86086c1e88e090b6900fe09a8937047e03040588017029e276c2f18c110de6011406289c7017a23fc2aa82810142059c01f891b0cda1cfc44a8b07161627442818cab03d6133425b801508be183a0a7c135126e08fc06080b1002e3a540a781bb83f61bf20a7c03f008a04d449b823f017a23fc06289c70142059c48d866f0aaa1cfc44a8b071616274437c814f12a225f431d8707154a030405880170bae17dc25984810376259c15b87170f6d06ee1ab83a10376114c1478784890304d449b814f12a2011431d8167047e03144e380bd11fe15544be87070d9a1c3c269423f9236011424089db0cde08fa240c135126e1bcc0ef82f70dca0a0419fc64317e108fe09a893702ce011419f823f0a7e2f4c28280ff16a623fc2aa89c70dea1f0426c433f826a24dc4be863b029e25443838895154a223c022850501fe057446185b5067e175c43185f703720fdc1788c3906ae271c4b384b307f70adc5d6433f83fe090410c42c7832203fa11fc73f0089059e01f8135126e246c022834106960d544b388ff12fa1cb41d08e5919e23a5201fc135126e036401f88ff017a11ec09a893701b200fc47f836d1cb23a543cc8ab90d3e0cfc383403f826a24dc4f0891b008a0d5401f82c70902053c0b3823f06163a1470342c793a2011438882c6847f011409a8937123606e40ef885f13b5059e01f8481123601141aa8123026a24dc0a7895101b22784399824102ce03143e0851f07f6136474980ff05ea2a0c00883c911860f441ab823f173204f20b3c9d1008a1c444e3869f0aaa125438387c9198602841fb81670dca0ac41628a511d2a17bc30789da82cf011417a82f706ae077c4b389db056e17bc528403f890204d449b89e1029e25442708167048e171401f8e0d0a320c8411a859d1d26262201fc91b008a0d5409a89371362265c46b82c1007d17161208167808a04d449b89e10e22246c1aa848102ce1cec44a8aa509c2053c4a880d91362265c46b859d13b619bc43181b917aa00fa2cec91b008a0d5409a8937029e254406c89e11362265c46b81df17ae00fe01f896689a7011409a89370e762254552891b0cde218c2eb8637037217dc5ea84b312ce0adc5284481923601141aa8135126e278438886cf0d961b4437a86f313b62c344478a6d067e1c1c282869f0fbe09042bc433f826a24dc37989b682cf011429f855512aa271a0a7c14f12f903c637980f103be0cfa0a7c135126e0afc022814f01ba038424081670e1e1c5c388896713c20e6c1ab84d3106224b20b3c135126e053c06e82bf02ce167474a82f68b3b246c022848111fe0d540a780e513a204d449b80a1018a271c34f8555092a31e20b3c135126e053c07286f502cd120609a8937029e03941b68e611b46059e379869f17a6276a0a7c135126e246c022814f06960d544b388ff1b362ce20a7c135126e0afc5bd89e102ce1bcc72480f111fe12041c5839b0c06259c03884e7008a04d449b8711123626c44cb88d7014202c40628017138e066c31785551492223c44d8a6d0f5a1d9c34a812f029e17140bb4481826a24dc02282bf16f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15446bf88f684ab07544978255080e028c0f586f1009e182433080eb137a132c238846f08da32cc53d884f0e1e1afc5f083890ba5095620380a303d61bc402786090cc2106407589bd099611c423681a904aa20fc167809312be244438b853f14f5095605181e10831075637884070bba1c1c31982551382075437285d103d2183a0eac63303aa07a429942558de2132c07589bd08e211cc237846d0e222a3c29f855108ee23dc4d680cb12062e420eac6330c721bc413c804f0bea10640ea883f017212944d286ff0dd21cac12a45dd899610c4217842b00ba016c02c85050a16397c46945d389d226b22e8c2c5058620fa2e2c0eb137a11cc23686670c761ac2265c5c5099624ba2e2c5c50ba103662eb80d88ba31c1c2828975018a065407f45cf83f6085a2e2c5c50c7626d22e2c639099624bc2e0c1df0831132e07589bd086210bc215805d00b6016405182390a7218cc31d88db0046013c20c8b89177614fc2448559089a06e40ed81cf04aa31fc489883f0ca6285c25285f11136132c4a445398e1208bc4ba40a781d626f4239846f08da199c05343c38c720c820b6c5950102164a075c9750a7203ac051892f06de092c0b685d1032a11cc237846d07ba0f8c1c5829907861ae20b6c539049603ac051892f06de05b437789c1143200bc25b85c10c9e2a4229cc0eb014624bc4ba85c50b9d05b64d6816d0a16173a0b6c9ad02da14e22e7c83701d514e629080eb014624bc4ba836f049606541ee83e3050e11c42378539000614fc1c18083135201bc284816913ee344a0b6c16d049625d20b6c9750b9e03ac051892f0dde0dbc2e987591e0e05840b645d38ab615940b685a08b9f26b42e885cf0e4203ac051892f0a1226a41c1800f12e9173e17d872101d6028c49786ef08e211bc2e7886510d6216c4168d3309d226a424986c304720e0c4fa875509aa1ed44da45d18c7203aa2e7c0eb086210bc215805d00b6016406c85d711b625d417d872101d6028c49786ef06de00bc33985c08b9b2d9c4d445c786de013c3778c0119fe07ac6ef864d0db60b146ee88070a6d03ae07589748b8712ac26d45c18eb2388c2ad825481d7170c2e380eb125e0dbc3778431085e10ac02e805b00b211c4239846d0a0a17142e589a90a12234c0ca824707ba0e2c29c84870ab6095439187570b8219843278cd7138212dc3bd453986de2f1c2c885950a721c8c76482548b9706242e4c3830eb11716282836f0dde10c4217842b00ba016c02c85c48b8f03ac497836f0dde10c4217842b00ba016c02c824b0b8614142e2c50b0a1a234c4d480c511ce2ae425082f109b606a446c45c38e0e1706075892f06de1bbc218842f0856017402d80590c76236c60081df1bbe013c16285bf867e20fa2dec5210b7706542c8431786920c5a2b6c7170ad9054e38e81528b730d44774402383d6008a11ac519046916de0c8891e831308e40c445a780ca23722d1c51f150115fe2d3857e8af7169c2bd44918b4e12422cec5a70b45106e2d3841a8007174400145998b96000a2cbc5cf000516562e680028b27172400145918ba6000a0c9c1930005065e0cb80028303060400141838306000a2b7c591000515762ae80028ab7156c001456b8b8e000a2acc559000506560ca80028a2b145400145218a42000a2b4c5c30005159e2de8002891f123c00145658b72000a28dc5b70005140e2cb800289f716ec00144e38b32000a269c593000512de2ca80028913159400144878ad6000a240c489000511362b48002888715bc00144358b82000a1c1c56700050bee3c3800285931e2c001418f831e000a125c78d000508e628d8002835b01ac03187f681d7028c120824b12ea03ac11781ad13521e0c01141ad92ea08bc0758b67000614843858509035a06544d68675138108be0518241064e17944a440eb8146092c1548975048208bc4d480eb04aa08e44e085e5035a2524633800281d7028c125822f135225d4238846f0ab6158c00188f716ce345419389ad01d62522154c6eb0cf213ea117c6eb009e090420c8407177615c42af81cf045e004c41f42818482278a12ac0150026002c41f424b849625241938b031369092e0518213848217944ba41ad8f1a028c1208521032a2bfc2f28949153a03fc12d8913064e0344050895f06862e8a0c4c6df0e461c940c441a3848e0c8405241798a9232ca080c47108e611b43888cd8814f175c54440a3955a028c4e081010bae26d42ea8327129225d437d83a717f6029c5ec87790da60b2c41f812583c20cfa053c9750146270419389490c721e2c001895d072226b2051c1010bba1af40518c31114a1ef45568327129225d40538837137a1e34001850b0a1a26b455589a881472ab408085dd0d7a0c9c05189bd1de222943de80a780ba0164238847308de11b431c8cd918d6188433681f3053e1f5c3f440a392ea0c9c4a481010bae177435e86c5130e10c4215805d118e11c4239846f08da1ccc47281a311ee257c1a2863919b230c463588a9114a29543de862103e61f64409867104960b8c05380a31d21040608089b50c6e0364432885b1bca244c43388a308e211cc237846d155a2a241938667129225d44de812506e6257c52289c10e3a301a080c9750c8604045d48948820318e406c8867114611cc237846d02020a6468f4101930e) (ReplayFast.packedGroup 6 0x19840eb8165054e01e41f1406180c225e203cc27304d601e41464061854e19344e6836b0c56258c1ed83e300c20d340c388fa80c30e2c12f823f0c9a27341b5862b12c61c5c39c888f112a067c552821d00f21fcc14680610c5d0876139826f0372079410e89c904ca0caa146c15f051908fe31d86391392075c11f464d8dde193212fc25f152a2734326c9790f8e199212fc25f0de61932338c6f30dca0b14161833f111519961b58c2305472ae4445425f92f20dac12f815711860ea415183da84bf27244bc862b12c601841a688fb06d639640c3825f07c501864e7836b0c56258c38b8eed17a6223c0cf8c2300c2253415b838f065608740eb8165054e357c19d8aec80c30dac15f8061032a06446be82048ca710e4222867e8a63091c19085308c9b3b441b589788c5f3bdc4e4462b808a25e2312cb03139118060c1819700dd17d642985aa8b9f273454a836f1da115ce5818327126609042da863b0e0e14140ae80c10162222c74585ce827b258c15b838f17c62e74344821d0d1e04f21d1c3091abe0f6c1f1896311f60e2c4618c4f052a0e8c14883a9111e25344e78a6d01122f8c4e2868f0ae50a36146806e8be31be425b877e88f30d4c2a8847885570d6415583db032e1eba06cc20701b117962ad848716591776072819501f9174e251855913e917461b687e28b9b029c5e585770025171608e8eb100d636522dfc36f05e10ffe1ff8811031516360e18de510c2147c52a8a0f00b1003e390800e8a731bb439087890eb2237c662422d845a19dc135452d8cee391202ccc431496381a026c05900990c5e02c8316833b01640ce450180b22e6a265c059142111d602c8d2e88e701643d9443380b210ca238c059140911be02c8b8c88db01645b5443180b23222217c059150910ae02c879a8787016440f432380b21e9a136c05904d90b6602c8c1683170164410405f80b2017a097c059025d0406284893481d706542ca40a781d6029a06cc2010c51029e06c80a70e4a1c8c36e86eb0026005446c8df681d7036436e8643080a062a06cc0a70e4a03640ef8bc281b31d2405386010e421d1c36a87250e4619e4009800b002a0fc428088810e820b645d48ec2814f029c07587250e462cbc37586dd17860362075c1010e4a1c8c36e86eb01d6004c00a800b07de183c30886330e921d0416c8b79175d0b6612a81910009095636a86e10a5905e6055894c82031c943918b2d01d719e450940a78dd61b74053867901b3101430840a78e4a1c8c3758013002a002c3ce40a3891e1082030c3dd07c60e94426405d83be2ac202dc3db07ba0ab415287d506461f4a02cc46d08e2016402d805d085610bc21880eb137a01844d48101014624bc05385490a1a1c1c2d586330c6e214446d8a1514521bcc0ef817907ee183c30986e50cc20bdc0508d6a814f040403089a9014e1f144d640a781d6029c28184b713823bc445088a514521ef44ba8101014624bc218805900ba10ac217805b01b2236c3798061135203ac4de81df0b6a2f54663895f0ba22924600836d11ed029e4ba85150202028c49780a700c226a407589bd086210bc215805d00b601640ea82550fe61ebc4e0895f1de222844528a290f7a292406c88f711b6063c1b687a118010956053822f8a2a065407e83e10427038c2da41d5891e065c001410183aa26d45e981d5136a18ec07589bd0cce14e44978213014e01844d48431085e10ac02e805b00b21414284850d11a6091c190822f0b6613e46f386d10dbe03bc001810112ea123c4e085610fa503be07782f6845f10c402c805d00b610ac217806113521424469850d03aa26d431d80eb137a199c25b8101138105e607589bd00c226a42a4817910a2285442e822f09860d0416c80a105e224ba109c1d5136a06e407589bd00c226a42e286670c7621dc42d8a291c5a17e45e984b51a9907d6271878083ab07d44d6806113522abc12a821312920754193892f07131bcc0ef830a84ab084c4a481f5135a01844d485090e160c9c549892e845f01842e641d5809e0c9c49781df0de607ec2df40a792ea01844d480a70a1a10c402c805d00b610ac217850911a603ac16489c11de2229441285c511b6075449780a303eb091c1e5823503f6179c205883e83ab10c402c805d085610bc02d80611352029c28680eb0592270477888a5104a171446d87bd08e611bc0ea86390c4207b454941d58de601844d4843100b2017402d842b085e14244698247064207ac02782350a6e13043278b6f0c1607a441f40a781d626f403089a9086210bc215805d00b601640538bd311b625d416489c10e2207d43858707106e18cc1e18247009e14dc260822f0c9e24bc3798d44814f03ac03089a9137a05e44278a6d1de227045f08a8b086210bc215805d00b601645e9883708ea236a030c061135a132c0ea8c5b1369018612a8511014e1b8c36b858d125e028c13e806106420e041c486868b1b1024288858c814f07544da80eb137a132c218842f0856017402d805904aa199c31d8bd30a720404053850b125e270446984090dea174413c8cab09421bdc255458d8ba2163474943898a6212aa12ac1d5136a18ec5e98539125e1bd42ee40d98c6e03620eac1d5125e101c05184cb086210bc215805d00b6016412a850b0bce234a12ac40701d626f426582550a7e)) (q (ReplayFast.packedGroup 6 0x27e05984a502de230c0bf809f020a14fc2b8855f151a004c38e8927059e386204fc0b3094a1b843928727192a047c5e080f3013d00465a483270b12142c3888c6d1142229c51488550e0e004405984a501721cdc29f81058a3e136205cc7350d5a16aa008c4a50022208c34c88eb0a7e147c4664089820a022416280b905ee077c2858c8b058a2d2405c82f703be1e6419385890a1617441b7810917a62792084c34118da22845148823174e32d43378900811300444bc86651da2173c1c48917068202244e441058b12142c27086151152228445383bf145220b442a83e9006204140848979139a3a2c7688e590682208c47d4109818a1f04691810905e20bdc1a082c3110a22b429f86988213077c61a8d37039a21a438888ad0cde28ea082c62b12f23b3c74680c5068231ec1bc82f70bbe243c15882c30e3a0aec6b6832b110204240828107044600640ce85010aad18ae3998ddf0b9e03143e085bf11b233ea30acdad112216ec2ef80c50c23173c4bc45df9ca2256c68385be8b77260c69b8bd512d9164e4f2893d130602f41b68cfe8ae724e414089328aaf2a3403ac0750b55137e49289f111d90b8e10c821b03fe06e44618c9d05c50e7e337839e80fb01f42114455918603fa1d1c87113b90e7e0e188f8867f190c57e42e78dea004411c88ca851b0a1407b426f8b6a0ab408789dc84bb11f43538d3c830b0a3412e89e70cce09bc4e7833f0a0a143412f89070aaa1ccc12e818514921cdc39f896f0e1e0d041aa82c1130a248c75e82a70f2e245432981d0830b09bc4e7833f0a12276428282e70a1a09744f3888f112a289c552818501621e5c6d78985032a03f407185b50436084412081ed03ee175c30f806f0bee104c2478cea8693152c44f425f817a097a19fc2e70e0d0c7e3af80e50b4e2582173c25d0e890a364f6828d1309061628c80fb02ba037c4c285b503090a36377836f0f7d09be4c280c504ba279c137851f1b5e2a5c06f80ff13b2316c0ca426f8dea03143e0830b05ee0b0c137425d83be0b9c4e780c5113a097414642e78c861bcc3df838903be2a4c10d898507a60f1c1738639106e321c284822f13b10b9e02781fb067e215a146c38903be1bcc06282f70dca0b0c5dd8856830b06144e786f50f82053c137cd2310ad06166d7821b0a3218cc07f8c870329039e06e80af030a039c037426d8dda0e0c3aa40ef884e115421240618bbe0374318405b92f2016c03089cd06de09ba030c26d0c72016c3798061122e077c5ea8963010e223c0cf8a6d106e1414146895d138a3b4432183910ce2086c1e380ee851b09b4030891700b61bcc0ef8bd512c6021c41b8505112e20944478a6d0e2e19b431c828d05ce273c18f847d0d761ac414c8689069205b43f987808693159c1f0848f0fe50c7e28285ba85cf1a3c60386b10b0a11f42c9428d80b609b431c8061122e1bcc0ef8bd512c6021c4478a6d0e3e19b414689cf192e2e8414c838b05b10a361368061122e016c37981df17aa258c04388370a0a223c512828d074e253476882b704410a36399805b04da0a3450581f505b306541f041f58c2a07d42da428d8de60db40ef8ca884db09b402d42738de6013c0f581df0c1e00a46da8a9301fe0574142893a84df2b243798ab91192222a136c04f0de6077c19f86fd061607ec445425f96a603fa12ac34b140d087e2ca8457000505de2438754827b2e1c5398ba080b7016c4b1813d12f2056e036839f0b6a0c22036c2c107b60f742da806d02b61b34397833517aa2b3418f413d86ae25e202dc05b06820ca44e4863b00c2245c0bb821f129a0adc38389790a0a142c2e789c5010e223c512819f14da088407786db0dc20b9c17480ff07a2230c108813d19e6273a077c94d068203bc07f80fb07a2230c06f813d1d16273c17b82110df2137a077c2eb05de02c4060888b01de03f41e88af9118503be07180ef0b6a0f82110c38b07920f1c07e80ff01a20bac5518310843f05dc4e4863b12ba271438387010a0a03947528afb1d1105de02d8341139218ec03089170cd205dc4bc836f139a1c5c043888f112a29b4552821f129a0afc32085d71b2617dc0dc81c504420a6409083e0844318ec60f8a7517ca1a244e7813515ea01c412a421f8e2e18ec5e98505032a0f8414c85b5183e11f4001858509c6143c4e7417780b627244bc838b0682018448b836d06de0f241e388fb139a021c4478a6d02ee273c5d08bd30a0a090407f82eb043505de043889b0f5a223c0cf8717071619a4467898f074e1fcc4a68071056e15b41958bd3020a04241108223043e1414163826d05b20f0c05087cf0aae05dc097405b9392016c4bc821d04be09961d587f30b6a065c1f1425f843a018448b85cf139e0e2c043888f14da2e840ca800507c615cc4a6421d87b60f740c185b480b725e4194805b0ec2087447d8187017a0f7445b833b12ee03d210ec9c900c2245c1a485cf0e3a1d8403089170cd2021c5e985051afa142c4e2821d129a15cc1d1421d857e081407285a701f9016e4e4863b00c2245c4e7825f11f60d2410e805b12ba253450e89c480b71c1c28589c5074615cc2da83ab00b508764e78061139a2a5410e425f830e22fc1ee823f875616d210eca19001e00bc7118683088a15ea0b2c16b0b2901e630886e5180101864bc836b00c2) (ReplayFast.packedGroup 6 0xcc64e18210862f27645d0896486270c5c108821b02420c4c3198c5701f90cae31a8c56862f16d40bf8303115d0c1e1a18c0e8607141417fc837134d0aee49c89e512d235cc48e42b1927227944b4891d0cda1312140c32711e909f60c9818100dd09be25283f284a71bb42e44225891e01ba0cec193091e000a0ccc48f0b2104c6252840907e504ae13e81fb034504a60d185b303da0344624410984720e0c52540d38dde0dbc55c8ddf10de320406085be80eb01d4475801d11e2024447d850901a60304058886f02122a4c41b81fa821323ec2848bd31201034e47880b9832a027e29080fe8123065411c858280eb0c9c56a403194da00c420b8ccf102a1c641e140318ec609ec05c80d2803b297c008c09100220e5c1c785890a161d84018809f092a2d2417f8307197e20ec5f0884f0e0e042450a87110a921e8c03a85ad0f9a0072084c98312da0424482409f806202240488011071e1d84085809f11de23ec093c2c107d5027e04f89630dea302c28f86e71c4a20ca04fcee1013d034e323841700db205c0c540318112142c385809100220e3c1c5850b0ec200c4094898312da0d5c186806c8063004418382ff01220e541cb838f0062260c4b689cd06ae049a018c5890a161c442a88031109e21445368a291ba21cdc35287068063154438885890a1601d42d5812b17c229b41f6803109d6374424d80d282571c4444787070d5a1cda094c5510e22162424a81551b1a20bc4278e0a824f1e6437a8acd07d60b046838d0b05e1042e085835706c1042e66d895a8113024449e88b30a16042c49980891bf1047e15288c282171c440088395072e1624285849502aa042c6c68b4882171524417884f185a01d42d6812908e504261868130811317ac048893d0e2200442c4850b095e042402781eb05022e2429f86610e161cdc183888f01122f84690410989c2010c04440d7819a103a06ac013002a1712010c14300420512048c50b0e0e142c3858091037200441c780d501531bbc05282f11d720bca048cd2900220e3c1c5858916920c9c18380d70fca20bc42780d50dde029408480a90e4e0b046d28b231ca20cdc0d38091004e18ac4404109814a142c24a8d2d0a9616b42d584bd02561abc35680a1024e094c7288eca81ab142c2c4801107160e3c6948327060e035c42780d5105e0bfc1ca8397125622cc21883230c76203c01a85db107a20b44518109092a12fc23a86c9199e191c237801c821324e40278633126615cc0cc8b8881af18cc2c4850b17c229b465f84eb09de02a435f8413199e1a2406b81090c760222084c727014a0b046d28b231ca20cdc0eb81cd03ba02444038cee81ab01d429f8e650c7612142d8816f01aa029464840d58e66209c6968929124e24e447583d90e4e013c0928ead10e209ba03ac0750b59034e3468693044a107c2d5854f08e502e65368be10b121b0c27486bd0c32333a054c92712c6029406287990bbd02961b18ca2811324cc3dd8938802334a45a483270112142c00889291256162412080a50e361c640548be114da32fc73f876b01a2104c20b868901ae20540ff83c31186151c25f80f510a2028450a8c7c81532d2419380890a160044054893d1252029438e892706ba1c6438d870f048224ac2c482fd109e12fc3838bd307861dbc49c8827102a090c15484171a6620f4451876b0d5216ac2d8853f0a9605bc75688eb19ca29846ee8dcb00aa0ab459e40a596920c9c04482410a160044054893d125224ac24a85890ec22d846c688a1114e20bc427882d0e0e32fc73f80d10606104c20b87a3102a02942a085470a960f0c4758645030e0dd45c580f50b4a1e7c6e540a9892a16243888c6d0a923634453882f109e20b425d85ab1cfe090464f40a5892a202c00e40898a162d240088089014a12bc2c484e10ec209040548be114da36341f48e7f1b5a1dac38d87190172104c20b868906de171c40a8d2d0786152c224851705ea0bcc05081dd18fa10442118b0708fa17d2054c50b16920c9c0088089014a12542c484e1105e213c38380a901722d8445088a7105a0fa465f8e7f0606105c3d18815102e203c00e85410a92151c2a5818b120a17642c940b98e221c744b685bb06ae2ae2054c82f0a162d240088089014a12541b780a90e3a34b42a584bd01420bd416285de8153142c5a48011011202941b78707109e20bc24a858909c22d8445488a1114e0efc41683e9197e39fc06a80d30606105c3d18815101e2af400e85410a8e152c1e1810b0c960cc4696401d897a12ec2d585ef08960072052c4950b1222f44b88ecf068205544c18c7b06f20d8c2a5890f12b61c7415b8dad1b1a2a34454882f02e60efc25e80a9062d022600884951692142c37986ef011225fc4c187110a923634417888f09761c1c2f98736811309040088b49064e142c044883d114622445e9882681131b2c36785890ec232fc73f80d10826029429b81ff03f6230c07a80b10182201a008c7610022022437a86ef013f0c3402d408980222d24193850b12661bc46fc401196920c9c17e80891266004428584e10a3e381c061887d04fa13946fc401196920c9c49485890a1612940598011127a027c1ae89271b5a229c42a851f01e6363c26c409f96920c9c008893d016624a42c4850b0172027c079c51f01fd02e6252851f1889))) (q (q (ReplayFast.packedGroup 6 0xd941a083af07360d3448682c10e0e300418c439b91d2243c1d7839b1cb10f0e06d85b480ef1acc03b86b0877f18e431d891d0a2a111a1d7c909074b0c5c6534365862e242c1b2839598de24221b2c395074a155439f88950e0e20dc58386330c7631f4261891d0a422a4c48c83f7009e10941b284c0874b0e6c4878e5911d10e6e5e9805c872b0e54385439797ae39644868a4911d10e56333891d0cc20c5c4858327121220dc1c842b9857212621c8c6f300ba133219fc0a71ac10c7e581891c84af029c12b43198c76247206ec2010482037213bc4a10a2209da18bc005121d01de03b847086271bb43c4835d1c450c0e0f0884a826304c426b42ff848204aa165c5e3067d0aee55c8ef884af1bac12b427786420e04529816b0b3909d605383750eae1d642b182158ce63a02107c7130d1629d20e3c0c1109506fe2af8bbc834b069419685270a562df20d2c803033e1edc44785250e790666125877482df190c10d415f87b20f6c186860081d3361477640e59bb6021a015c02b042103761d285b50431020637386d90fe101fe0c980fc808300140cc870101ca2bec0208881034a00a401380e5000a1d7c28c808112fe331c3218a7104c201fc2148c3d08b212440c040818ebe05bc0d280290bce146400280c312f202ec47880270e0203942eb80811ca60c6c37381ed03fa2fcc27e84130b0a058431b861f00de21ac0c988550a9614342d640819be609840af81fd043601bc3198c87032501060cc81a501420014074892912e222f406e870101ca0b2c5fe84a9042a02bc05981ed040223c44bc875f0a320c7c0b7896104c213fc3bb8adf00e2064c040841312b6152c286820f12fe18dc2eb861f10da219452a87ad142a0d8452e81c3038e06fc020420f8c86086c21486070bfd0696072851901f503a638080e515f6001415f867b1d063a1475240dd8e02039457d80050682037476786ef13063a0c72782f1121e3c54746835501d223c206ec70101ca001449480dd12b617b456f83ad04ee0ebc100806f0b4e0c6206ec70101ca2bec00283290686360448780dd1d3222020ccc00512f503e63778e0c81cf08e426b40dd85962fb425481fd01cd026e1508e96800b0e4404d8005034a09d42da82190c66321a002c1a504ea16d407c8303032a03fc1ca80dd013612bc10781cd085a1aac0e781cb014206e44d3800504960bfc15d83bf126900160ca80ff06260014301813b03310bfe04d850905fd083e07c8303032a03fc013839501ba069413a85b5043218cc04d8b1510f506964d38e850349082e42d8862834b03e40d289a701ca010c0fc80dd11b2082c21241a583fa230c1cb409b81362b6c46181a5041e0c5c44580dd072f0c0c07e431781f2269c0f0802709ce03941f641a581f2069459e85b504eb0e944dd420f934e2aac021839715b6230c28f887f115e20e42da8b3c8137269c07c8633041e082c1c8864300860fb41f4851f14ca026c210847d078609d4201831712ba21ea18bc0f90372269c0e5841107160e6c18b841d083e19a421cc95d1231107e69489d2883b218c4f3813d12d10c5e42c8a6d12ba0c5a208c19117b20f645fd830d0e9e188a201c603092210dc22b862317f50f0e4d383910086147c2108a65032a123c2408603062615a43118bfb063a201c22086d3185d09d61d386fb06362fec18e80e1100e110421b83f30da60f0c61784db0f1202fc2bf409b94ca147c321839101f2082c107863307ee236420e84030336069c0e5809b04ea0e9c77a42758722269c07c81b905fa10440c888c30c0609d414b8689083e25744e9441f8bae17ec42c8a270c36187438381f30a161f72208c51f1d460e444d380f3014202fc02b85b70c060c4c1ec830d06ba1c1c285893513a60efe48c8965060f0ad4183409b934e06541df88af013602fc2c8859900ae0b242d085b7088a180c0378069052d0fa64d380f90722190c1f689c51392316c0ca83150a420fa407088b5083a009420885b7087211743bc841b8b4216621f4c9a701f20e4432183ed008618cc0ca83150a4203742108e8b1116123c0d481cb0ef20fa44e743ed808600ac01382c7138a272462d80b8858f147c2d183bf058e108422b849087d3010c4e48933122e1a3c3348de5154a21e438386b10a0a36a21e1c6fb074e1f841f0841b03290efe0ca823901fd0e5e06e80b309cd0e5656e846086f302fc0794361856a25aa198c807088210dc2bf8c2e824305544f240f98242269c07c83199d0a03f218ac52101f903e618c81fd01f20c5218cc0f90242001410885b5078e26ea18ac0e1062a2f640374121823e0482189c3e1115e16d207cc9a706260c0c19881fd11862fbc02180f903f20c641b089d9134e2dec164877301ba18e443d8c87018627121b0c303066207f407c88c3063203f407085b5043618cc06e81f906c22574164436190ae030c58a89ce86330cc40fe837901c201bc18180f906320374068836103f207b44d3839701860e521cbc4e100860fbc21088c5091e21a42858d1a872b0c0c19881fd01f20de407085b5043618cc03780dd134e0d84270804303f22c54445802908422574247437986060cc40fe846086c30c0c19881fd01f2230c0fc89a701fa22bc06e80e50b6a01bc021887b0436030c0148633138a1084643848e81f3230c163898101f1) (ReplayFast.packedGroup 6 0x3c7c07584ce812f23a4007890f012e24341a683451242239c484409791d204a407780968253003c37a86ed12120d4c49040ef8e4e1cc43978921164e2fd40778396812f23a40948097121104a601e800f06820c5c485832706a6248478f875701d7157c10a831e812f003c1a08276807b003c1a0890f012e03ac49186f90f1224842398917094204a4474834d06a624344848453007a1cb416086f5019a0c0c32e81b51182221c2e14129812e243c07589230f1224842398441122d03be2398917001e0d041a98277121103ae3b08097061a03ac094809702560c84123890f0bce08d446c80ef084e378424841298ec2025c186824101d7003c1a0831712162ea441b89090a1a1bbc48b805d0575025e487824b059224844918097048218cc321891d0e12243c18b890b064e242422588e9032a03f406f80e308b230d42da8917042215545824097812e243c18b890b155a0c9c4848195013e0c5405880e3186a02762da821a812f243c12589210592003c1a08247064203ac484844b11d20d3448682c10252068c26085371de61964222833d1d62027404b838082530c8412386e309f213ec21340eb921e092c16484710642091c490800f121e18ec48e804f0796130429b81ff1de6193c1c889091b6e0d4c48688e90fee123c213400f862e242c007891707aa2424159832701d60e54490836508e61c4428285091232106450d8b790fda28243198a2514da225434c84b104f6175431c83bf0af213cc094442d83fe086220cc3951242003c48b83650a12106448c4395862e242c1ea8909064e003c48b83950a1224642168419143510b63f68a25121e003c48b83950a1a065412580eb062e242c1ea8909064e096c2238314872b0c5c48583d5072903ae18b890b07aa242419382b3001e245c487892301d62464284849506ca24840248789085a23a40558e13149a14fc386863b123a1bac58d8639042a09e42b0814909a6180422ac48f0b2d10b61ea8909001e245c07589190a120c5c48583651242243c4918789085a247421cc327170903ae491800f122e03ac4908049121e03ac4908789062e242c1ea8909064e003c48b8b67082110661ea8909001e245c48780a1015611ec47444118a2a12dc2f881d50fe503ae1ea8909001e245c487800106ca11cc28282c9096e03aa1eac00f122e243c172892106ca11cc282850912320f5449182c9096e07543f9822e87ab243c007891705ca24842398365032a142448c809f062a02c406080e3186a212c2da821102de07b40fd80e912390e9615b838f0e3a0cb45ed850e85cf243c1258461014e1d5a172c90f06de1bbc16ecab9186a243c377836f05e20bcc060841084ef017437a87991df108a612585ca801f0b74484890f018a02e418b890b001e248c48782dd1212147c02e83eb06ae24341c788e712421c4422088e9018a1bd400e88231232223c6218a6d170214c413b400f85ba2424487800f0a3e01741f583d508b1017637380cd0821003e487800f0752147c16e8909121e031422a400f801e1cac3948b270a3e0b7448480c51781003e16e89090dea003c37c84a10a222e0c181877f0cae166c2558e56801f0b74484890f001e017411c845704520b9434d860105cd033637a8409019a136a172c90f05ba2424007805d04520b9422b82390f021594173c39b01fd0b9611c86f5044a0dfc34d86d70db2197c11988ca845308e437a890f0452128c2698559158e0b9c2ca87810a7a032c0c187e702360d5c1ed42298472243c59384ab0912120411284d708d2019406580cd00a1017648c850b106e0172026c6670bae364c39f85430bee15344a5804c80bb2464285800f05ba242437a8e9d005f101c114400f85ba242400786810bd600bc78582e5074a017420c43a59a522462172c4070dea08e426a86e711a900be16e8909001e1a04327860d0efa18e436d843904722352007c6f5121e0dbc007802f0e42388c2af8b270ca20b94181c6f50df2128437484110812033467e42e5921e0dbc017800f0abe1c8410a891d04a6316c48c42258c0216542c884e304490b7623b8923062e242c19382dd12420b9438484070e421bb431986390a3a09e420c804f042a0c0c2518d0f0f950b96242891c85bb0c5c4858327063e0e94282831712160c9c1598407093206e416e8a09112a1c24319849b0a7e1cfc33082e519b9126e28289f5094a0c0a24cc31712162de4319853288ef126449084710c6618e418c83171216101c28e821508de157c00e8477123109de123827688e30c5c5bc890a82e705cc0b8847089330c5c48583270e12121448e831712160c9c15986330c72013c20c8b89037219845df82dc890b0c5c6ad890a88eb14241b244738a1a0d92237c2390ba5118610a855b067d116606280f288af18ec31c85c112390c0e0e783028897063c48480bd013d111e324890c8883061c1bc442d8dd609d220fc375030e0c5c48580fd0a32246400e89230f1234643e1441d81961bd45a882f10ba22362208c2c316c5100e3698d0087db343448443e984f2022a1cdc317121603145bc8908872f12242ac8b2686cb0c5c48583951d3a0d9405081df0de60bdc0a786e5058a04944254365862e242c1b285490e161c1c19386331212243c18c81df0de60e241cb8895160e130c1fb860f0dca178c743884a86cb)) (q (ReplayFast.packedGroup 6 0x8ac17f81ed04d61ee4330820b10c90d6637680ff00b2234407d815d079e230c66280df023a385a18fc3270a160d1c1a9831f06b20d96020894286b30c9c0208205129e0cee05f847a863f142c286896312f22714723894c83e7205c3ed841503e6188218cc8d112e50c4e55c8884811f03f404780fe807f1bc43718d23007d099602d8932843b0b24132821c84cf11f46d341bf8dda06fa0f4c6f303be38d20f2c1e5001d076e0f481eb17e105f63e3800e81ab0d743768a7f0e4e1bb41d08789062605f44398f1f0db626342af80d48193190c0ed821a816f099c22680c910d202dc6ea43178a0a1652181c32113a5045e159847880430d64398818f0aba045c0a28021008e0e8a173ca7909761aa423f8031105d0b962908405090210a2170c0150016004c1f842dd83b6003a165cb3d01ed0aee33686b281b3036410382010c4e0e62143c19505920f82018c58914da2f84667811f0ed61b0435f803109d1025e45088a510b6209404b86b280bb0d7402e427b8a921cda13bc359001d09d614c847d183909361ac8392827304e421842498a0e12ea095c12b11860ea415283da847f0f741f1833b02d20a1c037423786de065412583dc805f253405f802f15ca234429641b5959a06d2114c373001d08862eb83f90865079e480863b0442079c47582050e11079e0f3822911f60fac3cc80c50586320417842298c760ca46438195013e02c4060886f039a065417e83150452018c071897711fa0b2403a8184845316d41f1821107b20b244f7422181a6241438b89010c760d0460c888f144a2b5410288eb196a001447682b717a6141411488fb190e14240ca88fd013e0c5411080b10182038c117886f0b6a0b2459e8185048203961c780e484532b5410288eb0dea0244062895d029e1f0447e80cd01f6037c4374205864e079e00288ec81a7001447680d315a906d63cc8c81149e21ba095c3dd047e0f8a069c32701a623aa08fc5871a49025e126824910c5012652a885b1af100be08f8049005e025a082cb53013d00be01783750dda15d405f81c70eaa04144bf84070ce619e43e58b2c820b0dd43768575017e06d2017c3750dda15d43a680bf188625ec2858bd3106e00bc4bf4049823e15d409580491c6e0cfc688875a8093047c0248097817e2d4c0794049823e012404b892903ce047c4bf863b16f225fc05f8228812f047c04b81e7017e15d408286e70dda15d4621822912a6274c28588370a3e389c10242298dda15d4621863b0e0e142c020894e842b0a745d541058dda0412041c63b0105071e37686df0e461c9425584dc8253073c1654097823e079c08f8049012e0bf472081291ab6274a04bc2fd15d61384285801d025210e44f34049823e1bb42ba8049023e025c4bf86ed0aea032c0dacc43028f316c4bd412b967e047a094c935186602260448924823f047c4bc812b06ea04a4312412b8c4a25e41258643155a2d244e2847b025639ea096c9c5003a2532094c0a7067e15dc45881278e4626e208fc979000a0dec08ac94d064e24ca06bc925002224d204bc0a70b1e15d45e585770dda032c06b8097028e10343028115025a0b0c4564049883a0122075c1ff0421025e2ba840f17961bb43e584dd0b9a00541f94083838617f2024c0cb09ba244425288b90259008e39782cd046d003e0118083122e003c1a0803d8f3230d451c4023804600f448c850b075d008e0418917009224840078239012e18ec48e86390b8224241a988e9089a008a04bc083122e08e40248921001e0d0448780970736110420188e907d60d4c4844097809224840e3890d0106245c0078341089a23a41a981271211020e0248921007a11d448c4049862e242c1728909064e00f448c8083122e1424386803d12320c5c4858049003a0c64007834101d5012600783410092025c31d891d01d71bac1734097807a246404189170a120c5c48582e507d901260418917007a2464284831712160b94484832700921bac5c2891c8093243c49187890106245c024803d12320b94484800f06821d64711809704ea316c48e4097801e0d0448788e90af60d1429a852f121a0e844c6877e81070b94484803d1232003c1a0890f062e242c376805d003a248c3c4872114fe2bac3ac8e2311d2157c1a28b27133e243202ec6ed045100f628c800f007a017448b80eb124211cc08f8129048e0c8411a838109f2038c2b781b501060d4c04b88e881072c9c490891708e6071c486872f121e065400783411212112c16089930b020c244ee80830b21071e007890f069a0d1c22588e8836b00f402e891701d624840948247023e0c8427c8381121e11cc0ca84810b22117435b4129921e11cc0ca800f068204a4474834d121a0c241ee82ad0f5d04a64878473062e242c5d4844a823f243c02e891701d624842398195007a003c1a086e70da21b7c25384a90822248c388811f11d2112c00082e10b2a164448685030902123c0378e19164d047e0078341062e242c0918617069a24244868eb105e60bd40d381c681d703ac474800f023e24341a289090dde0d0416e411f807a003c1a0890f061203be08f825a81d7243c0c380eb083e0c52075c03d01c6025e4878187001e0d042da83e280bb0174220890e80bb00f40078341121e0c5c48588e90252025c02e8909064e0d4c1a28921121a) (q (ReplayFast.packedGroup 6 0x6d613e80fe831f22bc0784149831e01d603a8ad481b30a4c10840d3849609b203ac8f1040a23ac03a88fb0dea06d40f380c783be238204bc51f1a7d01e628f8ea280eb23c406388eb00f2025c03a80d3039a1bf203ac09700ea23bc06388eb00f2056c1ab83fd0162003c178824104320f5c121409780ea23bc06388eb00f2056c1ab809703fe07ec46180d301620bc410483d907420c3404f40d3818e23ac03a88ef06ae3204693407580ea031c4758079091a240402786f315260e240fd81db10dd01d606388eb012e01e42578075120e09e447882c903ce013c0ef81eb090637841728521044a05242c04075812e24144788075114228a404381e701930a9c064407591e2031c475807901b223b4069807517c623f434481e703d60e2428a869d04e621ba06cc09711e2241438b807901b2079a0abc2c9032a055a109c24105fe08d441c41d5818203fa069c279048e241c03a88fc818f0fb4478409781a623c203cc8f10c720cfc48281d507da23ac03c890107fa042c0638c870e0e141428488fd0bba0394476407998060cfc48281d50e2201e431b8c870bae031c1f688eb11e622ac282850911fa177447680970682042c5d38d69071e0adc44781c5037a06942b6819f14da0ae40a98332812f065404b838b062a084c1ec40978c6e1c443478b811142025c6a140c780f20cfc48281d50e220fb44758cb507fa240431b8c87032a1c1c1c082a703ae08441c581ed1aae12d46c5407987da23ac19f890500f219b414f40798cc20fb4475833f120a19b4333890115920e1c06382c510de1bcc013802900f10ff63798ac91572232443741d5920e3a8416483ed11d60cfc257815b11de079c0ef816f0a4216d427181d487eb1d84186433f867e23ac1f6c20515a90cfe1f686eb014e31ec1fa833f024e388c5738639190e156a1facea104950fb6480863707da321c12543ed83ce03bc47743a3852a09f20dac10b03690c7e3698ac2824304844f342cb8596086217cc4d1005234e217ac40f10660bd2137c31f053e256a0f2c1e5072a22020f2c3ef018a222c28681e510f620dc2f341e587de0fd462d886903ca183c319895c84430ff411041e38746078c17c4131826213620f1c1e304dd0f0e39183ec823f117c23184d4801f047c007415782ae003a064c0c9001d02de05b800e80430084007424384860f0a20ccdbf001d10461218f208137026c00742b184860ac2155c2ab001d0946128800e881f308c007440d922a003a078c0f1001d005e00b800e8813113c0074405969e003a1f8c845001d0fb646f800e849b093400740db8486036a1eac2431ab90f2e78c800e877f090c6b1417b82f6003a1d7ca21001d0e8e592800e873718fc00743999d8e003a1cbce71001d0e5675e800e8727312c0074119848604621c8cc53001d0e1e60d800e870b338400743819596003a1bfc84d001d02b6056800e86fb31cc00742af84860aba1bdcb69001d0dde400800e86e72adc007437184862b3a023c047001d096612c800e85430a8400740578486015a1b5c2430d09098e131800e86cf090c341436186fa003a153c2a7001d0146121805080ab090c02a423b848608ea11ec2430479012e025800e84d709ac007435f9406003a1acc24307090d16121838686770d9c007431f86be003a0ecc1d9001d072e0e5800e83c7078c00741d783ae003a16bc371001d0b1e1bb800e853f0dac007415b86ae056a0e8c1d1001d0a5e46183d108590a1e28a859483eb0a540c641d5832a0b240ea87f3050e165450581f484d31b9434b423387422682116c5b5184108ae0718314844f11ac007420b83be0b0417b41f39bda1ee20d3c5e903ee08cc0db419b82fe03fa0c5c227001d03be07789d4823f02c475e40d581aa00bc55640d5805e047c0f580d4823f1414285894f0a1a2534190802f084a101c06acb0312a501a6134800e805f142c2868505064e01044a7894d005e0136190824704820bfc11a887f107100be282850d0a160c9c1b28041129a253c250802f009a348c2d1840901862edc36586cd0dda14fc07f80fb02ba254c4ab88c30b6a01a400781d9042207b41498291058e03a427b878512b101a60e1866f1b8a218a026c5050a1a142c19383650082253c4a6833b11da00bc382806901c6037c2da8883167a190c4a9811f12b21be40268243038637944308aa514aa22544d789570dda03543c489411dfe04ac1b0858d198a028407f88c307920dfa026c365008216d459e864312a625144a6800f1ce207b40fb88c300de03cc03880bf11da062c4ab85510cce371433385d7009a223c44b8a27104a187430f86910826105412e881b0d761fac14f418b86e614e208fc5b511062cf43218953033625144a78505023e003c7638e7103da068407487b912ae21943768373045a216c1358cc50cc20034698411f8d1e37945688b5d10b211fc2d4829b144e29b43b281f3023e1c640c540699aa203ec07e8ab511da0284461817f11060a940fb8b3d1ce20844321800f0352069c4a98de5060e2a944a08895073a26bc14b895701aa1c9c1ae8e1900d101161f784da805f142c2868505063e0c9c1b28045068a0104102802f12ad0116193836505ae0d04020894f129a255c017894109421bb44768d23069e003c29c82a7008a2564064895306b202cc76388830422) (ReplayFast.packedGroup 6 0x4fe0918344819f048c06740578246015a029c12300a501460918050823b048c08e411b8246046a03ac13f00e905160a280748283050403a4143828601d2163c2c700e90d861b08074877f110c03a4047808e01d209bc13700e902ee05d8074827704ec03a4187830e01d21dcc57500e90da61b4807486b70d6c03a437586ea01d21b6c36d00e902f605e80748223044403a410f821e01d2089c11300e90ede3b083c4876b1d843c841858f0a06121d9c77b03090ec63bf818487571df40c243a98f0206121d3c4e303090b26164818485ab0b540c243a18d3606121cfc3b303090e4e1da818486f30eac0c2435f875206121a5c3b703090d1e1dc81848663166c0c2432f8b3e0612187c30f03090cb61d0818486530e9c0c2430d87620612184c76d03090c0e3c4818484f309e40c242fb8e560612171c72903090af637c8184855f1bec0c2425f8e5a061212ec6a904b9069638a81a484b70af42c8424384860a9a107c663041d091e0d58768847f0f9c1ff40838cd2020a11bc351073d082e379820a83b7013c0ed416f83be05ba109c5210bb90676290819c82131bb40844153853e103a085c1e114e1041615f86408023250c4bc8341020a25e403a8011058d04162aa8699111e29b43d5897b091a1464581810504820bfc2f382131d0635240ff8156820b1c446c880e880230d041698075021602f40a980110209054e586888f14da143c0cf876116da1c4415b832d0a52054c03a8a2512f62afc28c8ec51b06097c74681ed0a1a300c37e41e98c8607a211ac929064e0d92119c0ed19d22e9210ec6cb0db60bda01fc03f048d074e2698184825716d40bf8e08824333d439c40b7896e0612057c939000a254c1938b67139202763848b4900ce274c026c51f0099008600b82d3039200841ca82f1039a21a41628ab90f322aec36786cb104e2724286866d0a92027439f888f17c220dc38382350c66274c090812b0906230c12180f507b203443b884ed08260fa204ec2d30392008417881cd10d22ae441386cd058a2aec1ca801706aa0d2c03a8969030e056c119830c8043072400b80b1018a21a44e481cd190e019c0dd4017953e008410e8459030a272405b8711002e07240cc80a1016202f44348075039a2b342aa873b112a2c1c58589d30a320abc057809c83332a7c04f40b785a62a7c4f288271bbe08dc0cc8ab90b6a21a40b480c101e9005e01080b706aa0d2c03a89691cb207340ee8016816f1ccc207800f19a621a41a682c3159a07444b44021953e24e40e9823f13ca0d441a38353044e25a403a89c9004202da11fca9f0496096c1f1896906860a9a0e9ca9f000a0bec05f876113ca092c12d823f062902fe05f807505f6045e388800512a624e4159832703a627241718303153e230c08b82a5148d0c0e28f800512a60c9c15980f3011e0284061886905be2cf450482a7112a368205fc00512a624e4193818705c602fc5b38379139102fe193809f0a42101c05f8b790e1627244c480670a120c0a17dc18502560b24002895312720c9c5b389c905c60bec06180b316f21c2c43480670a160bfc4e942fb864e03cc1eb88c304322ab40ff42e3800a254c49c8ba904810abe12086330a3200140d680b1018202f406288691392377c0e68c87153e03f407185b5042207dc0d0806f091e021401286b70b32282c15784650cfe0a7c13541ad8a3202e423d80fb01be06b44f28ddf05f616fa0d6c6330e661c1c28689c909421bd4066814f0661066e28c800512a6066c31987070e120c9c49c80c1017214340d689c8833714640028953033624e40ee80c103aa0bc41e8821a8337146419382df155a0284171819b0b690bee28c81dd1d8a21a217ac6e1186d0af617d841a844700144a9405f80be10bc5118223057a0cba0f1c6f509b2100c0f14287894608e42ac84d883a31b3420682a70ca60742141c521032603fa128c02508450936031848f084e03f4047832101d906a60d486e88477275c00e8956836f158c03a41ad894203320c4c56f050d05ee0fd81b682bf0624136415784fa145407f40af8da21b2c2818bb4813306541f1407b92f62abc4bc4017802e044c0578b5306b6050c03d8435011d01ee1ad8017022602bc5a9813f077e01ec1844017820a005c44088070132039c0d685b481cf0a0c11d40999b9622043558883064e10c407340179102039c5a9801704a2372a00bc88106b6039c21b88070e662d4c194825110fa0bd404c8e5902ae0e4c12683f102f6005c33f815f008e0d7a073c3ef111639ec22680e688632abc43d83ef155a179a128c00104a202b220fc2a507b1107607f80f509e2353a203c521193109661fb81b90649032e065807482f705ec09f804704b21ebc19a41c1869607021fec5490e7d0fb605080bd18fa152c03a4387960e12ec7818706867f179c4a7433d8da215e2199c893090e156c64d89730ead0b965a9807485af023c67b429395de0cf419a816919d10566153822907c501de0ac8076841302fc03a420585ae01d20c2c205030a24fc193820913ce0a4c4e78aad009e091a149c20913ce0b941028185127e0c9c385850913b22ab414942e5830a24fc64782048527084c139c40b0bcd091e378840709ca02cc2528cfa844b1464109c2470425082610281851ab624fa102c959000a26120f3c44d00e9))))) (q (q (q (ReplayFast.packedGroup 6 0x24e400b8353017e2a7c2908315027e023c12f832d045e0ec41d380ec835b008449c83270e121c2c31980670a0a25fc1538a9f0432106404781fb10d1005e19b801683330ab41ec411b830e027610480f2802f254c0108939064e005c4bf809d015f0084057409d830e082404f401792a6027401089390032279400b83510142286c504889512fe0ac41ad80be813b25fc0c389c916ce027a015c02b09b5005e4bf81990236027400b411b939225fc0c3811a83370f8c1ee837906fd005e4bf8205002d046e00c89e50042089c49c40dd877e2a8450c83690eb21b4c3ad82e50a4216542c883a71d92123c1b3806f073e114200cc01912fd02c62ca81810235006600c8303049600144a9801d13a6066406e82031391006600c80b104262722058c19916ce006600b834106ba25a400c8021127200140cc819512a60e3c058814b8142027a058c19b11e9006605880170ea600140ca8019139208e40848595016e0e9c67b85b508860f8200cc00512a606540cc80211272005c1ae8969056a02c411484110e920dd41a0899b095e02ac0a58e75035a38cc3fa85450aa619143278a2f0856004c40689d31552027c2908401011e00640674223865a0eaa0c4c55b032a06220eec443076102c60ee80b10e46034c109c19904262d244e942138332080e556804c83bb008449c89c903ba066410981950406005c07780050ea225a44a9801b0fda289429083150b2a023c068816b01da1ff405b421383322d9c4e44203877e080a0eec9c901621c8c222843b004224e426783c30eae1d544b4834306ea14fc1a282b5015606b64e48021127206640ca82df0fea28bc63e89d30426254c117838b0502066e06883148163066c4e486ed016238cc2b887550dbe06b40cc870a835b14145d8419b816238cc06e814a8333008449c83270445052e24384810b790376010893918ce088a058c021127202c4002895301ba319c4e440dd8e4a37d2058c7250636008449c855b01a61d6c3aa89c906ba1b2c368896904460d04193801b0fda067c53683a503a60ec41e48455088500864bf80b113ca0dbc01040db86820a7c1ab83d4816302c44bf80db13921bd4062851f01ba142c4e984a1019a06b40a78a9701be20e206ec0db139225fc38388370c66008414b845881b725fc05885490a1a1c1c41b863301ba254c0108341053e0d5c1b68a1712d2226c15b8a5501b6066c11240db816214342a4897f00420db414f8a171132215421f8895160e223c5f08a2506ae25a44a984af13a6007424a83ed04f20fec2ea814b03ba0bb40cc8219075e07fc07a80db01a201bc11984ed086a104c245825083330f44121414b856e086c37e85b507a207b40a580f501a213b4188838d006902c64bf8021053e0c5c0cc80c5139215540508a17112a2c1c63e89d3018202c4434873312fe077402b4337800a25fa18bc97f06da0082147c25f07520cdc1d8828f04f1043e160818c820b2774087806e81bb0374033810481bb25fc03380dc80a7119c02942ff832e345a0f4c411068907760ee81cd10d1063612f839f07e5058e383853f062d057e49482c9032a1384002852101720c5404780a10c7233dc076844312ee01ac0b583e1075216540018299054e1a2414786a3031a14fc09d847d088a0b8c1d886db02c604fc0af8933019e31f45e88835127220946f486b480af14540ca831505fe038c0f485b5042207dc037848f0b6e015c01284650d6e1662227c515074e3aba178c0bd05e111361628b3088970e9c2da4447816e0ec2166c2cf059a21f2216c42d0e110fce0c58336851b00246a5828d1b6907a600280c9007e190c379816f03be2a4c14285b51186354c07b81e90c162b241b5836d07a611146418ea10a42059418a41a393ca190c1f98061152624f421b84470c86068a1f9c9e50896275c10081fb085a00fc1f989cd086e27ea225c27313c910b631d89e50c7210b454981fb07e510b631d89e50c7201842168633127a10dc223c447130509ce1398224888f01844ab85210192065405c8315011e0284068844703da07ec62488850ff602ec3f7843c888f1bf46a581cf110910b631d89e50c7218cc22381a3809e068c4eb850b00c22a4c21644478c76279431c81fb040200fc4e6850d07e610b621b870a87e71bcc1c481db11090ebe21688c285c31bd45668ee483cf1bb4104836111a20eba0f1c239018a0424703404581960b1c0f381e2802b1b7c17d82e305c202dc15e851509f1004e05b82bd0765002e2ac8239018a1bd4005801500260fcc022443988722eba221c37906be01ba220c0070422009c07f80f50a2a03b221cc327165d10de4ab8327127910d617d82e31c6510ce03f8c3c84a3230c128808486b3143428589c486370dd40db875a84c3061c1f1420386ea1d6a094c2031c62038471881f9018a24a41018129131608444bf8299038609c413082af17f5098606289291c62080c0508129131625fc18381c304e20d62070c1f90a3e0e5c10880e1115e098418d4431847208240f384d8885f082462141f583a607d203bc68f111e225c5138a6d104a07c460380771701106e34483a884931254124440d817603fa203c3a107650ffe0e583f183b222020fac3b303ea0ec21f4c3a700dd0f9e36586d30fe20f161a5806e86b30c344ad412382460d621a2c1230af5) (ReplayFast.packedGroup 6 0x2c1bc807080930d7c1bc82c901de01ac1b78375011a06540ac8005143201c40c482bd016e14540ab8013015e087c050875100920b42038c195000a0092035c2c905fe110c50c82c907ba01fc1d483ab0aca2d62034c2c900e2112c0344049860e0b5201cc63b002d005671182d08007002c00280170016005404280a300d60b240ca83e107ba0a642da83a7045e18ec33483a913ae1a2401c84590a42027c4e685950006028429f847d18fa2b5c35a40398682255c21b893d027e0acc01c825f009101ae164814907c20f742da83a700d5028e042800b059202b2042c00b0592110c04280b7033902162218379010900ae15e8446802b005400582c9002e028c01580ad032a005c31d801500160b241f083dd053216d409f83a707521a2415d88771452058c06d40ad854e0b62015c0a3059202b416c835504be0b24333863b053216d41d383a907621a2413c82bb14ea00ac10788770e2a216c5148d93142e19ac0e28555047d02b615382aa8147199c31d82c90292028c14c82a70b6a0e9c1d480710d120aec1ee887706820db442d8a2904aa2f9c0e18926814705241f0408d877a249a00ac08d0016110c0cb837906520b2400b863b0cce021417f83410a2a0af40b6821f000614fc23e873f112e20943588689002a0eca046c00b08860ca400b80b7032e2f4c28282d6810b065c012407f87ba0f6c0c187e680e30b2412f835b07621b6c147406b813e148409d859480d305241ad83de80cf0a7c16481950335019624785bc80970e9c20d404984f20ec2015ca750d7a33b2012c5211a6a0c5200dcbd3002d002e012823900160abc09481b500ca07f41a582f50fe2100c07f85650ad60ec2005c0250472006c00b8943005613840058b03064e24a437a80c508b215ac02c400b809208e442189290dea03140f184591d9e0164091827d001615941cf83a107510126172809c8057009411c801712f60af405b804d166a18dc01580251d1a012a015c2350e110096033898314322a842908025055e0104270802b12521bbc15f8b1101f23a34440810d131607e45fd80431ba6045a015c979004a01042848495055e005c03389830c76006c3348aa11432070c015834f0156012403481ad07620c1c18683bc80d301042908585074e13ac068831508660d2c13e40499082012441d402b804a010427082af0a42019c4c18aa10036005c1df82e501ba103404f85950b22023c457895b1b3e02840e98481091e12b41838b2d07ce18b2012c01700ce260c5508a19003225e44a1832712521bbc7678363004a25ec2848c030a42019c4c18aa1143209e401583b3061e0b5413e85e50b2900ae4bc806713062a8450c801912860c9c49486ef1d9e0d8c012897b0a12005c31d801b0cd20e9c015806910761754134885b0bf206e4185406984f23b3c1198069061e0b5413e823d01ea3a0c17582e902f501a613c83ab092e0a441dd4067803225e400d801700ce1eac1b240678a4218ec3378971117a0c9c49482130aaa0d543d5873f0e0e25ec4478895112e0af405b8ec5144e2a944128e8d00ce175c6c985f7037a07141fb83f9096612e41fd895b00d609f4115806880d7097c1cf818505120362034c52104fa01bc18a80710146034420983c10c3e07b4180821102420a6438a827f0996040c0464067816e1484120822506421a8410d81d5089e1f9a029c555142d00ae24a86ef0a42161469984eb0826034418a80fb0ace2d2a012c2bd016e004c1d882951dfa0eec00fc1690629006e012898314322a8408989290036317400f897904da04a411c8318803f00944c18aa1022624a400d8c5d055e286400f83b1033a0d1c1e2401f804a260c55081131252006c62e82350a4200ac055850909c228641d381d312e6007c3aa83e70326123c12d401f8b0a148429f85650a36344c04f841305f2108200dc02513062a8450c801b00ce09b4101897303a622241c18239021202c200dc979002e18ec00d89fb06c9006e01289831542044c494802b002e18ec50c801f12f60af405b851500260ec40578689052a179416a85d7033a01bc227839308260ef430d8bc50035007e00f801680572a841b083bf05ca1d6c4b981d30a421652012c0250056075c025c6f5047203141858ea3043a1f0417b84d90dc2381c07f800b016e055c2b58406805724a40128239003231741578129036a019403582a103fa0d2c1f3831d010200ac6cf4025802e25e405680190486199c31d8b1512f601041b2870700d2145405b82bd03ae1ccc00b821b0422014c120848f034201940c9807f010a0a0c07b8599004a012c16181b10842320c27a865305f61ba4177826a830325ec0208365033a1c1c029806981e20604115405383ae155410d8211048206842eb8053068209bc39f8717056e22545288aa5096617da029c40f04d6014c03442438f5608d2056c0ad031f075c16382f0815b00644bc892918ba0b940568521031d084e17280bd013d080e12f833b04a5002e244800a835b0abc1d983b1033a0c3c1a3806e822f0d2c051806e82271bbc62f8332817f0d344ad40af9542286405b80130b2a0e8c1d8406794322a841b082528043044c43e40199606005e4bf80af00ce25fc00c89e5004224e400b8353022d019e19b8953004224e4193870900ce09e44a981ad12fe0b2400c89e50042)) (q (ReplayFast.packedGroup 6 0xe400b8669003603b402888b3125624f449a86ed0a22128402685d702061c240dc810d124e03cc2fb83f719f634c40df80b30ae2008c21c40f3802e175c00180390cd221645528a2714da21e43dc81f1042a03ca086c0030d1e00e400b86690e3a0e3c0f98bcf020f07b414c821080470d7470f81330045040e0018039002e19a471d827110c60a6c14e8859154a289c53688790f7203ce5c3830508fe11b2076cd5b1265037e2f38519044a00a401b40cd9252002e00b80390015014601c8b788067005c001838f03e600cc02840cb80061c4400b8c19112a2a94334868f0bae18d46e08be5199a17dc0e2829d026902e60018711002e30644478a6d0bae37045f28b81057206f40e2829d027102b60ca804d062a0594012408d860e028405c4051802e18d42eb82b700061c743348ba103e6355c45088a503de1e8c3de82208057005c31a80030d1e19a442c8875111e364c1278ba68013032c3e086f50159000e00b8bd300060024046850d0056037c066829f01da313c4478a25007a00ac0468009053e000c28681530a0a0b4c13282a703ae003c1b9805107b2222c0fb88c281db054c14f883307d603cc4b1810f1185037e004818f011902ce05980c310f9023606f80cd0e6600240158003002e02bc15380ed011a0cb413b8381118605fc0c6818b059a0b3c19a81d9023a194c13540ed819a005c001802b001202bc3338039000a249415388b30aa20d3438b8c4f17a612344478895113214142858933144e2a9442a8935057a01342eb8dc103e206e410881ed0c3e1874209825d1c9630742c281730b5d037e0158003002e037c07680af815e2c0a079c963065a0e02076c187013a24ca06fc01b000503760a9829f080a0c4a066c00300120374066802b053e0e54170801b13990376066802b0032001421b40d98482086a066c02b00120c0c0ac83910322110a060c205054e098204bc37901da03d2004c02b0012025c001803912ba321c06080a3138a146401bc241006e03fa060c0c5018208944e240a3848203cc46182a5075d025e0018097001200e4383895d0a1a24d40268932812f00e400b800b0005017e002894c806f05742da83ae805f097c196835b04460ec41ee83db02c21f9a004c837002e000c01580dd005e002401b81b90a0a017c37a80c50f82025c185814f019a0fba02fc0030a16141400b802b01ba00bc00480370372001475086350cd2175c02d8611119e25344e28551135e0af44478895112e22645128a27154a209442a81f1042a014408186e10d9a1b7c18482f309f20f4c2098bf9042101460158005129a0e2c19683cf079a258c07e8211056e034405140379d4219a44318c03154a14142858895135e2a544e689d7152e03143e080df029e03341f78cfa801300ac001830314321bbc01b8bc706de377c23181c900121e644038366805f005c001802f0c6a19a401580dd000a175c459892b124a014449e83550aa226bc5818707111e226c44a889711321414286850b033e289c3d68aa5104a2154499893503e2218c2fb8215037206f40e283f701b2040c387825f05f60b8c4a3808d087202841fd812f089205c4630849d00bd040e15e802b0006005c081810703da08442da83d71c11041e31a85d70cb6187c3448413082a061412e881b0b0a0c8c0b885ae82070af401580170bae0eac1d88689065e196c2da8aa281b30e2c196808d056e0fec0d2856d020e127a028c017000600bc750893300a206e406c8d29126903663768a1900560af42508d2301b208440d780fb90fa037c55a40d9857a286418182ad0b6a110c06c4051802e000c017802b01ba0c0c077808d000a249415b8ea112661bb428f8a190c6a19a44318c031c762164552850b144a21e449a82bd0942348c07d81911186014422184a1057a1bb450c83b107560cc434483a10d6210e4255847d0ae2047c23440fb800a249404780fd10fa034407185b507c20e2c18881ed042206ac0d440dd830e027406e80bd065603fa06ec02f091a24ca03fc35107f900ae03f802b0006005c06d863b190e25e40268146816b057405a87e70431036e31d86690bae00bc49480dd13060d542468bd312f2141406286f501b5037601789290dde3a844bc80c50a3e2a5c3e084db1a4620dc285897b01be3a4c16183ee805f300c0178e3a81b71f046e340d9865e0ec203fc01701b2000c06d86ed00fd036e00189790037143400d40d9800600ac00b8983091a25e410480b112521bd43e08ecf17a6141426c813701fd02c631d8237015f00bc5e940ad88b2147c09b84d8814707b4188408598b6005a03fc3b9085e051a038c14d0b162e7a035c20102ce0ffc4c540498dde317c767403b83ae0e12015c017000612344bc802b03ae1bd406282f706161f041618d23110100ae31d892900172c0c01787068013388c3ab81e90eb1000e001800b059200140ca800904720e0c2ca83a7016e0092004c00b00060014035836f002e00e416480ef06ea02340ca81590cd20d0450c800900560f842da82a5074e0ea41d886cb04f2175c02186a30eaa14fc0098265126a142424a8ae907ee1484212820d02bd004e334803b02f20c1a004c003002e002c0ca800500d60dd41b78a1905920de41af83c7009201c40c482bd016e145459a81570026087c0678b2f0012110407b82d480e3) (ReplayFast.packedGroup 6 0x24103806a8047006c00b8843003600240c78928803f000c1fa800e8037001400d801f0012082437683b90a3e071c0f38130803f006c01c8015129a007c5bc8932803f00543998009040a02f454a815306ee0a8a00dc00f0012000c1fa80c080330fd413240158036003a009c0df126900463ac81b70029003e009801112f2003c0048019031e007a008c0250046009c0078149001208140128381054e089c04f85210022023c05d892710fa1ebc023837c80230e2c0048315013e14840478169017621f40088396804f003c0a48009004a00640028027086d00960078009031d0046001801703da07cc0fd400f804a00440098019001e007e499832700bd003e0128013005200440048003053e075c0ca800f000a0724768838111161b3c3698d6f0056007c1db402b8da6002414f81d0805300440048028804b000c0128011032a005c01587110aaa199c39b888f14da002414f8003054e075c1c08c4101b100ae004802902a60a7c0ca8003000a0374226839503ae0e043678ea71ade0c540b481d1076d00a60ca8026804b00440ca802b004a00e40148005124a22cc0018711002e002433387370e0e142449a80df0bae01da014c009044d00960088009002e00a431d8009002200145bc802480570044004855500520014028802480530654013893c804b065401389568023004c4bc80170006002431d802905a6012401283b50e22155433387ab0e6e01044bd8181111e00442c28a6d081e301c11240298032004c4bc8243002d004e0048003002e08e400980290e22011401d802b1832223c49486f5018a075c22c8ea306160bdc3e0815d04fa381c36d80f10fbe03aa01dc009007624a2022c017002618ec11c80090e1231740948a65036a057404d83cb07e100a600b80130c7600240128983070604242d18881039603845624013832a027c11c808f0122046c0048003002e18ec0148711008a02cc009837b03da1ee407488670682228c1c0838b0af901160018711002e18ec0028009054e0d4c60c8b79111e0e6451380d91dce0842015c0bf008a32e44934029801206540138005086e1c22013c24b02b100964c180491251004e0fd837a8013002401280270dea03140098039002e19a43e0851f0146046c2eb83551b8d009e00480030072004c0128027032a004c109852106aa023c0ea8029048220e40e681ba8053005c00180130e22306444a8aa501d22f946a08106804f1ccc64383f500b500960048025004e08e40ca84af0006004c3888039002e19a408d809f011e0d540618c19019622541208aa510720dc40fd82990dfa307c0dc847d18ee0c92013c01717a6000c0098711002e19a4285811b135e35f4057804d1269009600480130072005c01280390e0e002400b8669000600e4009871100ae06542828509013e0c54015824100b200a4013840d0852036423e829906aa307a02cc009000a004c00b803900ae06542848315005609042828989044a39dc028894e8057001400180130e22005c145802b116624ac492893514da02e4071857d068208b202bcc87004b24cc02b805e80130094004800300261c4400b8059095e1bd411c80c50f8203fc21884db04fa0d541fb8c19019622540ff8aa5064a06e437e4059804a002400180130e22005c4bc8971117a148410983550f563064020897b06ca223c00880b914da3b3c12086cf0679009600b80390006004c02c89430012009411c8929051616e40948201040e09042ea80b501fd01664948057864e08da012c979004724a402880848013004c00b80b1125200e464389790dea3b3c00b8013000600e43888c8712f21ccc0588929018a1f0437a8341001230643838123112a14141608aa509b6096417b4013804a008c009805900ae02444e6405780b200940118013007212bc0ca82130a42075404f808f1d4e34dc02b8b1513ad01660128023002600ce1b7824b05fe06544bb8314804b0094009894300f202144bc402585fa004c4c186ef0046148401289790706031402c40259306004c3778ecf014a008c4b880390066009458a897a804b09042908321044a109c07c81d50ace379a011c023004a260c0028956804b008c009802506de1bbc6ef80051572072444140258046004c01c894300f23aaa011c023004a004c001801d13ae0fd44d188e301be056c081896d03720432012c0130dde008c1b78ab9000600746ef81c907ca202443d8225020606e408680a88047000c00e80130072005c4c1897b0dde3b3c63d80db009a3aaa009c003002624a40118039002e19a4040893301da24a449e805d124e0e0c11c824b071e0bf40ca85bd01fa165423e816b027a037c0124081802624a40768013127a008c494824b125600e407789270066037c58a89348027008c0288013002e02340028003002e260c4bc83830dda08e40948aab050e06d414184d70262136420183f70956124c36c80810106069c1d6829510b2256c12385d714dd02364a18957129a017412583830472250404680ac8027008c0288013000a021601c8b1506c9004e25780391286255c0098241049612bc2908195049a0c5404f808f12ee0dd406787070052142419f40138496005c0018b5d05320264077834106ea004c4a040238046033404280ed800a2492042c039010a010406a87068047000c00e82fd019a))) (q (q (ReplayFast.packedGroup 6 0x9c014804f0482013422f800f053e0dac01380b900ae02b40fd8806801b002400382128013003400980190012007c003802118ba0c9c4a680170156155450b8895160e2c2c01640218042007c017402186a6008473a803106a639d4504889500a500c650488950aaa02ac1a987a9098e0fdc33080c08043017400f897905921804010814b0f2a31bc5048505112a285c29f806507d21652010c01f002e25e2006c009003e004c00c8711001a25e430b8942801b1c44009801906a6007c003800d064e006c0648521129a19b44a780210aaa12542848c24801b007c00d800d0e16226c2828a55004210f4017c94d155e00b6064894e8043028401b4013927a00644948007003e24cc2aa801b142e22545838929032a007c499809f048a004a00ec39d083d006600f801912523174064807a8033001c0a482410a42023c2068839009206ea008c027048200a410b80ad00320222003c011000d00660fd80de802b048c1314007800e007c00e4007800e004612080e0801f009c02c806900f20b1403b83ee800f0064003800f0606029c012827906ea02c40178010801f0174461802504f2007c02780a50192003c07a80cf01260254059400f8606029c012823306f205ac1d84007803e0064003894d12ae249406a870b0192253c24a805d1186089c000854904820144336888f112a0b6c5f08b070d8e092463e83f7014203d40688aef09da0504209807d0846116c2484007803200c421b8327007a24d4003801b003e24cc2a4850d00ba230c1208279009e005450b866d111e225444b889917c22c1c4128855049231f4038843f001d00561a0801f126612542a4805d1186090413c804f06b6249c38b81c10f92223c44a8897113202845f08b07104a215407a824900e203441fb84ed0826105c045842310361a2423e87d1167605d43368072800f00f400c8031064e10dc120805d118600543368935003e24cc2a4850d04f2013c010883b10a221dc0388007069210fc44a8b07049231f4007c3f7014203d406884ed082600d404584230536099a003c04f04820174461801f12661434010883b002a09e401c80070176011c0528085008a107401680970d9a0614233800e8073230c00a866d126a152401c8b07112a1cfc13d806b0e1e0cb41668199020900e6286824918fa0fdc05080f501a22bbc276814300ea104c232807d00a9008600a866d126a152450a8a29195a092439f827b135e02841fb806b0e1e03d41968aef05260f640108039067100f6018832709c2004a018cb67006100e632a81b301cd00860428039007a0124010831e80bb09e4187809880a319b403f4031803e03245a489c48033006406b401d92f224a462e8b668033006402e801900da007c00e89250192253c06a8945129a026c028835d06ea250440c882f02a200c2028c019003e01b400e894d128a249406a80c9129e026c383824100c60234028843880c7009402780a5013603544a2801f129a09040618523006220bc40c8187036e2e2c03780631bc20ab404180d907b100c62c4849517c239fc53384130062034425f854710a2214c50a838718fa2ee4248408d8b12125405380250eba023429f83f705cd007600e8327002501761b78025048201746ef806900520b1403b83ef011101b65b380e8806300c420b868d00d9036606c83b680df01540378111028903a600f80c90259006600c80d792860074064897a8033007c06b82d30032321c31980e1804e013c02b80ad005207ec02680df81720fba048c0270052024206bc01f0036032406b812d04760d440aa8b7516cd031605380de813307fc04c4015818a005206fc03f00a214ea06ec051185d036e21b842c81b30d6c08c4003851a000a066cd530005032e2648002819309cc00140098012068a063c0c70005031616e800281870e6c00140c18812000a05fc20b000502e60ed8002816b05bc00140b384ae000a058c1270005029e0538002815f11bc00140ad8712000a030c061000502960928002814736d4001409b8552000a04cc629000502462668002809f013c001408d8a3a000a044c63d00050216085800281073b0c001408196de000a03ccac9000501de6ee800280d71c7c001406999fe000a02ecd0900050166600800280af2a4c00140518ce6000a026c60f000501260e78002808f078400140458816000a01fc679000500f630480028077182c00140398c26000a015c5e1000500a60ef8002804f1bcc00140258dd6000a011c6430005007e01f8002803703240014017800607ac16e8015854e086a007c2d506d500363368355174d002e1968068801317ac001c015000625e402f800300a200544bc800912660a7c0a9800b0dde05f4151400b802a007a001c00f00060bf4005802900160094001400b800a000e001800b001d000e0078003001a250c00e897b094224a437a80c5001e00240eb830b05ee0b0c69181e4801b000c00b800f0012009c4928023003a0a9c49a84a10a26006c49e86ed045200ac69180fb03962cf41bd81ed0f72219442d81a104d61984646800d037d00ae00480270006003c00e80128037003c001801700361c442a8802b0cce1c1c6be8736805700240098027853e00f2011c0170c6e003c00180890025007e00f82648037006c01182fd001e009c014cd2906c9009e00d8023004b) (ReplayFast.packedGroup 4 0x31c00480430cda0004164805b0aaa0d54290801d800e18e401180b504ea109a00dc00f000e000431c8007016a006c14c83551949002600582c9032a148400080b7057a165410f80091905003e00581950002007c0028003800e1484011809f0006003a005c01d0016031c1ac8014804318e4003401d8016006628c812b0169002e00380050c720054384850d0031000601582130002001406d400180560014003801b0cda18e429081490042002c26f83510002008c047808304360a642da8c97074e0b242ca400b800e006c31c852102920074164800b00220c9c2068023124e023c0438839112e012459e88251bc20a642da844300960aea00ec007003618e4072801d16f2249a00ec007004205241ad8011064e0c54011801d059616d441b80e3020100ae015836d017a01a2015c0071d42061c01082fd013a017a010c0110033007c08a40178dba1b94015853a802b20dc0034011955a001e030800680130b2417d81d3033a0772003c0090022001a009c0a7004a00fc0bb40078012001c494801f12860c9c4bc8025009e02943858509044a25ea003c007001200340128195003e013c0528521013e003e04780ce801b092c0538025077e0dd43ac4009801200340488241004e003c02b80ad1d9e07ec7418881017e0054051400f8122)) (q (ReplayFast.packedGroup 3 0x1e0058027003e0d04016866d0042001c14c80b4805b008400581d7004e007c38380090082008c02b80b50542098c066803a80030004091402b80023a0a003cc97000d009607b8006803f0004767401b9aaa001a00cc001110100262848008802f00044bd40138aaa0022008c0011285003e00387c5001100360038ea10011002e0038001001200443e282348013007c00089788007004c0538003018a005c01d40058002260a001c007088a07d2000c001001600cc0028001001600340ca80030002092c00980a7004a02bc11c838301ba034a000c0070002003c06389cd00321f144eb4001801e006c003800b00ce) (q (ReplayFast.packedGroup 2 0x1e0058029015a009c17b86e50586029400c4005801600a400080a9002200841c7871d0046015c05a8299050a006c01286610101000601680050cda002c01480ad004e007c1a0800d000e00bc0098001002a0b0412f80bf0a0a0024706802b002e032c11882bd003a09f437484f501f900be005800d0425) (ReplayFast.packedGroup 1 0x4007804080030014006800b0002009c00f8021000e0ba4001801700121c1a001caa10052009c15e80230005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2483420 : (runProg 6 (evenMask 217) (s2483420,get4 s2483420 0) p2483420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h56 h58 h59 h60 h64 h76 h84 h92 h100 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2483420 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z952 84),(R Z1735 u36 36),Z2580⟩,⟨⟨(R u71 Z369 71),Z3835,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1149 7),Z2026,(R Z2801 u120 120)⟩,⟨⟨Z599,Z3974,Z599,Z599⟩,Z1343,Z2221,(R u121 Z3041 121)⟩,⟨⟨(R u76 Z791 76),(R Z4074 u32 32),(R u76 Z791 76),(R u76 Z791 76)⟩,Z1548,Z2380,Z3261⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3665,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1028,(R u100 (R Z1866 u68 68) 100),(R Z2619 u59 59)⟩,⟨⟨Z440,Z3882,Z440,Z440⟩,(R u84 Z1209 84),(R u121 Z2093 121),(R Z2855 u120 120)⟩,⟨⟨(R Z651 u69 69),Z4015,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1391 u92 92),(R u100 (R u76 Z2267 76) 100),(R u121 Z3132 121)⟩,⟨⟨(R u1 Z821 1),Z4094,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1583,Z2430,Z3322⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3724,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1075 u69 69),(R u101 Z1898 101),(R u100 (R u84 Z2683 84) 100)⟩,⟨⟨(R u76 Z480 76),Z3912,(R u76 Z480 76),(R u76 Z480 76)⟩,(R u121 Z1268 121),(R Z2142 u58 58),(R u57 Z2925 57)⟩,⟨⟨Z700,Z4034,Z700,Z700⟩,Z1500,Z2330,Z3186⟩,⟨⟨Z881,Z4130,Z881,Z881⟩,Z1603,Z2473,Z3427⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3783,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1116,(R u101 Z1938 101),Z2753⟩,⟨⟨(R u76 Z525 76),Z3930,(R u76 Z525 76),(R u76 Z525 76)⟩,(R Z1312 u58 58),Z2170,(R u121 Z2941 121)⟩,⟨⟨(R u71 Z740 71),Z4055,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1532,Z2362,Z3211⟩,⟨⟨(R u84 Z906 84),Z4152,(R u84 Z906 84),(R u84 Z906 84)⟩,(R Z1657 u92 92),(R u121 Z2519 121),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z997 84),(R u100 Z1753 100),Z2588⟩,⟨⟨(R u1 Z389 1),Z3861,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1165 71),(R u100 Z2048 100),Z2806⟩,⟨⟨Z609,Z3999,Z609,Z609⟩,(R Z1363 u59 59),(R u60 Z2226 60),(R (R (R u60 (R (R Z3074 u58 58) u59 59) 60) u64 64) u188 188)⟩,⟨⟨(R u76 Z797 76),Z4082,(R u76 Z797 76),(R u76 Z797 76)⟩,Z1552,Z2388,Z3294⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3691,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1053,(R u100 (R Z1870 u68 68) 100),Z2642⟩,⟨⟨Z458,Z3886,Z458,Z458⟩,(R u84 Z1220 84),(R u121 Z2106 121),(R u56 Z2865 56)⟩,⟨⟨Z664,(R Z4019 u32 32),Z664,Z664⟩,Z1447,(R u37 Z2291 37),(R u121 Z3142 121)⟩,⟨⟨(R u65 Z845 65),Z4114,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1588,Z2440,Z3333⟩⟩,⟨⟨⟨Z288,Z3754,Z288,Z288⟩,Z1087,Z1905,(R u37 Z2716 37)⟩,⟨⟨Z484,Z3918,Z484,Z484⟩,(R u121 Z1276 121),Z2150,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z704,Z4039,Z704,Z704⟩,Z1508,Z2341,Z3193⟩,⟨⟨(R Z887 u20 20),Z4134,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1635,Z2482,Z3458⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3789,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1123,Z1957,(R u56 Z2766 56)⟩,⟨⟨Z535,Z3961,Z535,Z535⟩,Z1320,(R Z2191 u59 59),(R u121 Z2945 121)⟩,⟨⟨(R u71 Z748 71),Z4059,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1536,Z2368,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z910,Z4160,Z910,Z910⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2532 121),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3635,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R u84 (R Z1017 u68 68) 84) u92 92),Z1763,Z2592⟩,⟨⟨(R u65 Z418 65),Z3874,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1172 71),(R Z2061 u120 120),(R u56 Z2813 56)⟩,⟨⟨Z629,Z4004,Z629,Z629⟩,(R Z1367 u59 59),(R u100 Z2251 100),(R u57 Z3106 57)⟩,⟨⟨(R u76 Z801 76),Z4086,(R u76 Z801 76),(R u76 Z801 76)⟩,Z1568,Z2409,(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3708,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1060,(R u37 Z1880 37),Z2646⟩,⟨⟨(R u76 Z469 76),Z3902,(R u76 Z469 76),(R u76 Z469 76)⟩,Z1235,Z2118,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z678,Z4024,Z678,Z678⟩,Z1473,(R u101 Z2307 101),(R u121 Z3150 121)⟩,⟨⟨(R u65 Z853 65),Z4118,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1592,(R Z2460 u64 64),Z3375⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3759,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1100,(R u37 Z1912 37),(R u101 Z2732 101)⟩,⟨⟨Z493,Z3922,Z493,Z493⟩,Z1282,Z2161,(R u121 Z2933 121)⟩,⟨⟨(R u7 Z714 7),Z4043,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1518,Z2345,Z3203⟩,⟨⟨Z895,Z4140,Z895,Z895⟩,Z1646,Z2486,Z3475⟩⟩,⟨⟨⟨Z334,Z3811,Z334,Z334⟩,Z1127,(R u37 (R u7 Z1973 7) 37),Z2778⟩,⟨⟨(R u76 Z576 76),(R Z3965 u32 32),(R u76 Z576 76),(R u76 Z576 76)⟩,(R Z1335 u92 92),Z2203,(R u121 Z2980 121)⟩,⟨⟨Z762,(R Z4065 u32 32),Z762,Z762⟩,Z1540,Z2372,Z3246⟩,⟨Z935,(R u101 (R u65 Z1698 65) 101),Z2545,Z3566⟩⟩⟩,⟨⟨⟨⟨Z35,Z3649,Z35,Z35⟩,(R (R u84 (R Z1021 u68 68) 84) u92 92),(R u100 Z1799 100),Z2606⟩,⟨⟨(R u65 Z427 65),Z3878,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1182,(R u57 Z2074 57),Z2845⟩,⟨⟨Z644,Z4009,Z644,Z644⟩,Z1387,(R u100 (R u76 Z2258 76) 100),(R u57 Z3116 57)⟩,⟨⟨Z808,Z4090,Z808,Z808⟩,(R Z1574 u32 32),Z2418,Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3716,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1070 u69 69),(R u101 Z1891 101),(R u60 (R u56 Z2652 56) 60)⟩,⟨⟨Z476,Z3906,Z476,Z476⟩,(R u57 Z1251 57),Z2132,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z696,Z4028,Z696,Z696⟩,Z1496,(R u101 Z2316 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z864,Z4122,Z864,Z864⟩,Z1598,Z2465,Z3386⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3775,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1108,(R u101 Z1934 101),(R u101 Z2740 101)⟩,⟨⟨(R Z515 u12 12),Z3926,(R Z515 u12 12),(R Z515 u12 12)⟩,Z1300,Z2166,(R u121 Z2937 121)⟩,⟨⟨(R u7 Z725 7),Z4049,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1528,Z2356,Z3207⟩,⟨⟨(R u84 Z902 84),Z4146,(R u84 Z902 84),(R u84 Z902 84)⟩,(R Z1653 u92 92),(R u57 Z2493 57),Z3500⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3828,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1139 7),(R u101 (R u71 Z1999 71) 101),Z2796⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z3970,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,Z1339,Z2217,(R u121 Z3037 121)⟩,⟨⟨(R u76 Z785 76),(R Z4070 u32 32),(R u76 Z785 76),(R u76 Z785 76)⟩,Z1544,Z2376,Z3257⟩,⟨(R u84 Z945 84),Z1729,(R Z2563 u58 58),Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3593,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z958,(R u100 Z1749 100),Z2581⟩,⟨⟨(R u71 Z370 71),Z3837,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1158 71),(R u56 Z2027 56),(R Z2802 u120 120)⟩,⟨⟨Z600,Z3975,Z600,Z600⟩,Z1344,Z2222,(R Z3050 u124 124)⟩,⟨⟨Z794,(R Z4077 u32 32),Z794,Z794⟩,Z1549,Z2381,Z3262⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3670,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1032,(R u100 (R Z1867 u68 68) 100),Z2626⟩,⟨⟨Z446,Z3883,Z446,Z446⟩,Z1210,(R u121 Z2096 121),(R Z2856 u120 120)⟩,⟨⟨Z652,Z4016,Z652,Z652⟩,(R Z1392 u92 92),Z2276,(R u121 Z3136 121)⟩,⟨⟨(R u1 Z823 1),Z4099,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1584,Z2432,Z3325⟩⟩,⟨⟨⟨Z284,Z3733,Z284,Z284⟩,Z1076,(R u101 Z1899 101),(R u100 (R u84 Z2689 84) 100)⟩,⟨⟨(R u76 Z481 76),Z3913,(R u76 Z481 76),(R u76 Z481 76)⟩,(R u121 Z1270 121),(R Z2143 u58 58),(R u57 Z2926 57)⟩,⟨⟨Z701,(R Z4035 u32 32),Z701,Z701⟩,Z1505,Z2332,Z3187⟩,⟨⟨Z882,Z4131,Z882,Z882⟩,Z1604,Z2475,Z3430⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3784,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1117,(R u101 Z1939 101),(R u56 Z2755 56)⟩,⟨⟨(R u76 Z526 76),Z3935,(R u76 Z526 76),(R u76 Z526 76)⟩,(R Z1313 u58 58),Z2171,(R u121 Z2942 121)⟩,⟨⟨(R u71 Z742 71),Z4056,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1533,Z2365,Z3226⟩,⟨⟨Z907,Z4153,Z907,Z907⟩,(R Z1658 u92 92),(R u121 Z2523 121),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z1000 84),(R u100 Z1754 100),Z2589⟩,⟨⟨(R u1 Z398 1),Z3866,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1167 71),(R u100 Z2050 100),(R u56 Z2807 56)⟩,⟨⟨(R Z621 u5 5),Z4000,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1364 u59 59),(R u60 Z2229 60),(R (R (R u60 (R (R Z3075 u58 58) u59 59) 60) u64 64) u188 188)⟩,⟨⟨Z798,Z4083,Z798,Z798⟩,Z1553,Z2389,Z3300⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3696,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1054,(R u37 Z1873 37),Z2643⟩,⟨⟨Z459,Z3897,Z459,Z459⟩,Z1222,(R u121 Z2109 121),(R u56 Z2866 56)⟩,⟨⟨Z668,Z4020,Z668,Z668⟩,Z1469,(R u37 Z2294 37),(R u121 Z3143 121)⟩,⟨⟨(R u65 Z847 65),Z4115,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1589,(R Z2456 u64 64),Z3337⟩⟩,⟨⟨⟨Z289,Z3756,Z289,Z289⟩,Z1089,(R u37 Z1906 37),(R u37 Z2719 37)⟩,⟨⟨Z485,Z3919,Z485,Z485⟩,(R u121 Z1277 121),Z2154,(R u121 Z2930 121)⟩,⟨⟨Z705,Z4040,Z705,Z705⟩,Z1509,Z2342,Z3198⟩,⟨⟨(R u84 Z891 84),Z4135,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1636,Z2483,Z3469⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3791,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1124,Z1958,(R u56 Z2767 56)⟩,⟨⟨Z538,Z3962,Z538,Z538⟩,Z1331,(R Z2193 u59 59),(R u121 Z2977 121)⟩,⟨⟨(R u71 Z749 71),Z4060,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1537,Z2369,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z915,Z4161,Z915,Z915⟩,(R u37 (R u1 Z1677 1) 37),Z2541,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3642,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R u84 Z1018 84) u92 92),Z1765,Z2593⟩,⟨⟨(R u65 Z421 65),Z3875,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1174 71),Z2064,(R u56 Z2815 56)⟩,⟨⟨Z631,Z4006,Z631,Z631⟩,Z1381,(R u76 Z2253 76),(R u57 Z3110 57)⟩,⟨⟨(R u76 Z802 76),Z4087,(R u76 Z802 76),(R u76 Z802 76)⟩,Z1569,Z2411,(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3710,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1062,(R u37 (R Z1888 u5 5) 37),Z2647⟩,⟨⟨(R u76 Z470 76),Z3903,(R u76 Z470 76),(R u76 Z470 76)⟩,(R u57 Z1239 57),Z2119,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z685,Z4025,Z685,Z685⟩,Z1487,(R u101 Z2310 101),Z3158⟩,⟨⟨(R u65 Z854 65),Z4119,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1594,(R Z2461 u64 64),Z3382⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3760,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1102,Z1931,(R u101 Z2734 101)⟩,⟨⟨Z509,Z3923,Z509,Z509⟩,Z1288,Z2162,(R u121 Z2934 121)⟩,⟨⟨(R u7 Z720 7),Z4044,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1519,Z2347,Z3204⟩,⟨⟨Z897,Z4141,Z897,Z897⟩,Z1647,Z2487,Z3488⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3823,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1128,(R u37 (R u7 Z1974 7) 37),Z2784⟩,⟨⟨(R u76 Z579 76),Z3966,(R u76 Z579 76),(R u76 Z579 76)⟩,(R Z1336 u92 92),Z2209,(R u121 Z2981 121)⟩,⟨⟨Z773,(R Z4066 u32 32),Z773,Z773⟩,Z1541,Z2373,Z3247⟩,⟨(R Z938 u20 20),(R u101 (R u65 Z1703 65) 101),Z2553,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3651,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R u84 (R Z1022 u68 68) 84) u92 92),Z1817,(R Z2615 u59 59)⟩,⟨⟨(R u65 Z428 65),Z3879,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u56 Z1186 56),(R u57 Z2076 57),Z2847⟩,⟨⟨(R Z646 u69 69),Z4010,(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1388 u92 92),(R u100 Z2260 100),(R u57 Z3117 57)⟩,⟨⟨Z811,Z4091,Z811,Z811⟩,Z1580,Z2420,Z3318⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3718,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1072 u69 69),(R u101 Z1892 101),(R u60 (R u56 Z2658 56) 60)⟩,⟨⟨(R u76 Z477 76),Z3908,(R u76 Z477 76),(R u76 Z477 76)⟩,(R u57 Z1253 57),(R Z2138 u58 58),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z697,Z4029,Z697,Z697⟩,Z1497,(R u101 Z2317 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z869,Z4123,Z869,Z869⟩,Z1600,Z2469,Z3390⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3776,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1109,(R u101 Z1935 101),(R u101 Z2742 101)⟩,⟨⟨(R u76 Z520 76),Z3927,(R u76 Z520 76),(R u76 Z520 76)⟩,Z1302,Z2167,(R u121 Z2938 121)⟩,⟨⟨(R u71 Z733 71),(R Z4050 u32 32),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1529,Z2358,Z3208⟩,⟨⟨(R u84 Z903 84),Z4147,(R u84 Z903 84),(R u84 Z903 84)⟩,(R Z1654 u92 92),(R u57 Z2499 57),Z3501⟩⟩,⟨⟨⟨(R u71 Z363 71),Z3829,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1141 7),(R u101 (R u71 Z2000 71) 101),Z2797⟩,⟨⟨(R (R u76 (R Z596 u68 68) 76) u92 92),Z3971,(R (R u76 (R Z596 u68 68) 76) u92 92),(R (R u76 (R Z596 u68 68) 76) u92 92)⟩,(R Z1340 u92 92),Z2218,(R u121 Z3038 121)⟩,⟨⟨Z787,(R Z4071 u32 32),Z787,Z787⟩,Z1545,Z2377,Z3258⟩,⟨(R u84 Z947 84),Z1730,(R Z2565 u58 58),Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R u65 Z19 65),(R u65 Z19 65)⟩,Z961,(R u100 Z1750 100),Z2586⟩,⟨⟨(R Z386 u68 68),Z3840,(R Z386 u68 68),(R Z386 u68 68)⟩,(R u71 Z1161 71),(R u56 Z2031 56),(R Z2803 u120 120)⟩,⟨⟨Z602,Z3978,Z602,Z602⟩,Z1346,Z2223,(R u60 Z3072 60)⟩,⟨⟨(R u76 Z795 76),(R Z4078 u32 32),(R u76 Z795 76),(R u76 Z795 76)⟩,Z1550,Z2382,Z3263⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3677,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1046 u5 5),(R u100 (R Z1868 u68 68) 100),Z2639⟩,⟨⟨Z450,Z3884,Z450,Z450⟩,(R u84 Z1213 84),(R u121 Z2100 121),(R u56 Z2860 56)⟩,⟨⟨Z654,Z4017,Z654,Z654⟩,Z1393,(R u37 Z2281 37),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z840 65),Z4100,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1585,Z2434,Z3327⟩⟩,⟨⟨⟨Z285,Z3752,Z285,Z285⟩,Z1077,(R u101 Z1901 101),Z2700⟩,⟨⟨(R u76 Z482 76),Z3914,(R u76 Z482 76),(R u76 Z482 76)⟩,(R u121 Z1271 121),Z2144,(R u57 Z2927 57)⟩,⟨⟨Z702,Z4036,Z702,Z702⟩,Z1506,Z2336,Z3188⟩,⟨⟨Z883,Z4132,Z883,Z883⟩,Z1605,Z2476,Z3443⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3786,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1119,(R u101 Z1940 101),Z2758⟩,⟨⟨(R u76 Z529 76),Z3936,(R u76 Z529 76),(R u76 Z529 76)⟩,(R Z1314 u58 58),Z2172,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z745 71),Z4057,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1534,Z2366,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z908,Z4156,Z908,Z908⟩,Z1659,(R u121 Z2525 121),Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z1003 84),Z1755,Z2590⟩,⟨⟨Z410,Z3868,Z410,Z410⟩,(R u71 Z1169 71),Z2052,(R u56 Z2808 56)⟩,⟨⟨Z626,Z4001,Z626,Z626⟩,(R Z1365 u59 59),(R u60 Z2235 60),(R (R u60 (R (R Z3076 u58 58) u59 59) 60) u188 188)⟩,⟨⟨Z799,Z4084,Z799,Z799⟩,Z1564,Z2392,Z3306⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3706,(R Z87 u68 68),(R Z87 u68 68)⟩,Z1056,(R u37 Z1875 37),Z2644⟩,⟨⟨Z460,Z3898,Z460,Z460⟩,(R u84 Z1225 84),Z2112,(R u56 Z2871 56)⟩,⟨⟨Z671,Z4021,Z671,Z671⟩,Z1470,Z2299,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z849 65),Z4116,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1590,(R Z2458 u64 64),Z3339⟩⟩,⟨⟨⟨Z290,Z3757,Z290,Z290⟩,Z1091,(R u37 Z1907 37),Z2722⟩,⟨⟨Z486,Z3920,Z486,Z486⟩,(R u121 Z1279 121),Z2156,(R u121 Z2931 121)⟩,⟨⟨(R u7 Z710 7),Z4041,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1510,Z2343,Z3199⟩,⟨⟨(R u84 Z892 84),Z4138,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1641,Z2484,Z3470⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3792,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1125,(R u37 (R u7 Z1962 7) 37),(R u56 Z2768 56)⟩,⟨⟨Z545,Z3963,Z545,Z545⟩,Z1332,(R Z2194 u59 59),(R u121 Z2978 121)⟩,⟨⟨(R u71 Z751 71),Z4063,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1538,Z2370,Z3240⟩,⟨⟨Z917,Z4167,Z917,Z917⟩,(R u37 (R u1 Z1678 1) 37),Z2542,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3644,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 (R Z1019 u68 68) 84),(R Z1787 u36 36),Z2594⟩,⟨⟨(R u65 Z422 65),Z3876,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1175 71),(R u57 Z2067 57),Z2824⟩,⟨⟨Z632,Z4007,Z632,Z632⟩,Z1384,(R u100 Z2254 100),(R u57 Z3111 57)⟩,⟨⟨(R u76 Z803 76),Z4088,(R u76 Z803 76),(R u76 Z803 76)⟩,Z1571,Z2414,(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3712,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1064,(R u101 Z1889 101),(R u56 Z2648 56)⟩,⟨⟨Z472,Z3904,Z472,Z472⟩,(R u57 Z1242 57),Z2128,(R u56 Z2882 56)⟩,⟨⟨Z687,Z4026,Z687,Z687⟩,Z1494,(R u101 Z2311 101),Z3178⟩,⟨⟨(R u65 Z856 65),Z4120,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1595,Z2462,Z3384⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3762,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1103,(R u101 Z1932 101),(R u101 Z2736 101)⟩,⟨⟨Z512,Z3924,Z512,Z512⟩,Z1291,Z2164,(R u121 Z2935 121)⟩,⟨⟨(R u7 Z722 7),Z4045,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1520,Z2348,Z3205⟩,⟨⟨Z899,Z4142,Z899,Z899⟩,Z1648,Z2488,Z3489⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3826,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1129,(R u101 (R u71 Z1988 71) 101),Z2786⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u92 92),Z3967,(R (R u76 (R Z593 u68 68) 76) u92 92),(R (R u76 (R Z593 u68 68) 76) u92 92)⟩,(R Z1337 u92 92),Z2211,(R u121 Z2982 121)⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z4068 u32 32),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,Z1542,Z2374,Z3252⟩,⟨(R Z940 u20 20),(R u101 (R u65 Z1704 65) 101),Z2557,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3661,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1023,(R u100 Z1856 100),(R Z2616 u59 59)⟩,⟨⟨(R u65 Z431 65),Z3880,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u56 Z1198 56),(R u57 Z2083 57),Z2850⟩,⟨⟨(R Z647 u69 69),Z4011,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1389 u92 92),(R u76 Z2262 76),(R u57 Z3118 57)⟩,⟨⟨(R u1 Z814 1),Z4092,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1581,Z2424,Z3319⟩⟩,⟨⟨⟨Z247,Z3719,Z247,Z247⟩,(R Z1073 u69 69),(R u101 Z1895 101),(R u100 Z2676 100)⟩,⟨⟨(R u76 Z478 76),(R Z3909 u32 32),(R u76 Z478 76),(R u76 Z478 76)⟩,(R u57 Z1254 57),(R Z2140 u58 58),(R u57 Z2923 57)⟩,⟨⟨Z698,Z4032,Z698,Z698⟩,Z1498,Z2325,(R Z3183 u58 58)⟩,⟨⟨Z871,Z4128,Z871,Z871⟩,Z1601,Z2470,Z3405⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3778,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1112,(R u101 Z1936 101),(R u101 Z2745 101)⟩,⟨⟨(R u76 Z522 76),Z3928,(R u76 Z522 76),(R u76 Z522 76)⟩,(R Z1310 u58 58),Z2168,(R u121 Z2939 121)⟩,⟨⟨(R u71 Z736 71),Z4052,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1530,Z2359,Z3209⟩,⟨⟨(R u84 Z904 84),Z4148,(R u84 Z904 84),(R u84 Z904 84)⟩,(R Z1655 u92 92),(R u57 Z2503 57),Z3505⟩⟩,⟨⟨⟨(R u71 Z364 71),Z3830,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1145 7),Z2011,Z2799⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u92 92),Z3972,(R (R u76 (R Z597 u68 68) 76) u92 92),(R (R u76 (R Z597 u68 68) 76) u92 92)⟩,Z1341,Z2219,(R u121 Z3039 121)⟩,⟨⟨Z788,(R Z4072 u32 32),Z788,Z788⟩,Z1546,Z2378,Z3259⟩,⟨(R u84 Z948 84),Z1732,(R Z2567 u58 58),Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3610,(R u65 Z21 65),(R u65 Z21 65)⟩,Z969,(R u100 Z1752 100),Z2587⟩,⟨⟨Z387,Z3854,Z387,Z387⟩,(R u71 Z1163 71),(R Z2033 u36 36),(R Z2805 u120 120)⟩,⟨⟨Z605,Z3979,Z605,Z605⟩,Z1347,Z2224,(R (R (R u60 (R (R Z3073 u58 58) u59 59) 60) u64 64) u188 188)⟩,⟨⟨(R u76 Z796 76),Z4081,(R u76 Z796 76),(R u76 Z796 76)⟩,Z1551,Z2385,Z3293⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3689,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1051,(R u100 (R Z1869 u68 68) 100),Z2641⟩,⟨⟨Z457,Z3885,Z457,Z457⟩,(R u84 Z1219 84),(R u121 Z2102 121),(R u56 Z2862 56)⟩,⟨⟨Z663,Z4018,Z663,Z663⟩,(R u60 Z1398 60),(R u37 Z2285 37),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z843 65),Z4102,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1586,Z2435,Z3328⟩⟩,⟨⟨⟨Z287,Z3753,Z287,Z287⟩,Z1083,(R u101 (R Z1904 u69 69) 101),(R u37 Z2712 37)⟩,⟨⟨Z483,Z3917,Z483,Z483⟩,(R u121 Z1274 121),Z2145,(R u57 Z2928 57)⟩,⟨⟨Z703,Z4037,Z703,Z703⟩,Z1507,Z2340,Z3192⟩,⟨⟨Z884,Z4133,Z884,Z884⟩,Z1634,Z2477,Z3445⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3787,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1121,(R u101 Z1941 101),(R u56 Z2764 56)⟩,⟨⟨Z531,Z3938,Z531,Z531⟩,Z1319,Z2175,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z746 71),Z4058,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1535,Z2367,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z909,Z4157,Z909,Z909⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2529 121),Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3633,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z1009 84),Z1758,Z2591⟩,⟨⟨(R u65 Z415 65),Z3873,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1171 71),(R u100 Z2055 100),(R u56 Z2811 56)⟩,⟨⟨Z628,(R Z4002 u32 32),Z628,Z628⟩,(R Z1366 u59 59),Z2250,Z3105⟩,⟨⟨Z800,Z4085,Z800,Z800⟩,Z1566,Z2404,(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨⟨Z88,Z3707,Z88,Z88⟩,Z1058,(R u37 Z1879 37),Z2645⟩,⟨⟨(R u76 Z467 76),Z3901,(R u76 Z467 76),(R u76 Z467 76)⟩,(R Z1232 u120 120),Z2117,(R u56 Z2878 56)⟩,⟨⟨Z675,Z4023,Z675,Z675⟩,Z1472,(R u101 Z2304 101),(R u121 Z3149 121)⟩,⟨⟨(R u65 Z851 65),Z4117,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1591,(R Z2459 u64 64),Z3341⟩⟩,⟨⟨⟨Z293,Z3758,Z293,Z293⟩,Z1094,(R u37 Z1910 37),(R u101 Z2729 101)⟩,⟨⟨Z491,Z3921,Z491,Z491⟩,(R u121 Z1280 121),Z2159,(R u121 Z2932 121)⟩,⟨⟨(R u7 Z713 7),Z4042,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1517,Z2344,Z3200⟩,⟨⟨(R u84 Z894 84),Z4139,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1642,Z2485,Z3472⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3806,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1126,(R u37 (R u7 Z1971 7) 37),Z2771⟩,⟨⟨(R u76 Z573 76),Z3964,(R u76 Z573 76),(R u76 Z573 76)⟩,Z1333,(R Z2195 u59 59),(R u121 Z2979 121)⟩,⟨⟨Z758,Z4064,Z758,Z758⟩,Z1539,Z2371,Z3245⟩,⟨Z932,(R u101 (R u65 Z1692 65) 101),Z2544,Z3564⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3645,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R u84 (R Z1020 u68 68) 84) u92 92),(R Z1788 u36 36),Z2601⟩,⟨⟨(R u65 Z424 65),Z3877,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1177,(R u57 Z2070 57),Z2843⟩,⟨⟨Z635,Z4008,Z635,Z635⟩,Z1386,(R u76 Z2256 76),(R u57 Z3112 57)⟩,⟨⟨Z804,Z4089,Z804,Z804⟩,Z1572,Z2415,(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3713,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1067,(R u101 Z1890 101),(R u60 Z2649 60)⟩,⟨⟨Z473,Z3905,Z473,Z473⟩,(R u57 Z1248 57),Z2130,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z694,Z4027,Z694,Z694⟩,Z1495,(R u101 Z2313 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z859,Z4121,Z859,Z859⟩,Z1597,Z2463,Z3385⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3763,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1105,(R u101 Z1933 101),(R u101 Z2738 101)⟩,⟨⟨(R Z514 u12 12),Z3925,(R Z514 u12 12),(R Z514 u12 12)⟩,Z1299,Z2165,(R u121 Z2936 121)⟩,⟨⟨(R u7 Z723 7),Z4048,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1527,Z2349,Z3206⟩,⟨⟨(R u84 Z901 84),Z4145,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1652,(R u57 Z2490 57),Z3498⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3827,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1135 7),(R u101 (R u71 Z1997 71) 101),Z2788⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z3969,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,(R Z1338 u92 92),Z2214,(R u121 Z3036 121)⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z4069 u32 32),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,Z1543,Z2375,Z3253⟩,⟨(R u84 Z944 84),Z1712,(R Z2562 u58 58),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3663,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1025,(R u100 Z1865 100),(R Z2618 u59 59)⟩,⟨⟨Z436,Z3881,Z436,Z436⟩,(R (R Z1203 u20 20) u32 32),Z2086,(R Z2853 u120 120)⟩,⟨⟨(R Z649 u69 69),Z4012,(R Z649 u69 69),(R Z649 u69 69)⟩,(R Z1390 u92 92),(R u100 (R u76 Z2264 76) 100),(R u57 Z3124 57)⟩,⟨⟨(R u1 Z817 1),Z4093,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1582,Z2427,Z3321⟩⟩,⟨⟨⟨Z264,Z3722,Z264,Z264⟩,(R Z1074 u69 69),(R u101 Z1896 101),(R u84 Z2677 84)⟩,⟨⟨(R u76 Z479 76),(R Z3910 u32 32),(R u76 Z479 76),(R u76 Z479 76)⟩,(R u121 Z1265 121),(R Z2141 u58 58),(R u57 Z2924 57)⟩,⟨⟨Z699,Z4033,Z699,Z699⟩,Z1499,Z2329,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z873,Z4129,Z873,Z873⟩,Z1602,Z2472,Z3424⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3780,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1115,(R u101 Z1937 101),Z2748⟩,⟨⟨(R u76 Z523 76),Z3929,(R u76 Z523 76),(R u76 Z523 76)⟩,(R Z1311 u58 58),Z2169,(R u121 Z2940 121)⟩,⟨⟨(R u71 Z739 71),Z4054,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1531,Z2361,Z3210⟩,⟨⟨(R u84 Z905 84),Z4151,(R u84 Z905 84),(R u84 Z905 84)⟩,Z1656,(R u121 Z2516 121),Z3519⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3833,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1148 7),(R u56 Z2025 56),(R Z2800 u120 120)⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u92 92),Z3973,(R (R u76 (R Z598 u68 68) 76) u92 92),(R (R u76 (R Z598 u68 68) 76) u92 92)⟩,Z1342,Z2220,(R u121 Z3040 121)⟩,⟨⟨(R u76 Z790 76),(R Z4073 u32 32),(R u76 Z790 76),(R u76 Z790 76)⟩,Z1547,Z2379,Z3260⟩,⟨(R u84 Z950 84),(R Z1734 u36 36),Z2577,Z3577⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2483420 ok2483420)
