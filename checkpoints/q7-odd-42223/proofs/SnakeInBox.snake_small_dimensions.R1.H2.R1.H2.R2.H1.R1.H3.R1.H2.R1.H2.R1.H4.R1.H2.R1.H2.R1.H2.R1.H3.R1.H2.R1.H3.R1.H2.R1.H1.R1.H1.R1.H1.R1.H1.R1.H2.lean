import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2456476 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 57349) (lf 57349)) (node (lf 11476983971) (lf 15436734566) (lf 11476983971) (lf 11476983971)) (lf 35738356244527) (lf 13134568226422339960868)) (node (node (lf 253969) (lf 3482023) (lf 253969) (lf 253969)) (lf 10920940888539839889416) (lf 954875284410613892) (lf 15906726061)) (node (node (lf 117108525670533) (lf 125354526933016) (lf 117108525670533) (lf 117108525670533)) (lf 11879702695) (lf 6107603027) (lf 1040503)) (node (node (lf 121506840682637) (lf 102266795671606) (lf 121506840682637) (lf 121506840682637)) (lf 134702322458773) (lf 6510321749) (lf 3187075))) (node (node (node (lf 2483101701) (lf 3440961) (lf 2483101701) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 139653278580836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200686117047) (lf 128108608413863)) (node (node (lf 1187857) (lf 3506559) (lf 1187857) (lf 1187857)) (lf 32438747504683) (lf 647245) (lf 140203773485287)) (node (node (lf 100615985488019) (lf 15033663584) (lf 100615985488019) (lf 100615985488019)) (lf 35737416572945) (lf 134704738771093) (lf 8658018409)) (node (node (lf 6375858207) (lf 13893058618) (lf 6375858207) (lf 6375858207)) (lf 105015642742935) (lf 105785658228184424664121374) (lf 3178765))) (node (node (node (lf 188423) (lf 3178833) (lf 188423) (lf 188423)) (lf 125906229436549) (lf 11806492703664705601568) (lf 7047258185)) (node (node (lf 1543675923) (lf 1105987) (lf 1543675923) (lf 1543675923)) (lf 1053944578930204834) (lf 7315497029) (lf 1007735)) (node (node (lf 101715094446217) (lf 123156577386536) (lf 101715094446217) (lf 101715094446217)) (lf 12953460905) (lf 119311441649815) (lf 16846250171)) (node (node (lf 53330676293657) (lf 139650862661696) (lf 53330676293657) (lf 53330676293657)) (lf 106115288604825) (lf 12987084341976450596896) (lf 3473689))) (node (node (node (lf 92919001391241) (lf 3514795) (lf 92919001391241) (lf 92919001391241)) (lf 127005875314855) (lf 1614019) (lf 15906726115)) (node (node (lf 46730922074117) (lf 17046683655) (lf 46730922074117) (lf 46730922074117)) (lf 97318390243469) (lf 778319) (lf 2056439)) (node (node (lf 102814874558611) (lf 125355869110316) (lf 102814874558611) (lf 102814874558611)) (lf 12148170899) (lf 6376104027) (lf 140203773386943)) (node (node (lf 106113677861009) (lf 1695816) (lf 106113677861009) (lf 106113677861009)) (lf 1126004372998078634) (lf 7181475939) (lf 3457321)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359035) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8338730055520019054755) (lf 123159530176596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356211743) (lf 9003074085041039229124)) (node (node (lf 385031) (lf 3187075) (lf 385031) (lf 385031)) (lf 97318121824393) (lf 98530627489893313900199942) (lf 15906480301)) (node (node (lf 7822122132367603810436) (lf 11544002604) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819226795) (lf 14295916691) (lf 8523800679)) (node (node (lf 990879889489084564) (lf 12214403126) (lf 990879889489084564) (lf 990879889489084564)) (lf 9002839869819446395028) (lf 121510733455517) (lf 3285391))) (node (node (node (lf 10000343173) (lf 3227973) (lf 10000343173) (lf 10000343173)) (lf 99517413499043) (lf 105015911309471) (lf 9076870068535266394278)) (node (node (lf 5436219409) (lf 11274616839) (lf 5436219409) (lf 5436219409)) (lf 96218878664867) (lf 1695949) (lf 16040960233)) (node (node (lf 7895918115861830975622) (lf 94569274638376) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106114751783085) (lf 8117540287063797563540) (lf 966760)) (node (node (lf 14966595743) (lf 125356808634426) (lf 14966595743) (lf 14966595743)) (lf 9076626847213796245654) (lf 140202833862871) (lf 3211535))) (node (node (node (lf 1237127) (lf 3424597) (lf 1237127) (lf 1237127)) (lf 8412526040113556504708) (lf 106115288670369) (lf 13282128667113555558440)) (node (node (lf 10134659219) (lf 1105999) (lf 10134659219) (lf 10134659219)) (lf 59926403964965) (lf 14832771277) (lf 1007715)) (node (node (lf 6789122479188201341064) (lf 98967589650476) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1466419) (lf 8191327264458147414166) (lf 1711438235333132348)) (node (node (lf 88521357631641) (lf 14228676692) (lf 88521357631641) (lf 88521357631641)) (lf 1531963) (lf 123710025212065) (lf 3277083))) (node (node (node (lf 1207006482650996740) (lf 3539301) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 6715398561535624495238) (lf 1613893) (lf 16846282987)) (node (node (lf 99516071190675) (lf 94568200896536) (lf 99516071190675) (lf 99516071190675)) (lf 1062946280693907596) (lf 1827023) (lf 2056419)) (node (node (lf 837756402579759250) (lf 102266661453876) (lf 837756402579759250) (lf 837756402579759250)) (lf 12550824099) (lf 14967087323) (lf 1148555359906676926)) (node (node (lf 7084274890716363292816) (lf 15301640264) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9224227823600260169882) (lf 15369789603) (lf 3440941)))) (node (node (node (node (lf 1597573) (lf 3211583) (lf 1597573) (lf 1597573)) (node (lf 55528088969251) (lf 123159664394326) (lf 55528088969251) (lf 55528088969251)) (lf 69823216705591) (lf 9003074083391570215076)) (node (node (lf 1187975) (lf 3416479) (lf 1187975) (lf 1187975)) (lf 128105521160357) (lf 57729259986953) (lf 13503516619794991923246)) (node (node (lf 47832447000599) (lf 12886179904) (lf 47832447000599) (lf 47832447000599)) (lf 16040583343) (lf 8043744303020015894674) (lf 7986667575)) (node (node (lf 2214846491) (lf 117659958689846) (lf 2214846491) (lf 2214846491)) (lf 11437260579116744491030) (lf 121510330736797) (lf 3350935))) (node (node (node (lf 11074117765) (lf 3457353) (lf 11074117765) (lf 11074117765)) (lf 95119098552453) (lf 140200551833775) (lf 9076870067985174806694)) (node (node (lf 10805715081) (lf 12080021511) (lf 10805715081) (lf 10805715081)) (lf 129204227498147) (lf 1794255) (lf 16040927409)) (node (node (lf 1261021641035644936) (lf 105564391079976) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12953460911) (lf 9003002018649834291348) (lf 1040507)) (node (node (lf 12819095703) (lf 12885491776) (lf 12819095703) (lf 12819095703)) (lf 101717107974313) (lf 140202699579551) (lf 3391763))) (node (node (node (lf 22541666164741) (lf 3408215) (lf 22541666164741) (lf 22541666164741)) (lf 56628540203047) (lf 106115624206496) (lf 15638241449)) (node (node (lf 12013756563) (lf 14362001415) (lf 12013756563) (lf 12013756563)) (lf 90673421238059478307651596) (lf 15906480325) (lf 811059)) (node (node (lf 7969822190145161576584) (lf 11543273516) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3557187603) (lf 9076798001593970114710) (lf 2089087)) (node (node (lf 123705863954585) (lf 15033983072) (lf 123705863954585) (lf 123705863954585)) (lf 94905178115550791936065562) (lf 123709622460577) (lf 3424547))) (node (node (node (lf 112710479126669) (lf 3228009) (lf 112710479126669) (lf 112710479126669)) (lf 1384489) (lf 55530236715013) (lf 9224444023324234498218)) (node (node (lf 117110136283283) (lf 105563317338136) (lf 117110136283283) (lf 117110136283283)) (lf 3288719399) (lf 12396644407632502292496) (lf 1859763)) (node (node (lf 88521223397525) (lf 12080242740) (lf 88521223397525) (lf 88521223397525)) (lf 1387141674136125476) (lf 14967070931) (lf 8658083905)) (node (node (lf 2885984291) (lf 14228774996) (lf 2885984291) (lf 2885984291)) (lf 33539064504365) (lf 8634112179769926238370) (lf 3309873)))) (node (node (node (node (lf 1597587) (lf 3326271) (lf 1597587) (lf 1597587)) (node (lf 55528357437477) (lf 125359358771296) (lf 55528357437477) (lf 55528357437477)) (lf 106115691405471) (lf 108203214782563847118798918)) (node (node (lf 1433735) (lf 3539325) (lf 1433735) (lf 1433735)) (lf 8560118005452542083208) (lf 12101532530700077023300) (lf 16040943791)) (node (node (lf 118207768879251) (lf 1278031) (lf 118207768879251) (lf 118207768879251)) (lf 35737416622121) (lf 1531270608053633044) (lf 16577781975)) (node (node (lf 2080595991) (lf 139650191573046) (lf 2080595991) (lf 2080595991)) (lf 11437512784544503480342) (lf 1008927826794610844) (lf 3514795))) (node (node (node (lf 13221798021) (lf 3244363) (lf 13221798021) (lf 13221798021)) (lf 125905424130181) (lf 9371806279240076607646) (lf 57731273498665)) (node (node (lf 14027071633) (lf 12483354682) (lf 14027071633) (lf 14027071633)) (lf 129205167022243) (lf 1053962173398220994) (lf 1071986469257216176)) (node (node (lf 101715631349911) (lf 11274936360) (lf 101715631349911) (lf 101715631349911)) (lf 106114751766673) (lf 12618104419007622332438) (lf 8523833403)) (node (node (lf 1318945) (lf 117660629778496) (lf 1318945) (lf 1318945)) (lf 101717107875993) (lf 1843297) (lf 3293463))) (node (node (node (lf 79791760605864921497911300) (lf 3211615) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 100616656707747) (lf 565315) (lf 7449960491)) (node (node (lf 29138736029715) (lf 15301640199) (lf 29138736029715) (lf 29138736029715)) (lf 97318390292621) (lf 15906480269) (lf 2056437)) (node (node (lf 1270064574955216914) (lf 13892943916) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 3959840803) (lf 123709622493337) (lf 140204578824415)) (node (node (lf 123705863938201) (lf 15436636262) (lf 123705863938201) (lf 123705863938201)) (lf 138001528610971) (lf 1013431976446263456) (lf 3326247))) (node (node (node (lf 112711552966797) (lf 3211631) (lf 112711552966797) (lf 112711552966797)) (lf 57727112224777) (lf 117111747289221) (lf 7315693613)) (node (node (lf 99516071190661) (lf 13892780056) (lf 99516071190661) (lf 99516071190661)) (lf 7449468971) (lf 15101206673) (lf 16443547829)) (node (node (lf 121506572230805) (lf 123157382692916) (lf 121506572230805) (lf 121506572230805)) (lf 1387141674136010772) (lf 9224371956933029675162) (lf 1056865)) (node (node (lf 11208532131) (lf 15034081376) (lf 11208532131) (lf 11208532131)) (lf 4362575917) (lf 57731139018789) (lf 3473717))))) (node (node (node (node (node (lf 155655) (lf 3424567) (lf 155655) (lf 155655)) (node (lf 12013854883) (lf 17046683727) (lf 12013854883) (lf 12013854883)) (lf 35738356244511) (lf 125909316706469)) (node (node (lf 385041) (lf 3539315) (lf 385041) (lf 385041)) (lf 10920940892388331913224) (lf 1026932878448541828) (lf 130307900350637)) (node (node (lf 117110136348821) (lf 126454038577176) (lf 117110136348821) (lf 117110136348821)) (lf 12819243183) (lf 5704933395) (lf 974951)) (node (node (lf 121506572181645) (lf 105565330604086) (lf 121506572181645) (lf 121506572181645)) (lf 828761849185206420) (lf 6241820749) (lf 3195139))) (node (node (node (lf 4630585349) (lf 3506497) (lf 4630585349) (lf 4630585349)) (node (lf 95119098552483) (lf 139653412798566) (lf 95119098552483) (lf 95119098552483)) (lf 140200686117039) (lf 127008828350631)) (node (node (lf 2214731785) (lf 10201653272) (lf 2214731785) (lf 2214731785)) (lf 32438613270563) (lf 745551) (lf 140203773485231)) (node (node (lf 118209782145171) (lf 15302099044) (lf 118209782145171) (lf 118209782145171)) (lf 11215841098488869093392) (lf 121510330671253) (lf 8590901352)) (node (node (lf 10805829787) (lf 116560715481146) (lf 10805829787) (lf 10805829787)) (lf 7010591510958326464662) (lf 123710025195735) (lf 3195149))) (node (node (node (lf 319495) (lf 3244369) (lf 319495) (lf 319495)) (lf 6641602578041397330052) (lf 11806492703664571285536) (lf 7047258153)) (node (node (lf 1812111379) (lf 1597575) (lf 1812111379) (lf 1812111379)) (lf 1053944579064422562) (lf 5167947789) (lf 974947)) (node (node (lf 119307280490633) (lf 125355600674856) (lf 119307280490633) (lf 119307280490633)) (lf 11879653521) (lf 118211661586583) (lf 16846119099)) (node (node (lf 53330676293649) (lf 589891) (lf 53330676293649) (lf 53330676293649)) (lf 833265998702641304) (lf 12987084341976316379168) (lf 3490073))) (node (node (node (lf 684626317392527492) (lf 3391845) (lf 684626317392527492) (lf 684626317392527492)) (lf 100617059360931) (lf 1630403) (lf 16846266603)) (node (node (lf 46732801155093) (lf 17046757502) (lf 46732801155093) (lf 46732801155093)) (lf 130303739076749) (lf 909391) (lf 2023651)) (node (node (lf 120407060603027) (lf 126455380754476) (lf 120407060603027) (lf 120407060603027)) (lf 12550856883) (lf 6241869851) (lf 1148555360443678942)) (node (node (lf 123705863905425) (lf 14227767368) (lf 123705863905425) (lf 123705863905425)) (lf 1126004372998078618) (lf 6778806307) (lf 3522857)))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 125358553464916) (lf 1351717) (lf 1351717)) (lf 69823350956087) (lf 9003074085041039229092)) (node (node (lf 647199) (lf 3219847) (lf 647199) (lf 647199)) (lf 101716168335497) (lf 98531217821735768159698950) (lf 130307497500845)) (node (node (lf 7822230218758660702340) (lf 12080873524) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16040452267) (lf 14698602707) (lf 8523800631)) (node (node (lf 990879889489084556) (lf 12214460470) (lf 990879889489084556) (lf 990879889489084556)) (lf 1098977826827436180) (lf 123709890928845) (lf 3293443))) (node (node (node (lf 11074084997) (lf 3227975) (lf 11074084997) (lf 11074084997)) (lf 125905692565667) (lf 140200551866551) (lf 8781695141208057757862)) (node (node (lf 9731940489) (lf 11275395112) (lf 9731940489) (lf 9731940489)) (lf 102816082665643) (lf 1679555) (lf 16040960209)) (node (node (lf 7896026205551489900678) (lf 98967321215016) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 11879702701) (lf 9003002018649834406036) (lf 8590901352)) (node (node (lf 10671579287) (lf 126456320278586) (lf 10671579287) (lf 10671579287)) (lf 9076653869361651826838) (lf 123710025162911) (lf 3244303))) (node (node (node (lf 1368199) (lf 3473749) (lf 1368199) (lf 1368199)) (lf 1368103) (lf 869299194036617376) (lf 15638257893)) (node (node (lf 10403094675) (lf 1695879) (lf 10403094675) (lf 10403094675)) (lf 59926672416805) (lf 15906513101) (lf 1007699)) (node (node (lf 7969714099905612644488) (lf 100067101294636) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3691421747) (lf 9076798002144061571222) (lf 1711438235333001276)) (node (node (lf 106113677910173) (lf 14362001475) (lf 106113677910173) (lf 106113677910173)) (lf 94905178124558541550665770) (lf 123710025113761) (lf 3178785))) (node (node (node (lf 86321394720901) (lf 3359079) (lf 86321394720901) (lf 86321394720901)) (lf 8486285992611741450374) (lf 55530505183301) (lf 16040943787)) (node (node (lf 117108257235091) (lf 98966247473176) (lf 117108257235091) (lf 117108257235091)) (lf 1062944631225090188) (lf 1958095) (lf 2056403)) (node (node (lf 981871590655615122) (lf 105565196386356) (lf 981871590655615122) (lf 981871590655615122)) (lf 12550824083) (lf 14832853203) (lf 1148553160883421374)) (node (node (lf 8265006124671624741008) (lf 15435874376) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738222026805) (lf 15772475619) (lf 3522861)))) (node (node (node (node (lf 1204359) (lf 3244351) (lf 1204359) (lf 1204359)) (node (lf 29140078338083) (lf 125358687682646) (lf 29140078338083) (lf 29140078338083)) (lf 96114251522628260181950494) (lf 9003074085041038983332)) (node (node (lf 1302673) (lf 3441021) (lf 1302673) (lf 1302673)) (lf 6789194545579406164104) (lf 57729796874309) (lf 13503584176538181550126)) (node (node (lf 84023517546408279781031942) (lf 1278019) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 8781505959783715651750) (lf 1744981) (lf 17114783975)) (node (node (lf 2214846487) (lf 123157516910646) (lf 2214846487) (lf 2214846487)) (lf 11437512784544503578662) (lf 1008927827197329612) (lf 3416479))) (node (node (node (lf 13221601413) (lf 3490121) (lf 13221601413) (lf 13221601413)) (lf 125905692598437) (lf 140200551833759) (lf 1908841)) (node (node (lf 11879456905) (lf 12080701492) (lf 11879456905) (lf 11879456905)) (lf 129205167038635) (lf 1925327) (lf 16040730801)) (node (node (lf 1261025489527685128) (lf 11274838056) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 106114751766697) (lf 1761367) (lf 1007723)) (node (node (lf 14966579351) (lf 12885549120) (lf 14966579351) (lf 14966579351)) (lf 101717107974297) (lf 8265145767599913156766) (lf 3211543))) (node (node (node (lf 22541666230281) (lf 3490135) (lf 22541666230281) (lf 22541666230281)) (lf 88859811084653856798556166) (lf 869299194036617376) (lf 128108541542568)) (node (node (lf 14161240211) (lf 14362402902) (lf 14161240211) (lf 14161240211)) (lf 90673421238057828838834188) (lf 13758931085) (lf 679987)) (node (node (lf 7969822190145161560200) (lf 13087637548) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3959873587) (lf 123709622509781) (lf 115457138711704186634747998)) (node (node (lf 123708011454623) (lf 15301640259) (lf 123708011454623) (lf 123708011454623)) (lf 94905178124557991190806554) (lf 1013431976714764496) (lf 3309861))) (node (node (node (lf 112711552868493) (lf 3309929) (lf 112711552868493) (lf 112711552868493)) (lf 57727649128487) (lf 55531042021381) (lf 1941613)) (node (node (lf 86321931657349) (lf 13087473688) (lf 86321931657349) (lf 86321931657349)) (lf 4228259887) (lf 15101206733) (lf 1728691)) (node (node (lf 88521223397517) (lf 13893009460) (lf 88521223397517) (lf 88521223397517)) (lf 1387141674136125460) (lf 16846151899) (lf 8658083937)) (node (node (lf 2886000675) (lf 14362001487) (lf 2886000675) (lf 2886000675)) (lf 4094124085) (lf 1876069) (lf 3375413)))) (node (node (node (node (lf 1597603) (lf 3350935) (lf 1597603) (lf 1597603)) (node (lf 55528894308389) (lf 126458870415456) (lf 55528894308389) (lf 55528894308389)) (lf 140200686117051) (lf 108203214755541699262988326)) (node (node (lf 1433759) (lf 3359103) (lf 1433759) (lf 1433759)) (lf 8560118009301034123400) (lf 12101532526851584983048) (lf 17114718439)) (node (node (lf 100615985504407) (lf 1695900) (lf 100615985504407) (lf 100615985504407)) (lf 35737416605737) (lf 1531274456545656852) (lf 16577781943)) (node (node (lf 4228112411) (lf 105565599039546) (lf 4228112411) (lf 4228112411)) (lf 101717107957927) (lf 1826911) (lf 3547567))) (node (node (node (lf 7231862348606289805445) (lf 3260747) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517413499013) (lf 1581121) (lf 7047274569)) (node (node (lf 14027202705) (lf 12886007872) (lf 14027202705) (lf 14027202705)) (lf 837765199746654370) (lf 1679437) (lf 130857723101360)) (node (node (lf 119307817394327) (lf 13892911144) (lf 119307817394327) (lf 119307817394327)) (lf 12953460909) (lf 12618104422856248573974) (lf 17114816747)) (node (node (lf 35736342749209) (lf 123158187999296) (lf 35736342749209) (lf 35736342749209)) (lf 106115288703145) (lf 53332690051105) (lf 3375385))) (node (node (node (lf 84122371432581) (lf 3318163) (lf 84122371432581) (lf 84122371432581)) (lf 127004935774371) (lf 581699) (lf 7181459499)) (node (node (lf 46730922074131) (lf 15301927012) (lf 46730922074131) (lf 46730922074131)) (lf 95119232770189) (lf 8707854109071898083468) (lf 2007267)) (node (node (lf 87421711769747) (lf 116559775957036) (lf 87421711769747) (lf 87421711769747)) (lf 12282405043) (lf 123159866687700) (lf 140204578824383)) (node (node (lf 106113677893777) (lf 17046683715) (lf 106113677893777) (lf 106113677893777)) (lf 102816351084699) (lf 1013430876934635680) (lf 3375401))) (node (node (node (lf 918820095555379332) (lf 3244399) (lf 918820095555379332) (lf 918820095555379332)) (lf 57727649128457) (lf 125907840311429) (lf 7315497005)) (node (node (lf 117108257235077) (lf 116558433779736) (lf 117108257235077) (lf 117108257235077)) (lf 4228243495) (lf 1008921229322190992) (lf 16443416757)) (node (node (lf 121506572230797) (lf 125356405981236) (lf 121506572230797) (lf 121506572230797)) (lf 99517816152213) (lf 1810525) (lf 1056833)) (node (node (lf 11476967587) (lf 15301640271) (lf 11476967587) (lf 11476967587)) (lf 4094074925) (lf 13134568226422340206660) (lf 3506485))))) (node (node (node (node (node (lf 286727) (lf 3506487) (lf 286727) (lf 286727)) (node (lf 15235080355) (lf 17047347326) (lf 15235080355) (lf 15235080355)) (lf 69823350956091) (lf 128108474179749)) (node (node (lf 647185) (lf 3252619) (lf 647185) (lf 647185)) (lf 92919941079177) (lf 1630279) (lf 15906676941)) (node (node (lf 117110136283269) (lf 139648178307096) (lf 117110136283269) (lf 117110136283269)) (lf 16040468655) (lf 14430150867) (lf 974935)) (node (node (lf 720662262378037388) (lf 12214362166) (lf 720662262378037388) (lf 720662262378037388)) (lf 1098979476296319140) (lf 123709890978005) (lf 3227907))) (node (node (node (lf 2483200005) (lf 3522881) (lf 2483200005) (lf 2483200005)) (lf 99517145063587) (lf 140200686117023) (lf 131407143297191)) (node (node (lf 3288473609) (lf 1277959) (lf 3288473609) (lf 3288473609)) (lf 58827831877675) (lf 876623) (lf 140203773452463)) (node (node (lf 118209782210711) (lf 15436316774) (lf 118209782210711) (lf 118209782210711)) (lf 11215908654132681342992) (lf 134705007206549) (lf 8590901352)) (node (node (lf 10805829783) (lf 117660227125306) (lf 10805829783) (lf 10805829783)) (lf 9076653869361651925158) (lf 140202833862875) (lf 3326221))) (node (node (node (lf 581639) (lf 3375445) (lf 581639) (lf 581639)) (lf 8412490009117514285188) (lf 106115691389105) (lf 57731139051561)) (node (node (lf 1812127763) (lf 589831) (lf 1812127763) (lf 1812127763)) (lf 1417261) (lf 7315628109) (lf 974931)) (node (node (lf 119309428007061) (lf 126455112319016) (lf 119309428007061) (lf 119309428007061)) (lf 12953460881) (lf 122609976533143) (lf 8657936477)) (node (node (lf 10625756950164884619280) (lf 1597512) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 864792845495894168) (lf 123710025212121) (lf 3522841))) (node (node (node (lf 756683911430455428) (lf 3457381) (lf 756683911430455428) (lf 756683911430455428)) (lf 127005875298467) (lf 1728707) (lf 15906726059)) (node (node (lf 46732801122309) (lf 10470227992) (lf 46732801122309) (lf 46732801122309)) (lf 792728653582860428) (lf 1712335) (lf 2023635)) (node (node (lf 120409073885339) (lf 139649520484396) (lf 120409073885339) (lf 120409073885339)) (lf 12282388643) (lf 6376087579) (lf 1148555360443678910)) (node (node (lf 123708011454617) (lf 14362001480) (lf 123708011454617) (lf 123708011454617)) (lf 1126004372998013082) (lf 15504023779) (lf 3195179)))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 1204357) (lf 1204357)) (node (lf 24741763391523) (lf 126458065109076) (lf 24741763391523) (lf 24741763391523)) (lf 34638576148527) (lf 8707908163813707907236)) (node (node (lf 647215) (lf 3375485) (lf 647215) (lf 647215)) (lf 128105521160359) (lf 963883583311200390) (lf 1067481769849749676)) (node (node (lf 1237015) (lf 12215091254) (lf 1237015) (lf 1237015)) (lf 12819226791) (lf 14430134419) (lf 7986798679)) (node (node (lf 990878240020267148) (lf 13893025846) (lf 990878240020267148) (lf 990878240020267148)) (lf 1098979476296204436) (lf 123709890928797) (lf 3318163))) (node (node (node (lf 13221568645) (lf 3375433) (lf 13221568645) (lf 13221568645)) (lf 125906229436579) (lf 140200551866543) (lf 9076843046387410583718)) (node (node (lf 10805715085) (lf 11543085063) (lf 10805715085) (lf 10805715085)) (lf 129204361732267) (lf 1794253) (lf 16040960177)) (node (node (lf 1253401) (lf 100066832859176) (lf 1253401) (lf 1253401)) (lf 106114751783081) (lf 9002984002601856041108) (lf 1048680)) (node (node (lf 12819095707) (lf 139650460008506) (lf 12819095707) (lf 12819095707)) (lf 9076653868811560468630) (lf 140202833862815) (lf 3260687))) (node (node (node (lf 1630343) (lf 3490133) (lf 1630343) (lf 1630343)) (lf 30239724216359) (lf 106115624272048) (lf 128108608659625)) (node (node (lf 10403111059) (lf 14227767303) (lf 10403111059) (lf 10403111059)) (lf 90671650296583557193433100) (lf 14027432077) (lf 1007667)) (node (node (lf 7969822190145161576596) (lf 102266124582956) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3959857203) (lf 9076770979996205891734) (lf 1711434935858593852)) (node (node (lf 123705863954589) (lf 14362894422) (lf 123705863954589) (lf 123705863954589)) (lf 94905178124558541550665754) (lf 123709890961617) (lf 3244321))) (node (node (node (lf 95117487743109) (lf 3408231) (lf 95117487743109) (lf 95117487743109)) (lf 8486322024707362447494) (lf 55531042054213) (lf 15772442795)) (node (node (lf 99516339626131) (lf 100065759117336) (lf 99516339626131) (lf 99516339626131)) (lf 1062946280693858444) (lf 1712209) (lf 2056371)) (node (node (lf 981886983952629915) (lf 13087703092) (lf 981886983952629915) (lf 981886983952629915)) (lf 6863008549520194945170) (lf 16846135515) (lf 9408965512754617893054)) (node (node (lf 1335331) (lf 17046683720) (lf 1335331) (lf 1335331)) (lf 35738222026797) (lf 15504007331) (lf 3178801)))) (node (node (node (node (lf 1335431) (lf 3277119) (lf 1335431) (lf 1335431)) (node (lf 55528357404707) (lf 126458199326806) (lf 55528357404707) (lf 55528357404707)) (lf 106115691405495) (lf 1892455)) (node (node (lf 1433745) (lf 3473789) (lf 1433745) (lf 1433745)) (lf 8560118009301034123428) (lf 57729259970569) (lf 16040943847)) (node (node (lf 87421443301523) (lf 1597596) (lf 87421443301523) (lf 87421443301523)) (lf 1450033) (lf 1531274456545771588) (lf 17114783959)) (node (node (lf 4228128799) (lf 125356540198966) (lf 4228128799) (lf 4228128799)) (lf 11437512784544503578646) (lf 1008927827197329564) (lf 3449251))) (node (node (node (lf 11074183301) (lf 3162443) (lf 11074183301) (lf 11074183301)) (lf 99517145063557) (lf 9371810785588751483038) (lf 7047274597)) (node (node (lf 14026940553) (lf 12214255623) (lf 14026940553) (lf 14026940553)) (lf 102816082649251) (lf 1794243) (lf 130857723298000)) (node (node (lf 1261025489527668744) (lf 13087604776) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 97318390276241) (lf 12618104422856248672326) (lf 1007707)) (node (node (lf 14966841503) (lf 13893107776) (lf 14966841503) (lf 14966841503)) (lf 106115288719529) (lf 9371954918371161129118) (lf 3227927))) (node (node (node (lf 40133852274697) (lf 3539287) (lf 40133852274697) (lf 40133852274697)) (lf 88859811120685952419553286) (lf 106115221553312) (lf 1925227)) (node (node (lf 7748434236364146507923) (lf 15033171975) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 90673421238059478307602444) (lf 15906611405) (lf 13651140118577370775602)) (node (node (lf 1269787) (lf 11543314476) (lf 1269787) (lf 1269787)) (lf 3691405347) (lf 119311441764505) (lf 115457138711704186634747966)) (node (node (lf 88521223381137) (lf 15302418532) (lf 88521223381137) (lf 88521223381137)) (lf 105015911276699) (lf 1013431976714764448) (lf 3227943))) (node (node (node (lf 95118293049477) (lf 3359083) (lf 95118293049477) (lf 95118293049477)) (lf 57727112241161) (lf 97926681079912863791333380) (lf 7315742821)) (node (node (lf 99516339658901) (lf 10201137176) (lf 99516339658901) (lf 99516339658901)) (lf 7449485359) (lf 123709085556881) (lf 9224480056518695862450)) (node (node (lf 121506840682651) (lf 116560312827956) (lf 121506840682651) (lf 121506840682651)) (lf 1387137825643986964) (lf 14967070875) (lf 8658083905)) (node (node (lf 6644129827) (lf 14362992726) (lf 6644129827) (lf 6644129827)) (lf 4094124077) (lf 59930430971973) (lf 3391797)))) (node (node (node (node (lf 873787397950718084) (lf 3375425) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29140078338053) (lf 139653010145376) (lf 29140078338053) (lf 29140078338053)) (lf 106115691372719) (lf 108203214782563847118569510)) (node (node (lf 1695919) (lf 3383707) (lf 1695919) (lf 1695919)) (lf 8560118009301034107016) (lf 12101532530700077023240) (lf 16040911023)) (node (node (lf 118208171548823) (lf 14228357204) (lf 118208171548823) (lf 118208171548823)) (lf 26941055115281) (lf 119311307530437) (lf 16577650871)) (node (node (lf 6375596059) (lf 13087752250) (lf 6375596059) (lf 6375596059)) (lf 105015777091751) (lf 69825498701915) (lf 3178761))) (node (node (node (lf 1105927) (lf 3293515) (lf 1105927) (lf 1105927)) (lf 125906229502117) (lf 35738356162593) (lf 7047274537)) (node (node (lf 7674638256168252833928) (lf 548871) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1053937981860438178) (lf 5436448837) (lf 130857454665904)) (node (node (lf 119307280507017) (lf 116559507521576) (lf 119307280507017) (lf 119307280507017)) (lf 11879686289) (lf 122610110881991) (lf 17114816731)) (node (node (lf 53330676293663) (lf 125357211287616) (lf 53330676293663) (lf 53330676293663)) (lf 106115288703129) (lf 12987084341976450695248) (lf 3408153))) (node (node (node (lf 92918464454789) (lf 3408225) (lf 92918464454789) (lf 92918464454789)) (lf 100617059377319) (lf 680003) (lf 109412288176133265261609002)) (node (node (lf 46732801122323) (lf 15435874311) (lf 46732801122323) (lf 46732801122323)) (lf 130303739125925) (lf 663631) (lf 2007251)) (node (node (lf 102815008792731) (lf 117659287601196) (lf 102815008792731) (lf 102815008792731)) (lf 12550840499) (lf 119311374647448) (lf 140204578693311)) (node (node (lf 123705863938193) (lf 17047249022) (lf 123705863938193) (lf 123705863938193)) (lf 138001260044443) (lf 1859683) (lf 3408169))) (node (node (node (lf 918828891648401540) (lf 3285391) (lf 918828891648401540) (lf 918828891648401540)) (lf 10920688686960707141640) (lf 125908377182341) (lf 13429720636300764741676)) (node (node (lf 117110136316053) (lf 117657945423896) (lf 117110136316053) (lf 117110136316053)) (lf 7449468967) (lf 1728595) (lf 134705476960436)) (node (node (lf 88521223348365) (lf 126455917625396) (lf 88521223348365) (lf 88521223348365)) (lf 101716973625493) (lf 6510321755) (lf 8657838145)) (node (node (lf 12013838499) (lf 15302516836) (lf 12013838499) (lf 12013838499)) (lf 1564735) (lf 13134568226422340206628) (lf 3522869))))) (node (node (node (node (node (lf 286739) (lf 3522871) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 117661971955796) (lf 15235113123) (lf 15235113123)) (lf 35738356211759) (lf 130307497435301)) (node (node (lf 253959) (lf 3449251) (lf 253959) (lf 253959)) (lf 101716705222823) (lf 56630687899719) (lf 15906676909)) (node (node (lf 6641530511650192507012) (lf 11275567144) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11745452199) (lf 14698586323) (lf 974903)) (node (node (lf 8117288054694580748428) (lf 13087719478) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1098979476296319124) (lf 123709890977949) (lf 3252619))) (node (node (node (lf 4630814725) (lf 3547567) (lf 4630814725) (lf 4630814725)) (lf 125905424130211) (lf 105015911309487) (lf 9076870068535266394310)) (node (node (lf 3288604689) (lf 1278087) (lf 3288604689) (lf 3288604689)) (lf 10994736874783114616866) (lf 12175328519692063703106) (lf 9372022478413690945710)) (node (node (lf 6715326495144419672198) (lf 17046929534) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 97318524526761) (lf 9003002018649834406084) (lf 1048694)) (node (node (lf 12819112095) (lf 123157785346106) (lf 12819112095) (lf 12819112095)) (lf 9076653869361651925142) (lf 123710025195679) (lf 3162383))) (node (node (node (lf 1122439) (lf 3391829) (lf 1122439) (lf 1122439)) (lf 8412526037914533249156) (lf 106115691389089) (lf 7047028777)) (node (node (lf 82814444134824463330082835) (lf 1105992) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 59926672416811) (lf 14027432133) (lf 974899)) (node (node (lf 119309428007049) (lf 139649252048936) (lf 119309428007049) (lf 119309428007049)) (lf 7084346957107568115856) (lf 9076798002144061571270) (lf 1711438235333132380)) (node (node (lf 10625756967207516225552) (lf 1597519) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 864792845361676440) (lf 123710025212113) (lf 3195163))) (node (node (node (lf 1155085) (lf 3506533) (lf 1155085) (lf 1155085)) (lf 127005875364007) (lf 1859779) (lf 16040943843)) (node (node (lf 86321931657363) (lf 92369177608216) (lf 86321931657363) (lf 86321931657363)) (lf 1062946280693907620) (lf 1695943) (lf 2023603)) (node (node (lf 120409073868947) (lf 100067638165556) (lf 120409073868947) (lf 120409073868947)) (lf 12282388627) (lf 104576584825608357357961242) (lf 1148555360443547838)) (node (node (lf 123708011454609) (lf 15033172040) (lf 123708011454609) (lf 123708011454609)) (lf 1126002723126591642) (lf 15772459235) (lf 3391789)))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 1335429) (lf 1335429)) (node (lf 29139809902627) (lf 139652204838996) (lf 29139809902627) (lf 29139809902627)) (lf 34638576148511) (lf 9003056068993060733092)) (node (node (lf 9961593105864873607174) (lf 3391869) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 101716168319113) (lf 1035941177349128326) (lf 1957999)) (node (node (lf 30238650343447) (lf 12483526714) (lf 30238650343447) (lf 30238650343447)) (lf 16040452263) (lf 14698569875) (lf 7986798647)) (node (node (lf 990879889489035404) (lf 116560447045686) (lf 990879889489035404) (lf 990879889489035404)) (lf 1499191) (lf 123709890863261) (lf 3326211))) (node (node (node (lf 10000375941) (lf 3408201) (lf 10000375941) (lf 10000375941)) (lf 99517413531813) (lf 140200551866527) (lf 9076870068535266164902)) (node (node (lf 14026940557) (lf 11543830572) (lf 14026940557) (lf 14026940557)) (lf 102815948431523) (lf 1925325) (lf 16040927441)) (node (node (lf 1261025489527685140) (lf 102265856147496) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 11879702697) (lf 9003002017000365523092) (lf 2056315)) (node (node (lf 14966579355) (lf 13087801408) (lf 14966579355) (lf 14966579355)) (lf 106115288719541) (lf 140202699612375) (lf 3293455))) (node (node (node (lf 1122313) (lf 3359063) (lf 1122313) (lf 1122313)) (lf 56628540153895) (lf 106115624272032) (lf 15638257833)) (node (node (lf 12013723795) (lf 14228185172) (lf 12013723795) (lf 12013723795)) (lf 90673421238059478307651620) (lf 14832738501) (lf 811091)) (node (node (lf 7969822186296669536392) (lf 105564659515436) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3557187619) (lf 9076798002144061472918) (lf 1711438234393477180)) (node (node (lf 106113677910169) (lf 15033172035) (lf 106113677910169) (lf 106113677910169)) (lf 94905178124558541550600218) (lf 123709890896033) (lf 3359011))) (node (node (node (lf 95118293082253) (lf 3424615) (lf 95118293082253) (lf 95118293082253)) (lf 8486322024707295297670) (lf 46734143692805) (lf 16846250155)) (node (node (lf 117108525670547) (lf 102264782405656) (lf 117108525670547) (lf 117108525670547)) (lf 3288719403) (lf 12396576851988690042896) (lf 1859795)) (node (node (lf 981886983952621714) (lf 12080185396) (lf 981886983952621714) (lf 981886983952621714)) (lf 1482805) (lf 14832853147) (lf 1056895)) (node (node (lf 2617548835) (lf 14227767375) (lf 2617548835) (lf 2617548835)) (lf 4362575931) (lf 15772442787) (lf 3260721)))) (node (node (node (node (lf 1335443) (lf 3309887) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 139652339056726) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405487) (lf 57731273252903)) (node (node (lf 1302663) (lf 3506557) (lf 1302663) (lf 1302663)) (lf 8560081976655523119240) (lf 57729796874249) (lf 17114718443)) (node (node (lf 100615582834835) (lf 1278024) (lf 100615582834835) (lf 100615582834835)) (lf 26941189365801) (lf 1531274456545771540) (lf 17114783927)) (node (node (lf 6375612447) (lf 126456051843126) (lf 6375612447) (lf 6375612447)) (lf 11437512780695877238806) (lf 995415378645057692) (lf 3482023))) (node (node (node (lf 13221666949) (lf 3195211) (lf 13221666949) (lf 13221666949)) (lf 125906229469349) (lf 9371810785588483047582) (lf 57731273498697)) (node (node (lf 11879587985) (lf 12214919222) (lf 11879587985) (lf 11879587985)) (lf 129205167055019) (lf 1925339) (lf 130857723297968)) (node (node (lf 119307280507029) (lf 11274879016) (lf 119307280507029) (lf 119307280507029)) (lf 11879686313) (lf 12618104422856248672278) (lf 1007675)) (node (node (lf 8191210140627843104918) (lf 116561118134336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288719513) (lf 9371950412022486253726) (lf 3277079))) (node (node (node (lf 40134926082057) (lf 3490139) (lf 40134926082057) (lf 40134926082057)) (lf 96218610196643) (lf 1597507) (lf 7315742763)) (node (node (lf 1220629) (lf 15033491552) (lf 1220629) (lf 1220629)) (lf 97318390292645) (lf 14832738445) (lf 2023669)) (node (node (lf 32437673615379) (lf 11543371820) (lf 32437673615379) (lf 32437673615379)) (lf 3691405331) (lf 123709622509721) (lf 115457138711704186634616894)) (node (node (lf 106113677893785) (lf 15435874371) (lf 106113677893785) (lf 106113677893785)) (lf 105015911211163) (lf 1013431976714698912) (lf 3309863))) (node (node (node (lf 112710479093893) (lf 3178861) (lf 112710479093893) (lf 112710479093893)) (lf 57727649128485) (lf 125908377247941) (lf 7315742765)) (node (node (lf 117108525703317) (lf 10201194520) (lf 117108525703317) (lf 117108525703317)) (lf 4228243499) (lf 14027432081) (lf 16443547861)) (node (node (lf 86322065875085) (lf 117659824472116) (lf 86322065875085) (lf 86322065875085)) (lf 11363464594523139899412) (lf 14698569883) (lf 70927023611969)) (node (node (lf 87650737709102135901454371) (lf 15033172047) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4362575925) (lf 59930430971941) (lf 3424565)))) (node (node (node (node (lf 1409359877) (lf 3408193) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 126459138850916) (lf 55528894341157) (lf 55528894341157)) (lf 106115691372703) (lf 131407277777063)) (node (node (lf 927837191354318982) (lf 3441023) (lf 927837191354318982) (lf 927837191354318982)) (lf 1400875) (lf 12101532530700077006856) (lf 17114718383)) (node (node (lf 118209782161559) (lf 14362574934) (lf 118209782161559) (lf 118209782161559)) (lf 35737416605713) (lf 121510330785941) (lf 1144050110474928310)) (node (node (lf 4228112407) (lf 12482838586) (lf 4228112407) (lf 4228112407)) (lf 105015642841255) (lf 69825498701911) (lf 3211529))) (node (node (node (lf 73735) (lf 3342667) (lf 73735) (lf 73735)) (lf 125905692565637) (lf 11806492703664705601584) (lf 57731273269289)) (node (node (lf 1204243) (lf 1597447) (lf 1204243) (lf 1204243)) (lf 1053944579064430763) (lf 6241755205) (lf 129757943038128)) (node (node (lf 88520954912905) (lf 117659019165736) (lf 88520954912905) (lf 88520954912905)) (lf 106114751733905) (lf 122610110881943) (lf 17114816699)) (node (node (lf 35736342700049) (lf 126456722931776) (lf 35736342700049) (lf 35736342700049)) (lf 101716973658265) (lf 12987084341976450695200) (lf 3424537))) (node (node (node (lf 92919001325701) (lf 3490145) (lf 92919001325701) (lf 92919001325701)) (lf 127005338443943) (lf 811075) (lf 16040960235)) (node (node (lf 29138736029701) (lf 15436144742) (lf 29138736029701) (lf 29138736029701)) (lf 130303739125901) (lf 647239) (lf 2007219)) (node (node (lf 120407194837147) (lf 123156845821996) (lf 120407194837147) (lf 120407194837147)) (lf 12148170915) (lf 123159866687640) (lf 140204310257855)) (node (node (lf 123708011454621) (lf 647240) (lf 123708011454621) (lf 123708011454621)) (lf 855786745484361882) (lf 6913040483) (lf 3424553))) (node (node (node (lf 918828892453707908) (lf 3342703) (lf 918828892453707908) (lf 918828892453707908)) (lf 10920940892388331929636) (lf 1026937276964839618) (lf 15906726117)) (node (node (lf 99516339626117) (lf 123155503644696) (lf 99516339626117) (lf 99516339626117)) (lf 11879702699) (lf 5839167571) (lf 2023543)) (node (node (lf 121506840682645) (lf 139650057355316) (lf 121506840682645) (lf 121506840682645)) (lf 134702591025301) (lf 6241869909) (lf 8657838145)) (node (node (lf 15235063971) (lf 15435874383) (lf 15235063971) (lf 15235063971)) (lf 35738356244535) (lf 13134550210374361710628) (lf 3359031))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x289632782610535 0x190c4f58261126d 0x77c2284a278c6a 0x7740e6809e9453) (w 0x1cec39e84b89457 0x28be1eb82e8945b 0x28c6117823d0ca5 0x1adc519c6330e51)) (q (w 0x1e9c44487ec946b 0x1fd23f6c08f0646 0x1dec3924a379122 0x28ee31a87249473) (w 0x1e3e00487910f1d 0x1e4627c83430d79 0x1fda51ec7370e91 0x1bfc3934a3f8f2a))) (q (q (w 0xa740fc826e9483 0x1bfc3944a438536 0x1e144428838948b 0x1caa523c009094e) (w 0x2244423472b8efe 0x20963cd88249493 0x2192525c34b06e5 0x293e3fc8a4d9102)) (q (w 0x1e1600487870f09 0x23c3c1888b0f51 0x221c41047878012 0x294e0ff85f094a3) (w 0xd0c14e80b50d7d 0x22743ff4a558ca2 0x21ae44e886a94af 0x18d452cc7030e51)))) (q (q (q (w 0x2976381872494b7 0x13e42eb4a5f8ef6 0x295611b8a5494c3 0x207c531c891111d) (w 0x299e220874b14cb 0x299a534ca650881 0x7ec1614a678382 0xdca535c2ed05d2)) (q (w 0x1e644264a6d869a 0x29be51f88928f33 0x182a538c21b06e1 0x8f43054a738d0e) (w 0x1845214a758d0e 0x290e2128341013e 0xf2c3a482c7087d 0x290e1e08a42858f))) (q (q (w 0x29de0e981e7013d 0xdc253cc20104dd 0x29f61fd8a7b843e 0xbb253fc21706e1) (w 0x40c1c54a8180de 0x1e9c444879c9507 0x290a3cec08f00b2 0x18f44f54a438842)) (q (w 0x2a1e0f1809e950b 0x1c0c544c77b0e4d 0x2a363cc87fa9517 0x17dc2fa83710a2a) (w 0x2a3e3a5874f0d9a 0x21241b885f90a29 0x2a3c44987950fee 0x1fd444887bc8bf3))))) (q (q (q (q (w 0x151a548c131151f 0x1e6c3fe4a938a0a 0x2a5e3bc8726952b 0x2a662c785870971) (w 0x200a54dc1ad0af1 0x14142a54803910e 0x2a7e2f28628953b 0x49a550c3670039)) (q (w 0x18a2551c1ab019a 0x226a552c5e50c9a 0x1e6c4034aa7913a 0x21be443886e900f) (w 0x2aa61b080f1070d 0x2172555c5050a99 0x16fc4478aad9122 0x217e430885e911f))) (q (q (w 0x299422148239046 0x2ac62c6852a955f 0xe941d481b10251 0x1ea444588369567) (w 0x5aa55ac08f094e 0xd0435e4ab7835e 0x2aee1a086b69573 0x2af64ce88b90039)) (q (w 0x27a55fc50901a9 0x72560c8cf13e2 0x8bc4b049c99392 0x2b1651b881e9587) (w 0x2b1e19b8341129d 0xe1a556caad108d 0x2b2e1b08ac981d2 0x1f1a3f3c8910fcd)))) (q (q (q (w 0x1c542a54acd9116 0x2b4627f8518959f 0x14aa3c6c78d0f71 0xd7c1c247b98a0e) (w 0x2b5620d83e295a7 0x92256bc2250709 0x92614e829b03f2 0x27a431c89110c5)) (q (w 0x1e5c3fc4ad9865a 0xcb412e829a95b7 0x2b7e20e83a295bb 0xc0c570c1a7013d) (w 0x2b9637383aa95c7 0x97456fcadf083a 0x2194440884a95cf 0x2ba620c809e9097))) (q (q (w 0x1d92575ca4f0bfd 0xea2576c4210e2e 0xa5a577c25906ca 0x220444a4af184ae) (w 0x2bd637083e295e7 0x1d2a57bc6250ed9 0x1cdc3a54af98d96 0x2bf612c801c95f7)) (q (w 0x2bfe39886790e91 0x1d92580c73f07d1 0x98414c4b038d36 0x1c5c21983a6960b) (w 0x2c26114838a960f 0x1c92585c5e50c11 0x2b142214b0d8e0e 0x2c46184809e961f)))))) (q (q (q (q (q (w 0x2c4e1b583690039 0x27a58aca8d0a31 0x7e414e4b1784ba 0x109404f4b198536) (w 0x1c143934b1b8846 0x2c7e21583a6963b 0x2c42590c327013d 0x2c461f183e7034e)) (q (w 0x2ba2591c6330e49 0x1dfc3934ae9882e 0x2c9e0b284b8964b 0x27a594c2af07cd) (w 0xd945504b2b82ba 0x16a438a87669543 0x10b4217809e965b 0x26041f8894a965f))) (q (q (w 0x2cce1a084549663 0xe9a59ac7070e4d 0x211c28c4b378e2e 0x1c9c40f86c50f26) (w 0x8dc1c447938886 0x2ce616f818a908f 0xf8259dc5ad0ecd 0x20dc2534b3d884e)) (q (w 0x2d062f4860a967f 0x114a5a1c71d074d 0xaac5954b4583be 0x2cf61558b3c9657) (w 0x2d1e0ae842907c5 0x1d2a5a4cb3d013e 0x221c4244b4b8d9a 0x26ea5a7c893169b)))) (q (q (q (w 0x1af25a8c1d703b2 0x1cb25a9c69f065e 0x293c1b84b558c8e 0x2d225abc5ff149f) (w 0x2d6636f86d900de 0x1c9c32087011441 0x1ce41e54b5b8e5a 0x2d7e0e4809e96bb)) (q (w 0x224a5b0c4ff0a6d 0x1cc43a44b63910e 0x2d9e2ef85fc96cb 0x1e063c08835094d) (w 0xc1605b8305013d 0x2da61a28331013d 0x1dac210877b1221 0x1bfc2d4869b0e5a))) (q (q (w 0x1c0c4928701124e 0x1c1c4868705123e 0x1de43964b6b8e52 0x2dae5b5892116db) (w 0x1d925b7c7730e4d 0x2dce3138b718dd2 0x2dd634d82610c51 0x1c043838927121a)) (q (w 0x249454b85e50dfe 0x190431d89071246 0x2dac31989170c8e 0x2de607d852c96ef) (w 0x2dee33f85e70c11 0x22325bec32f013d 0x89c3054b7f94ae 0x102e205843e9703))))) (q (q (q (q (w 0x1d8a5c1c1e50bb5 0x46c04f4b858b4a 0x168c2858546970f 0x1a542f586269713) (w 0x2e3638087269717 0x2da421285ad0ed5 0x2e3e34d87130d7a 0x1c045c8c76f0e4d)) (q (w 0x2e3c5cac9271727 0x2484319891b114e 0x245c31d892516ee 0x4742a54b9796d6) (w 0x2e6e3ba87269733 0x16a43b14b9d8e02 0x1a142468a2d173f 0x1a6c38986b50c4e))) (q (q (w 0x2e5c4888b9d124e 0x18cc48d8915114e 0x248c2f28b771242 0x245c31d89250c82) (w 0x16a42464b9796d6 0x1c4c51686270ec6 0x13cc5ca8ba18d36 0x190449185e5172e)) (q (w 0x248448b863b124a 0x246c5b5863316ee 0x183a48dc8a7122a 0x2dae37b823908fa) (w 0x2dde11f822b0039 0x20525cac0b7013d 0x23c20987ad10fa 0x2e8e1ae8384972f)))) (q (q (q (w 0x78419f83c108a5 0x32c2b7816a974b 0x135433284b8974f 0x2eae1fd83709753) (w 0x2eb61b1841507c5 0x2da25d7c89d109d 0x93c13f4bb18b5a 0x1d225dac6391767)) (q (w 0xe325dbc5fd0d92 0xa521c1c3830dbe 0x1c1c394438d8c9a 0x1c3c12783929773) (w 0x2eee08f83a88e1f 0x1202543c1d1150d 0x182c30784d1005a 0x2ef65b582390532))) (q (q (w 0x2e062f2864d1701 0xfc61f8834d14fd 0x2efe2ab87791439 0x21943a686c90bf9) (w 0x1fe43ca87971126 0x29443df47958fee 0x1f0e43087c294a3 0xb0a5e0c1ab02dd)) (q (w 0xbb25e1c3070402 0x1e2441d4bc580f2 0xfb421f4789894e 0x20ee12c83a487db) (w 0x1c0c5e3c63b0e51 0x2f2e07185189793 0x182a5e6c079031d 0x6e40c54bcf8c9a))))))) (q (q (q (q (q (q (w 0x1c0c5114bd182aa 0x2f5602b813497a7 0x146a5ebc11f074d 0x3345e04bd988da) (w 0x2f6e0e0812e9783 0x15322ddc5bb025d 0x218c3ee4bdd823e 0x20e641c84a697bf)) (q (w 0xea25f0c7071331 0x3d44934be38246 0x17fc425851897cb 0x2f9e39486c30d8a) (w 0xe2a5f4c64b0c15 0xeec1c24beb847a 0x221c3ef4bed846e 0x2fbe38287288fbf))) (q (q (w 0xafa5f8c2610749 0x22243d34bf385fe 0x13bc420c08f1082 0x1e5e3cb87e097eb) (w 0x149a5fbc1af02dd 0x27b25fcc5db098e 0x1b645fc4bfb96b6 0x40c4934bf98dd6)) (q (w 0x2ffe065816e97fb 0x1862600c7050e45 0x2a3c09a4c038bbe 0x301e51b882e980b) (w 0x1f12604c7a9011d 0x221c3df479b8f36 0x1f1657988648f7f 0xca404f48658bf6)))) (q (q (q (w 0x1c441ca4af38672 0x9645594c0b8222 0x2d3e5a785169567 0x2b6c3f04c0d8e9a) (w 0x2b6e36985168fc3 0x29b2607c5811439 0xd2c5d54a6d87e6 0x2fb637c8bec9823)) (q (w 0x17f2609c5810a2d 0x1b443a687c58f8a 0x1b742984c158d9a 0x38c09a45298a52) (w 0xe24379852c8a63 0xff41d64c178df6 0x2bee1f98afa9833 0x2b8260dc7411759))) (q (q (w 0x2b861d483a7061a 0xdca1cbc34b072d 0xdca60ec34d07d6 0xe9a60fc135151e) (w 0x2f7c2fe4c219542 0x2f7e2ef8639176a 0x308e0998a510885 0x307a612c35d0715)) (q (w 0x20fc2534c2781c6 0x30a61fb89c0907f 0x157a615c3bb0705 0x30b629785290a0a) (w 0xdcc617ca8d0a2d 0xa409f80629863 0x142c2da413f8162 0x2b9a619c54d0a9e))))) (q (q (q (q (w 0x17b437a4ae7876a 0x1a6c3134c358e26 0x10cc3b24c378e26 0x20a261cca2d0e2e) (w 0x7540c74829910a 0x1de43914c3b80de 0xd341f98376987b 0x5241d0829a86ef)) (q (w 0x27c1a181d500c2 0x18a261fc4330862 0x1b5c36d825f0d3a 0x310e15782089883) (w 0x311611182af05c9 0x2a5a623c66b0579 0x2d8c3a54c498d8e 0x312e1b986c10fee))) (q (q (w 0x31363bc8c490e4e 0x1a6c5d084f30d69 0x26c431d89bf0bca 0x19cc33c89c1137a) (w 0x1ca43a6876f0c66 0x145c36286cb0e4e 0x221c4308893109a 0x26d44d787f70ff6)) (q (w 0x38c62689bb1176 0x27a627c57b07f6 0x16b434f86bf0686 0x10ac3b387650b8e) (w 0x1dbc4e0873f0e2e 0x24c433986510e4e 0x266c6068983137a 0x1b4c1a5821f042e)))) (q (q (q (w 0xde453686c70d9a 0x22ec4dd8c4f06e6 0xfec0718c4d136a 0x1c5c59d4c4f8af6) (w 0x24b404f8ae90e7e 0x13ac455892f128e 0x1ad41a083450662 0x26745164b3b8d7e)) (q (w 0x182c4ca4c518e7e 0x314e37186d70e2e 0x109462ac8b9013d 0x1d8c3b3869f0836) (w 0x114a629cc5118a6 0x31661da8c578682 0x26b44cc894715d2 0x13cc2e38c5311c6))) (q (q (w 0x2cec27284f90b9e 0x1c9c394876f0c66 0x87c10b8c0d0ce6 0x1b34369834b0416) (w 0xdcc1bc8a6d0d8e 0x1afa59dc3fb0af6 0x16b44698c5396d2 0x316e27485c70b52)) (q (w 0x285462ec5e5186d 0x27d424689e50c76 0x18cc50989cd11a6 0x28b434d876298bf) (w 0x151c0248463091e 0x139427985cd0a96 0x18fc50f4c618e2a 0x1b64304894313d2)))))) (q (q (q (q (q (w 0x27c21287670dd2 0x154231fc7150c66 0x1a6c31f8049009a 0xd041a2833109d6) (w 0x1c5463086bf0d6a 0x11a462d863318be 0x17342a5463f8c66 0xd0438c810d0d7e)) (q (w 0x12544a38a230262 0x1ef44f686470c76 0x1ca431984fd0a36 0x285c3fa88910d8a) (w 0x2184426851709fe 0x316e2bd80e30ff6 0x316c2e385ab18a5 0x18fc50288e3142e))) (q (q (w 0x1dbc31986730cf2 0x13fc39387290e9a 0x145c27e86c50d96 0x2184449884d0a36) (w 0x2cec3fb87fb110e 0x18fe07183fb0af6 0x2cee39386c71895 0x30c636386c51861)) (q (w 0x164c5b484c90d7d 0x286a625c5af0b62 0xd0434d89410c7a 0x314e31986bf0d6a) (w 0x286c62fcbc913cd 0x132451687630d36 0x19cc38a8c4b18a6 0x1b2c27f874d1422)))) (q (q (q (w 0x213439485170c66 0x1fec44388611126 0x235c4e885130fee 0x15ec5c98a1d13f2) (w 0xd041da844c9897 0x264c4a0841518c3 0x29b41a58217134e 0x3134625837306f2)) (q (w 0x18fc2bd83fb1862 0x123231fc0e3189e 0x17941d5862d023e 0x16ca627c64d04c2) (w 0x47c08d87670ad2 0x1c5c1d283ab0dda 0x27c0e7844e98c7 0x10845d28c6304ba))) (q (q (w 0x12b42ca4c638782 0x75c62b45958b32 0x16661e085130b2a 0x27c632c33f08a9) (w 0xf042cc8423084a 0x16540eb89f911ae 0x192c54f45998a26 0x1c4c50c869b153f)) (q (w 0x1d341258a1b0cf2 0x1ffc44983930e1e 0x1fcc3fb889d110e 0xd4c39b83f10e0e) (w 0x106c21089a71326 0x286a3ffc3fb07fa 0x1acc34d8c531766 0x18f43944bb3862a))))) (q (q (q (q (w 0x16540eb844e98cf 0x16644a087ff0a26 0x132427d4c698af6 0x27e413f8c5318d7) (w 0x1c4c54f4c53862a 0x314c125824f1436 0x75c04984511766 0x1aea54fc5130b2a)) (q (w 0x2ece04f869f18d6 0x2a7c629cb6908a1 0x75c4fc88d70ce6 0x15ec3ff85130b2a) (w 0x30443fa88910fba 0x31a41db8993042e 0xf923fac5991282 0x2da4167815d053e))) (q (q (w 0x1cdc4d38451062a 0x27e446b874d0e5e 0x19e43fa8a18859f 0x16540eb83fb059e) (w 0x224c2bd87ff0a26 0x30443fb88870fd2 0x85c63483b71326 0x26ec47f85991282)) (q (w 0x1b043a542cf8c7e 0x1fdc4438893152e 0xfec6248a7f0b33 0x16641b847e98ef2) (w 0x18a22ccc7791892 0x164a3fac25f0d4a 0x12d42c947ff896e 0x13fc29c49f98956)))) (q (q (q (w 0x31263838a96953f 0x184e30986db0c19 0x31a63a586cb0a29 0x26f4635c21f0b31) (w 0xfec6354c6d87f6 0x31c6624899498df 0x250c46d89fd18c6 0x318e2bd87e918de)) (q (w 0x31b46318c6b1201 0x15ec167863f07f6 0x28b42b4876898c7 0x108c34f86850b26) (w 0x23e41a0809f1766 0x72c0eb88e71146 0x2ece4fc859503b6 0xed4635cc4911d9))) (q (q (w 0x10846354c6d88a6 0x31ae473834118da 0x31b627584e50d79 0x24b2637c3c11665) (w 0x31d62108c739892 0x113c3f483b718e5 0x2ecc6358c6f18ea 0x2ece289857b0fd2)) (q (w 0xa2455080f30291 0x10cc08d83ab074e 0xee41a1832f013e 0x1c0c54b42898e2e) (w 0x26d462789bf18d7 0x72627c3b91176 0x3cc07380611632 0x10c42198c3f013e)))))))) (q (q (q (q (q (q (q (w 0x194445d89b5189e 0xa2258cc7170772 0x2c641a1832f16be 0x260a144c8bb136a) (w 0x23c449882891892 0x1fa44fc8c631766 0x15ec2898595059e 0x18ec4df42898c7e)) (q (w 0x26bc2f389b11742 0xb3e31988bb136a 0x26f458cc6411361 0x161c25c8729059e) (w 0x26d44d782890b1e 0xb3e4c189110e0e 0x23925afc3c108a9 0x239634b84b90b0e))) (q (q (w 0x228c5168b1b0ed2 0x13cc2e38b5f11e6 0xd0427284f90b9e 0x1dac37087688b9f) (w 0x1af426a88e48ed3 0x23b43838a330d7e 0x173c1a088f311f2 0x1dae03080bc8b9f)) (q (w 0xd042e781e516bd 0x173e144863f059e 0x27c51684310ecd 0x166c2ec84f909e6) (w 0x211444e884f0a6e 0x46c4dc84ff0a2e 0x54406b810d023e 0x26d44d7871702a6)))) (q (q (q (w 0x10cc04f48459176 0x45c57e484f8862 0x2a8442783a7074a 0xee438b806100be) (w 0x27c08d83a691cb 0x1da43b3869f0dda 0xa4a57ec717109e 0xbc01881490742)) (q (w 0x1a5c25c858700fe 0x135c51687670ec6 0x171457e83430ed6 0x1c5c2bd88450b9a) (w 0x26d445d88e50772 0x78c57e407f935e 0xee4162807f0b92 0xea203fc8bb136a))) (q (q (w 0x47c130854b0de6 0x26e44df85570b52 0x1c5c03f87050e06 0x108462b407f8772) (w 0x1fe1dc807f03ca 0x114c2e2c33f15b1 0x113a2e6c5c90b5a 0x1bb41d2825d14ee)) (q (w 0x10841da85cd0ece 0x1fc47888a311f2 0xa2431f85cf0e2e 0x17242d68c5280ff) (w 0x11422e6c8f91146 0x1a7c3048a770d62 0x224c3a686791202 0x13541f887f7110e))))) (q (q (q (q (w 0x1cfc51688ef099e 0x1d9c37486d90e5e 0x23e421085cd0ed2 0x23cc47888e71146) (w 0xa2431f83fb0af6 0x113a2e6c71700fe 0x173e0f283b70842 0x26fc3b5cbc91361)) (q (w 0x26f430488458c96 0x221c449874d0cf2 0x133c26a83f10fee 0x1cbc39f8a2d1336) (w 0xfec2bd86e90db2 0x1fc49889b5135e 0x12e42c7891091cb 0x15a44da89af0d2e))) (q (q (w 0x239438b87670eca 0x239614485cd0b9e 0x18f435a869b137d 0x29644df48f98c66) (w 0x211435a4ad98d36 0x26f427c88f915b2 0x224c3a686730cf2 0x1cdc1f887f7110e)) (q (w 0x2394215884f1336 0x22ec4da83fb0af6 0xa242e685cf1262 0x191c4d843f180fe) (w 0xfc416745cd8e52 0x22ac32388c6859f 0x21162d687688b9f 0x173c5b488e59636)))) (q (q (q (w 0x23e631986bd068a 0x23e449d864713c1 0x173c58d876891f3 0x23e427284f90b8e) (w 0x2a16542893691f3 0x2a143238bc91289 0x23e647c869b150b 0x241a56cc64711e9)) (q (w 0x265a57ec9351532 0x2f245d9c7290e0e 0x30fc5dc8988987f 0x313e3758762987f) (w 0x2da2629c34b14fd 0x2da435d4c6382ba 0x30fa639c5c70b5a 0x13cc5d04c3f91f2))) (q (q (w 0x12c23184e7171e 0x192c2f28629186e 0x18ba63bc69b0e26 0x250a63cc04b009a) (w 0xdc263dc21f042e 0x265433c8c150f2a 0x30fc63b8c7b1772 0x1fc1fd88f90af6)) (q (w 0x1fe14482cf07e2 0x27a144c6470e51 0x2f4a167c41f083a 0x2a841d443f18e02) (w 0x75c0f285948f2b 0x2f4e08b814891f3 0x2efc1db811f0299 0x30c450b899901ae)))))) (q (q (q (q (q (w 0x28740f287050e0e 0xfec144876f0ef2 0x2efc6378946977f 0x287448289ed03ca) (w 0x2efe2bd87790ede 0x289408f805f0f29 0x1c141f88a1704c2 0x1e5647189dd0dfe)) (q (w 0xe9c1d2811b162d 0x305631d8722962f 0x2c5c38d8c3f9446 0x18402f8aa1059e) (w 0x1e5447189dd140a 0x289461f4aa18682 0x251c1a087951542 0x2cd44cc8b55076e))) (q (q (w 0x1e565df890513da 0x1e52550c4ff1819 0x2e4c4e047959726 0x1fc31f8795177f) (w 0x8cc2f2860c80ff 0x5ec58983e68c1b 0x1d0425c463f80ea 0x2ed43f083748f2b)) (q (w 0x27c1948450981b 0x190c3944c3f9636 0x17d43a64c7b8e0e 0x1ca428b851b0d96) (w 0x221c4308893109a 0x1c1c1b987f70ff6 0x1a0435d4c7d8696 0x1af2640c69718ff)))) (q (q (q (w 0x2a644874c838d36 0x106c228499d933a 0x135c0378596990b 0x1cc43ab4597817a) (w 0x322634486ba990f 0x2642645c06f0309 0x164a646c7050e0e 0xf8a258c4a90962)) (q (w 0x2c4a647c56d0ade 0x15bc647818500ea 0x324e59582e89923 0x32442c984d7030a) (w 0x325625889f90b2a 0x2bea64bcc8d0e4d 0x13542c94b6396c6 0x16546488c951933))) (q (q (w 0xcec2284c9593f2 0x2f863808be09937 0x1bb41ef4c9d8e4e 0x27c15583e587ca) (w 0x12c464a81750396 0x1a6c5b94c958b2a 0x327e33982ec96e7 0x32864a58c4912bd)) (q (w 0x1eb2651c3c308a9 0x1cc43a547ad90fa 0x1524372854e994b 0x153e35087648a93) (w 0x329e04a80930871 0x32a634382330c25 0x1f2a655c7191549 0x26ea3d3c7a71112))))) (q (q (q (q (w 0x24da3e5c9831892 0x21f43f74cad8c82 0x1e9e3d3808e8fdf 0x21f61e0833308a9) (w 0x23e443e8b551259 0x1a6c35b487d8a26 0x24b43398ac7195f 0x1cb45aa87470c66)) (q (w 0x32c64268861112e 0x23b2659c6870c25 0x32c460980e310fa 0x1b043e5807f0af6) (w 0x264c4c48be10d8a 0x1c9c3838703132e 0x32c6144894090fb 0x1c1c47c84550782))) (q (q (w 0x5fc64a4cb58676 0x106c64ac45103b6 0x312c53645958b2a 0x38c2ca89a707e6) (w 0x1c1c19d8cb511fe 0x279c46b8993143a 0x1f2c43e87790ede 0x92c14d45958a26)) (q (w 0xda462387648f97 0x5741f283e30dce 0x1cfc20d833116d2 0x1fc2ca8ca090fb) (w 0x312e34082ea8b2b 0x1aea650cb351305 0x18fc1744cb58ce6 0x18fe54c82b30e82)))) (q (q (q (w 0x17ac5d04cb78d02 0x2f244cc8633132e 0x22dc4c38b930e5a 0x163c54c8989131a) (w 0x2cd4486898d130e 0xfcc59d4ba18b2a 0x19446514cb981c6 0x1a5c3408a349947)) (q (w 0x2b1c1448930946b 0x26d44d78a99146a 0x26c44e089110e0e 0x1dbc2ca807f1306) (w 0x32dc54c4cbb9742 0x28a420d88e313ba 0x106c3b44cb78676 0x32dc27584e9140a))) (q (q (w 0x2bf463d89d4996f 0x32f634086871532 0x32fe3838289128d 0x13e40378c8114d5) (w 0x32f465f8b1b0846 0x31f265eccb71452 0x275447983f301c6 0x1a043438a99133a)) (q (w 0x1bc5354cbf8af6 0x2a644ee8b1b0846 0x171c65186be9983 0xdcc63e8c5b1442) (w 0x24144d680e307e6 0x316e1a5857b06de 0x2c6c63ec4f91901 0x77c65f8cc118b6))))))) (q (q (q (q (q (q (w 0x32dc65e83c11452 0x2a6262dc1df08aa 0x316c46188e3146a 0x2c6a51ac33b0e0e) (w 0xcec6408a2909f2 0x22dc4cc8c5b9532 0x316c4f64ca3930e 0x328c51a88c7138a)) (q (w 0xcec5198c6c946b 0x28d651a898d0e0e 0x246a62dc2030de9 0x2e843b78cbb146a) (w 0x21f46424a358b2a 0x2e865c9896490fb 0x2584651c6410e51 0x1aea65bc9550cfe))) (q (q (w 0x2c6c65dc34509f2 0x32dc639cc730ed2 0x253c5c989650d2e 0x2a644a58707115e) (w 0x1fc51a895912a6 0x1fc51a89090b2a 0x132401585968b2b 0x5842c982ed003a)) (q (w 0x1bc1578ba902ea 0xf841f18c8f067a 0xd8c39f842b1692 0x32ca2cbc4b113f2) (w 0x17e428a89bd08d2 0x1cb4362820b0c66 0xfcc1a68a970b32 0x2bec44988871092)))) (q (q (q (w 0x165c4cd85f98ef2 0x22ec28985950af6 0x2a5c4dd45979376 0x165e2cb89c10e02) (w 0xdd2424c2af0039 0x1c9c36386c5185e 0x144c20a8c94946b 0x38c51a4c958676)) (q (w 0x2f14451820b196f 0xe8c3bc833b076e 0x3254024804b11ae 0x1054647859309aa) (w 0x32562bd851306c6 0xbb4172856f1751 0x166406b820b030a 0x28744d683f3189a))) (q (q (w 0x76c393806f0e02 0x27e42bd8421059e 0x31322ccc5130962 0x241465ec3f301c6) (w 0x1aea65fca1d135a 0x28b4661c4c909aa 0x27c38b869f0eca 0x23e40ed81cb197e)) (q (w 0x12c44fc857b08a2 0x16645c684b18a26 0x108450e4599992a 0x16643bc876f0962) (w 0x12c62ca8597192a 0x237c319869b0c5d 0x1bfc38188e30e5a 0x235c3bc87271726))))) (q (q (q (q (w 0x12c22ccc04b009a 0x12c62cb85990676 0x165e473821b1201 0xb9a2cccc7d109d) (w 0xf2c1b8829f0416 0x227441388090ffa 0xfcc57d888d1132 0x18fc4cd834d0e6e)) (q (w 0x22ec4da89af0af6 0x1a042cc89c10ede 0x26d44d78a991176 0x27e6258859507fa) (w 0x46c0db85c70d75 0x5ec156866b013e 0xbb417381d900de 0xdc4071820b11e2))) (q (q (w 0x266c1f9834d14da 0x2a6434088bb0c7e 0x1d920ecc9b5135e 0x1c5c51682ad8d2e) (w 0x26bc3b78c7d9382 0x2d8c3fb4c95936a 0x15ec31f81d91336 0x26bc54c86811176)) (q (w 0x163c2ca8c95136a 0x12c44da89af1532 0xacc1f041d993f2 0x2efa31fc3630e82) (w 0x22ec4da8595109e 0x31f20ecc1d9067a 0x2a640ec858f1726 0x165425889b5135e)))) (q (q (q (w 0x27e61da845483b3 0x13e435d866b05d1 0xb3c3408b6380de 0x10544d088b9133a) (w 0x165c34382e6933b 0xdc414f80e30416 0x20243fe83cb14da 0x223444c889d104e)) (q (w 0x1ff61f98737069a 0x10546608b63059d 0x19cc502842111c6 0x1ff457d874d0ede) (w 0xff42bd8455076e 0x1cdc0ef89f90842 0x1ff6514899d07e6 0xe8a4cec9a118a9))) (q (q (w 0x27c1b180490096 0x47c2a449f9933a 0x76419d87fc96c7 0x1d2a0ecc5950962) (w 0x1bb41d244b1969e 0x238c38b83ac8ffb 0xba25a7c0490096 0xdca26bc4d509ae)) (q (w 0x15a43b34adb95b6 0x1bb43b34c558ada 0x1c7409283a698fb 0x7660ec891a9983) (w 0x1f940ac8007054d 0x23c3d4888b0f8e 0x196417c819d0aca 0x2d741e68755190e)))))) (q (q (q (q (q (w 0x223444e88091136 0x1c041a683f315f6 0x253405087310ede 0x108420a82cf12ca) (w 0x22bc4ab88ad07fa 0xedc227400792b2 0x15ec003851311f2 0x164c2678610854f)) (q (w 0x323c37486d91752 0x25841b18bad07ca 0xfcc105821b129a 0x257c3bc8c4d196e) (w 0xed40ef81751252 0x254c289844d08a2 0xa9c47480e312b2 0x1cb217cc57b000e))) (q (q (w 0x135430987a98c66 0x82c2898593099e 0x23a465b821b12c2 0x318c60d47c78af6) (w 0xd8c64787c71532 0x254c59d83f3129a 0x23a40718959115e 0xbe42bd8007054e)) (q (w 0x2da434b8c388f8f 0x257c4b2858f1532 0x22bc4a987790ede 0x72c4fc47e592b2) (w 0xed419f832d089e 0x2cec3e383f31252 0x23a407182f90fca 0x15ec0038959054e)))) (q (q (q (w 0x16540ec894f1212 0xf5c172400780fe 0x222c43c407f8316 0x7662538691106e) (w 0x13e42ed81430179 0x1ada0a1c06f1876 0x26fc4de869b0d0e 0x1ca43198bc90c82)) (q (w 0x32843b789c11362 0x822153c9830e0e 0x173449842b18562 0x1c1c16282a7158e) (w 0x143c06a42a79306 0x12e40ae80e7022a 0xacc589809f003a 0x2f1403a82ab055e))) (q (q (w 0xf8208ac2ed05ce 0x1bc08a42f98e82 0x2ce41f2411585da 0x1a2434084b902ca) (w 0x62c59582e48b2b 0xf840b287948f8f 0xb7c3cacb1307ca 0x3cc42442df80ea)) (q (w 0x1bc61d82e901ce 0x20de649818a8fcb 0x1e403a82db0f29 0x45608a87e5106e) (w 0x45241bc2af07c1 0xcac04f41158b2a 0x1d43ca4595867a 0x1da23cac07905b2))))) (q (q (q (q (w 0x21262d685d70d66 0x226e2d4855d0bb5 0x2c4c0b0874307c5 0xacc03a801d0972) (w 0xb9c5e282ed055e 0xa426580bc91f3 0x584332810b0972 0x63c0c582e502ca)) (q (w 0x1e416f47c78f8e 0x2a660ae859485bf 0xcac5154b138316 0x1a045934b2b9376) (w 0x1bc3f2818b0d12 0x4542138429013e 0x26d44d780071222 0x2a5a08ac2a71176))) (q (q (w 0x1cfc4e087e58e02 0x26d45a881d51692 0xa9c48883631176 0x16042fc4115822a) (w 0x1d8464484b88bf3 0x10d42cc8a610b4a 0x166604a809309f2 0x213c593cb8d1381)) (q (w 0x26d44d780070b32 0x17e44dd82a71176 0xeb259cc1151336 0x1bcc3758af795ee) (w 0x155c2d48acf0a92 0x27044dc89bf023e 0x1bfc38087050e06 0x222443b867c9753)))) (q (q (q (w 0x1c9a33ec4a7106a 0xa9c59c88359752 0x4544cd85f91376 0x17e45a8891090ef) (w 0x4544cd88771113 0x16662cc884e90ef 0x28b425c85a50ecd 0x26ec4da89af192a)) (q (w 0x1dbc4e087170ef2 0x4f40a38c20945b 0x1cc05e405b80b6 0x16b434f809f00b6) (w 0x1a242eb85db0d76 0x26bc2cc8a2d09e6 0x1de44dd88bb136a 0x16e3b789c10e2e))) (q (q (w 0x1a7c51684f31911 0x16c0f18a87109e 0x1de43b789bb1382 0x26d4003811510ee) (w 0x42a02dc2a71176 0x63c0c5803502c2 0x456037807f0217 0x4f62138429013e)) (q (w 0x26ec38085991381 0x4f44cd85f90e4e 0x26bc003851306de 0x16c15388bb136a) (w 0x23e416f87c6827b 0x12e40b283de828f 0x51c085807905b6 0xe9a085c3630c7e))))))))) (q (q (q (q (q (q (q (q (w 0xf1c36f81478246 0x18342f2860916ee 0x11a42fa89bd0c26 0x21343a48bcb0ce6) (w 0x21844dc89bf1126 0x1b143828703110e 0x1fdc3fd86330dfe 0xfcc536872d0e4e)) (q (w 0x4f4085899b0e6e 0x1c289836f1222 0xa9c45d89b5135e 0x42e02d88f101c6) (w 0x175a09ec42b0b31 0x4f451684f31136 0x1de43b789bb1382 0x26bc00385130216))) (q (q (w 0x16c15388bb136a 0xa9c2158b268217 0x77442789c0827b 0x17e439389bb0e02) (w 0x22ec4da813d1336 0x4f6488810b054e 0x134401d80b11691 0x5840b884b9003a)) (q (w 0x270439f83e302ca 0xb7c17282af171a 0x26bc65b820b11f2 0xd8c08588bb136a) (w 0x23c4488813d0c7e 0xba202dc2a700b6 0x12e40b982df8d12 0x2d24155874307be)))) (q (q (q (w 0x16044dd81dd1456 0x26bc1b1863f00b6 0x42c15388bb136a 0x18a202dc13d1222) (w 0x1a943b683df8dd2 0x26e44df85a904ce 0x1c0c3198a2b1382 0x26ec37f87010e0a)) (q (w 0x266c2fc87270e5a 0x26d4488813d00b6 0x16e08582a71176 0x26d442781dd1221) (w 0x28ac488413d9176 0x1a2427986bb0d3e 0x26ec4e0813d145a 0x42c02d87790ede))) (q (q (w 0x16e15388bb136a 0x26d45df84330b29 0x42e02d82a71176 0xe9209ec5e90411) (w 0xc9c18086e1078e 0xc9e1b1809f1692 0x22ec02d87951625 0x26bc08589b5000e)) (q (w 0x62c065818e8b33 0x26f430982e116ee 0x146433984690bea 0x2184449884d0e92) (w 0x1fdc3fd86c5110e 0x1cb41b987270c66 0x26ec41a88f101c6 0x22ec4d780070bf2))))) (q (q (q (q (w 0xd34085805b054e 0x16644cd83f30e6e 0x4e41d6410b9222 0x109c18086e1074a) (w 0x266c04f83631692 0x22ec4da88890392 0x16c08580b7054e 0xb8605b8ae28273)) (q (w 0x2b841d68287078d 0x2d2419386e1034a 0xa1e17080b706c6 0xa1c4cd85f91655) (w 0x22ec4da836f0272 0x2444085805b054e 0x6941e38ae08217 0x1bb435985d7150e))) (q (q (w 0x213c2d687670ed2 0xcf419585950e2e 0x1dbc4dd8ac71382 0xa9c02d810b0ef2) (w 0x1c1b789b51176 0x160451a405b858a 0x2ddc3218a188217 0x264c4e88941161a)) (q (w 0x82c5af810b0286 0x30ec03f80d701ce 0x26a203fcae900de 0x313410d83f30d0e) (w 0x4e62c0810b18ea 0x1fcc0a1c89d1011 0xfcc5368287879a 0x264c4d3834b0e6e)))) (q (q (q (w 0x11540a285d4854f 0x29ac5af8139054e 0x5540b784b70aea 0x10e40c580d701ce) (w 0x254049806f1876 0x1c9203fc07f07fa 0x209c40741398c86 0x1fc58d8c9c828b)) (q (w 0x267a03fc00700b6 0x166c3b642a796aa 0xcae3218b0c864f 0x1fe02d807f08a1) (w 0x16c03f83b708a9 0x10845c98a0480ff 0x2cd44c683b70896 0xb9a03fc05b00fe))) (q (q (w 0x45457444278ce6 0x10e602e8292822b 0x144c1b7811508a1 0x45603f805b000e) (w 0x62a2ccc7830011 0x2c6c1e6806f02aa 0x2274228880907fa 0x2e4c53689990fe6)) (q (w 0xd3439b83f30bf3 0x2cd4476898101c6 0x1fc02d8007022a 0x45459a898c822b) (w 0x16c20a8450822b 0x303c65f46b3822a 0x1e0c21084508f07 0x1fc02d87270e02)))))) (q (q (q (q (q (w 0x2ffa03fc6b3022a 0x29840c5818f0aea 0x114420f82cf00de 0x16c00386b300fe) (w 0x1cfc3b6407f822a 0x1ba431346b38e2e 0x18cc210876d1402 0x1cb450286ff0e06)) (q (w 0x13a42738b930e4e 0x16c08a807f09d6 0x1fe3d6808e80b7 0x45627f81110a6d) (w 0x175202dc05b1235 0x108422947838b52 0x26ac31d899e8f2b 0x1f1e0248aa28f5b))) (q (q (w 0x4fa3fbc179174d 0xc2c623413f808e 0x123e231848e9013 0x1232353c4eb0d4d) (w 0x13a42d9448d88c6 0x16de27485b68b67 0x294a2f8c4670be1 0x1184241480f88ce)) (q (w 0x11fe230847e8907 0x16d2288c4650a21 0x12c13745b589d2 0x9a6025826884df) (w 0x9b2135c04b04d5 0xc1c53c426d8096 0x4ae024812a906b 0x4a2093c049024d)))) (q (q (q (w 0x139427d41298092 0x18e023806289f7 0x1202032c04700c9 0x1bec554448188c2) (w 0xc162758304909b 0x3102359c42b0d65 0x1be453a48778c9e 0x44e02081129113)) (q (w 0x1222278c4dd09e1 0x1142454489808a 0x16601f80588917 0x1a422d0c4e10b41) (w 0x116423a469189c6 0x13be26e84ee88eb 0x94a12ac04304a9 0x190451340438086))) (q (q (w 0x1a4e271869284a7 0x2cf244dc3b515b9 0x18d45b348f986c6 0x1836326860c944f) (w 0x2bf23fac7130fe9 0xcec6424a2d9276 0x294e2c58bf8946b 0x7623cec03f0f39)) (q (w 0xd8c5a441d989c6 0x29e60088bbc94eb 0x21f2543c3b9162d 0x12d4648487d946a) (w 0x263c580089547 0x23a3c5c7ab011d 0x1ec4063408f8f5e 0x1eae3e881f6818f))))) (q (q (q (q (w 0x129a0fbc7cf03ed 0x215c2b344a7907a 0x197643a865c8acf 0x7da36ac8830da9) (w 0x227432e41f7913a 0x1ebe44088308cbb 0x214a3d8c8611065 0x21842b347cf90c2)) (q (w 0x1f46448880a8acf 0x1eaa063c891018d 0x209c3f547ab910e 0x1f8e41387e28fd7) (w 0x16623d1c88b0f45 0x222c59f45999116 0x209e442882a9017 0x1f523dac8850f69))) (q (q (w 0x221443847d5910a 0x2642d80089057 0x129a047c85b011d 0x206c3d244a790b6) (w 0x1f6640d87d88f4b 0x7240cc81b1031 0x118400e446788ce 0x12ae255801c88c3)) (q (w 0x72232c4650039 0x118c00e445788ae 0x12d625a801c88c7 0x7240dc8bf0039) (w 0x271400e4831938e 0x20f64a9801c9067 0x72429c9350039 0x275400e485793ba)))) (q (q (q (w 0x218648a801c90b7 0x72438c9d90039 0x25b400e4875939a 0x220e4d7801c9103) (w 0x72442c9870039 0x274400e488791e6 0x6600c84b8803b 0x12e2008c0110971)) (q (w 0x230c25c401b8036 0x122622d84888973 0x1222245c45b0915 0x137c245448989be) (w 0x123e273848e8917 0x20d2246c4e70919 0x230422b48358096 0x118e026846288af))) (q (q (w 0x20c240dc03d1035 0x232c25c48319192 0x20ce46388328973 0x214a41ec8af1079) (w 0x238c42b48539156 0x216e46d885a90af 0x21c2430c8a710c1 0x234c43a487191be)) (q (w 0x222e46789c890eb 0x220a440c8b31101 0x22dc44248839176 0x221e4518886910b) (w 0x45200ec8d70039 0x108c52141158e22 0x6c00882469123 0xba417286810d0e))))))) (q (q (q (q (q (q (w 0x2276230852e848f 0x44453c0191115 0x22fe4f882af0566 0x18ba460c1670969) (w 0xf9a315c62b0dc6 0x1d0c25a88c106d6 0x230e1a583928c5f 0x232636f86f30a5d)) (q (w 0x232e36c86eb0a59 0x18bc467c36907cd 0xf92317c56f0e86 0x23ce574809f02ba) (w 0x2bd248ac6f70c21 0xce447949358dce 0x1cfc56a43298652 0x25b602e80bc92a7))) (q (q (w 0x10ac4c3c73f07c1 0x10a41f249af86c6 0x23041f149c582ba 0x99442b49c78e86) (w 0x14ba4e4c70107e2 0x1e124e6c4d509a2 0x2eb21a7c34f06a2 0x12d24e8c1650e86)) (q (w 0x2c024eac36b06d2 0x1bd24ecc3630856 0x123a4eec6f70bce 0x290e2a4854b0e32) (w 0x6a554c7430af1 0x1e1a563c2af05f2 0x19c222bc4571062 0x1afa56ac6a10bd6)))) (q (q (q (w 0x13e42ed4add89f2 0x1b64375852a95c7 0x2bf603782e495eb 0x2a7637f8a9d1919) (w 0x2c0650c86431281 0x1202385c70b0725 0x2c4e307860b09a2 0x2af2453c01b114d)) (q (w 0xfb258bc01b0032 0x6c41e43ed8636 0x3b40b74b278032 0xe1a595c18f0316) (w 0x63a59cc36101da 0x1ebc3e04b3d81fe 0xd7c11483848f5f 0x2cfe07183728f83))) (q (q (w 0x6c00c80111105 0x6400888809693 0x140c28b4b778036 0x2c9e0088b268a07) (w 0x1bd258bc011162d 0x16ec28b4ba783fe 0x2ebc3e18799022a 0x44427f87f30ff6)) (q (w 0x2ea623685fe8b77 0x1eea5d6c30d04d5 0x644424bbd975e 0x2efe4c6801b0022) (w 0x4c25fcc1c11241 0x8642fe4bff821a 0x25ce4b98b76981f 0x17fc5bbc863105d))))) (q (q (q (q (w 0xfac587449b8936 0xfc0984b0f983a 0x26d45a44c1d8082 0x308608683ac9693) (w 0x1154227841f15e5 0xdd43698bca9873 0x21a44338a950f32 0x444534c418bfe)) (q (w 0x311e40f843e914f 0x214a626c41f16d1 0x24ec008801b0032 0x1464239859898c7) (w 0x138c270875288e7 0x31d63d381c68ea7 0x65e0ca81970ead 0x10fa587c27b161d))) (q (q (w 0x110218cc3190802 0x1462642c1bb0806 0x562647c45d08b2 0x31408987b3159a) (w 0x145c25f85188f67 0x13842e04acd9016 0x119c37a45c189ba 0x20a423a4c9188ca)) (q (w 0xe0c1ad83c49927 0x190c3964c958716 0xd6c1d78386996f 0x10401f8132997f) (w 0x331e20283ec998b 0x332607680ff110d 0x332e1148bc50035 0x333602981bf0269)))) (q (q (q (w 0x333e1ad83af0709 0x2cfa668c70712cd 0x191c4f44cd3869a 0x335e3968cd58c86) (w 0x175a5b0c70516c1 0xc741414cd989e6 0x3376380872499b7 0x278a453c9f1114d)) (q (w 0x337e39689f18c8e 0x1da2670c40f0729 0x338e2d48a61109e 0x175a308c5e90c21) (w 0xebc2274ce58b52 0x21245b44ce78842 0x3134227484988a2 0x1bd2626c3af08aa))) (q (q (w 0x254455a4ce98a16 0x26224a8c957115a 0x116428a49578e0e 0xd84442445d88ba) (w 0x137427085bc99d7 0x3b407f801c99db 0x108459b4cef9242 0xc840df8442966f)) (q (w 0x1be411e8c9499e3 0x33d6280851499e7 0x23e04787f10649 0xc961f783f312d5) (w 0x18a2107c20f0b31 0x1fc638d85ed04ca 0x338a67bc33b00b5 0x244c55a4cf98d36)))))) (q (q (q (q (q (w 0x178c3c24913914a 0x1cec3b145e39072 0x43c6704cfb8d2e 0x6441e64ce186a6) (w 0x3fc076888a8323 0x100c0c8844099fb 0x34061e2838299ff 0x26c2681c3391501)) (q (w 0x12f42774d0587de 0x7042c085c30a2a 0x341e2f2888889df 0x342649280ed10e1) (w 0x32cc2f285e9006e 0x27a411e8cf31112 0x190c323863d0c66 0x13bc662884099e7))) (q (q (w 0x26c46788c850382 0x284c67c899489df 0x236c50f8b011442 0x1c1c382870113fa) (w 0x257467c894a9083 0x22bc4ac895f12c6 0x19c15282d091b7 0x27cc4688b2b156a)) (q (w 0x279c2d485ad1396 0x1a6c3b287690e7a 0xc6c1f683fd150a 0xc6431e864711b6) (w 0x27b44d88cf1190a 0x1bfc38087050e0e 0x20943f587271236 0x341439b87491132)))) (q (q (q (w 0xc041a342d18c8e 0x18a435a86b709f2 0xd1e38985e50d36 0x21044f689e7150a) (w 0xb4433987270e02 0x18f42c0857f0b06 0xb4631986430c8e 0x20943238ced09dd)) (q (w 0x225c42f88990f36 0x5541e683d105ee 0x145c06b891b0312 0x1c9c3638b4d0d8a) (w 0x1d2c44681431126 0xc6c4d843ed8e6e 0x1ba45968a1489df 0xb543398609068e))) (q (q (w 0x279c64a820b09de 0xfb442088db0df2 0x1c1444c87eb0c66 0x19c28a84690e0e) (w 0x5541e683fd031e 0x145c06b891b0312 0x1c9c3638b4d0d8a 0x1d2c44681431126)) (q (w 0x190c323863d1a0a 0xb445c989ed0e6e 0x23d4396864719e6 0x1c9a033c72d0c8e) (w 0xb5667382d192ae 0x27b21a3c8410e4d 0xb5439383ed8e02 0x278c39680670c8e))))) (q (q (q (q (w 0x2792033c72d0c8e 0x30dc63c84e719c6 0x279c54285e50d36 0x18cc37f870512ae) (w 0x32f216ac72707da 0xd1a277c96f0b02 0x18f432384ef05aa 0x278c32388f50c86)) (q (w 0x267c396864700ce 0x1e2a033c72d0c8e 0x299a16ac40f081a 0x3b41c543478b02) (w 0x245c07f8832881f 0x243407f888489df 0x249407f8d088a2f 0x8f4120883c9083))) (q (q (w 0xe1c1c1836106be 0x255e3e7880491b7 0x32ca533c53d0ed1 0x19e46074c79847a) (w 0x321619d8454981f 0x299a65eca6f06e1 0x1d22673cc5d0d36 0x303c33c8a4d112a)) (q (w 0x1a8e3518764912b 0xab2557caaf0e9d 0x16a454942ad8e2e 0xcf427b8c8899db) (w 0xd941b384609913 0xd6c1d983a899e7 0xe9c1338b8699f3 0x2e1e1db82cf074a)))) (q (q (q (w 0x341646584cf15e9 0x34262c285a50ba9 0x176a685c20304d1 0x120a686c58b09e6) (w 0x3102687c52b006e 0x209c41c4c418436 0x2c541ba44898912 0x310436886cf162b)) (q (w 0x8bc5d146cf8436 0x2df61a18b7c9883 0x452688c2010579 0xf8a4abcc0b12ae) (w 0x20da689c36b02c2 0x8c58a483786d2 0x9c5e540218042 0x1ef451b8a4906ea))) (q (q (w 0x8606f8021026a 0x309a013c3071a21 0xfbc4b44b158382 0x1cdc4c04c2787ee) (w 0x345623e84609a23 0x14aa68bc2371855 0x17943164d198de6 0xd841af8d149a37)) (q (w 0x2aca68ac389182e 0x4ba68ec35f0762 0x183a68fc537177a 0x38c3674d21806a) (w 0x17ec42585148d9f 0x31960ed8c649097 0x1202538c34b14e1 0xb40a74d238072)))))))) (q (q (q (q (q (q (q (w 0x1bd207dc0fb0a5a 0x14142934d258bd6 0x34a6435882c9a4f 0x145229ac4ff0a69) (w 0x348c3044aad955a 0x1bcc0da8cc09a47 0x30ce2a4854d1866 0x18c2695caf30899)) (q (w 0x2dc6389869b16e2 0xd9438d82650759 0x34be1fc843e9a5b 0xb0a63ecc7d074d) (w 0xb0e17682e50cca 0xa62698c23100ea 0xa62699c02d0072 0x1d2a69ac029006a))) (q (q (w 0x11b4367488f911e 0x2cfc3658c2e8d9f 0x1b2e0718b4b0e96 0x224c54a8b4d15b5) (w 0x1b2e07186cb1132 0x76c0e582cf1a55 0x6940d48c7c95b7 0x31f606f834e985f)) (q (w 0x21b4695ca490a29 0x13142be883890db 0x126269bc74b0e92 0x16625bbc5fb16ee) (w 0x2ac269cc0db01c2 0x8445234ab18206 0xc3413442118cea 0x16fe2c085be9a77)))) (q (q (q (w 0x82c3074d3d8382 0x8fc26384809a7f 0x1a1c304860b0d7e 0x2a4459f4d418676) (w 0x2a46088834b01c6 0x16043be8af91825 0x102a57cca631492 0x1df4221440b8ee2)) (q (w 0x19dc3a44d438382 0xcdc35b4d458e66 0x2da435888e49a8f 0x1eb452c46b1868a) (w 0x28cc5c748e58c2a 0x31444d284f30e0a 0x22e43b487650b52 0x3146389869b1342))) (q (q (w 0x13e45c786331771 0x31442108b1b1302 0x268445c88e51356 0x1dec4cd8779134e) (w 0x1da245cc76f135a 0x29dc34f86bb0b96 0x13e42d6809e91cb 0x2962628c6bb0ed2)) (q (w 0x18cc5f74d498c7a 0x1c0c31e87249a97 0x1d8c0da87649a9b 0x31726a7c69b0e26) (w 0x30bc1824c5d8c96 0x108438b844f089a 0x2d7e0eb8b5e860b 0x1eb43208c771351))))) (q (q (q (q (w 0x269c4cd89ad133e 0x1c9c3bc877b0ede 0x30be0e5809e8f5b 0x24ba6a8c3371789) (w 0x18a44cf82610c8e 0x19044cf4d538c66 0x1a6c6a985e51352 0x1c044d58981135a)) (q (w 0x1eb437f87030e0e 0x1a542f586288f5b 0xd041dd82949aab 0x30be0ed8c2e9aaf) (w 0x1cb2683c64b1a0d 0x43460c4d598ef6 0x1c542a34c198882 0x1f563ea878a9ab7))) (q (q (w 0x35c2348aeb06f1 0x53a575c52b0a4e 0x1c9a6aec153034a 0x28dc1b98d5f8d8e) (w 0xee45824d61903e 0x1a942118764960b 0x359634b8aec9ac7 0x358a5c3c71b170d)) (q (w 0x15545554d638e26 0xeaa6b3c11f0e3a 0xcb4167809f0236 0x178a1d5c3c1067e) (w 0x2f1427d45e18bc2 0x1134228829103b6 0x1ccc33a87488523 0x1adc14886ba8bc7)))) (q (q (q (w 0xcec2288c2f0d3e 0x2a0e37d8a828523 0x1da26b4c4210899 0x32ec58d84511762) (w 0x32425d8c67f0d2e 0x6400884b906da 0x252c10b892c86db 0x6400881069977)) (q (w 0xdb600d836c820f 0x15442a38557024d 0x118c43a85a90e2a 0x12e400c801b08ca) (w 0xd841de8ac89ad7 0x1be41168ad29593 0x1c54627855095a7 0x313e27384e909d6))) (q (q (w 0x33a639e871519d1 0x35b6184830d0411 0x2eaa5cac1a31729 0x35be1a68737050e) (w 0x16f21d1cae50745 0x1b343a64aad955a 0x2b9651b8a6306e2 0x18b26b8c35d07c5)) (q (w 0x179411c822708c6 0x2f8e1b38be29ae7 0x35d614a80b30531 0x118a367c6450d9d) (w 0x16043a54d7786ca 0x53401481509af3 0x169439e87669af7 0x35fe0d581289afb)))))) (q (q (q (q (q (w 0x1de0798077030d 0xf2c0f882ef0f0d 0x1d8a0e1c1c3087a 0x220a0f8c4eb09d2) (w 0x1a7c3b242ef86c2 0xc2415e443d8846 0x149c07884608f0f 0x30bc2254d818a56)) (q (w 0x216c07689229b07 0x361e404876c9b0b 0x215a56bc35f15ad 0xa726c4c225046a) (w 0x306c15e4d8b8472 0xcfc04f88f30356 0x97412c8d830666 0xd8c20a83a7074a))) (q (q (w 0x306e0668d7e8357 0x35fe1f983f51291 0xe9a6c1c2610751 0x1bbc2974d8d8192) (w 0x20ea6c7cb6b0202 0xd94559483b86ca 0xa54015829a9567 0x97421883a49b23)) (q (w 0x12402583a89b27 0x14ac26784829b2b 0x16240084d978a5a 0x363c2f38d998b22) (w 0x31a26c7cb6b08fa 0x1192634ca4914c6 0xe226cdc225046a 0x36762848d9b0de6)))) (q (q (q (w 0x1bd26cfc3670251 0x108c6174da18a22 0x36126d1c455089a 0x13ea6d2c92301fe) (w 0x1adc35e84cb0172 0xea40d883a49b4f 0x11ac2388a469b53 0x11c62f18d3688d7)) (q (w 0x15426d5c1610319 0x183a6d6c50d0246 0x5c5594daf88d2 0xc042f2826e9567) (w 0x34d401b829d0c1e 0x30ba6d8c00f0052 0x36ce226844f065a 0x36d619f805d0539))) (q (q (w 0x14ac01b80c908cd 0x18c14c4db78a4e 0x330404f4db99aea 0x18c44d4dbb859e) (w 0x1342464dbd812a 0x36f40158294891b 0xcb644d825d065a 0xb3a44dc64d1a35)) (q (w 0x122268dcdb318ca 0x306a244c59f0b3a 0x8c421c459d8e3a 0x10541b183a48873) (w 0x98438d889a8b3f 0x1b8c36b860a9b7b 0x271c3c383e68dc7 0xdac00b800d096e))))) (q (q (q (q (w 0x7ec15e416782ce 0x5aa3c3c41707ce 0xf8c05e84db02ea 0xe401582d705ba) (w 0x1b2a015c06d001a 0x1b63be858107ee 0x281400d801910ad 0x16142c5801a85bb)) (q (w 0x36fe15983e6938f 0x1ebe24e87af0265 0x3e46e0c2350711 0xa74180826e9b87) (w 0x11be237878e9b8b 0x1b523f0c7e106e1 0x9aa36acc0b100e 0x4416e4dc78402))) (q (q (w 0x58442b42dd940a 0x37260c7818900ea 0xf4e39b82a307a5 0x2c5a247c04d091d) (w 0x256459349a19342 0x2b5639d8ad4962f 0x33f2593c0f51991 0x1c746d64cc98206)) (q (w 0x2f8e38e8be299fb 0x103a4e4c9c917c1 0x1be446d440f86c2 0x2fa62f28be891b7) (w 0x2e7a5eec71d17b9 0x1c5c6c94b9f8e2a 0x10e619a84389b27 0x2c920b3c74302cd)))) (q (q (q (w 0x1c4c5b94dad8e0a 0x35463448d5096e7 0xcb269ec77d1a79 0x1bdc6c7432d876a) (w 0x2ace00a8ab29b1f 0xf4a6b9c64d1ae5 0x3654570435986b2 0x42e3bc810a87a7)) (q (w 0x244a563c369158d 0x1bdc68a49139232 0x339e3258ce695c3 0x34c268ac0171a39) (w 0x1c6c6a94d1d801e 0x346e1da8d1a9a63 0x36020d5c3b50355 0x1bbc6db4d538df6))) (q (q (w 0x122627084889b03 0xd1a22bc81b08ad 0x1c4439443478efa 0x116622c846a9037) (w 0x11ae27384eb0c55 0x1cfc39d873d1341 0x59e00981669343 0x360268ac0151a29)) (q (w 0x116c2444d818db6 0x1226030814888b7 0x5945544db78782 0x1a0434a86709b97) (w 0x36646cb4dcd8566 0x88c6214d998a56 0x712621c3690bda 0xedc1d341c58f4e))))))) (q (q (q (q (q (q (w 0x2bb46b182688f4f 0x18ac31386e90bda 0x3d41c34dcf8e26 0x374e03782e89ba3) (w 0xde41b88c7d08e1 0x11c61fb8a3714c6 0x24b44a586391129 0x1edc0894c7d8bbe)) (q (w 0x2e4c4cc47b780fe 0x76c035818e9bab 0xbe633282f89baf 0x10f43b487150b65) (w 0x1d0c0b283e29bb3 0x3776003898e9bb7 0x3fc0808ddf92ce 0x1c4b34de18876))) (q (q (w 0xabc4c7888501da 0x1a045df862f0b12 0x377a6f1c8b709aa 0xabc44280ed01de) (w 0x60c21d8de305d2 0x1a6efcde10676 0x263c4b38de38876 0x7ec44280ed01de)) (q (w 0xcec0c182e905da 0x1b1454b4de19bc2 0x224c5a68c131bcb 0x35c2bd87790e8e) (w 0x264c2c4898f0ce6 0x13543408bbf0b0e 0xddc537874c9bcf 0x37846888de694df)))) (q (q (q (w 0x1cdc5374ddf9bbe 0x7f41b5888494df 0x37726f0c74107ce 0x259c21d888501de) (w 0x3dc4c74de7806a 0x89c4b380070786 0x19e44ca84551bce 0x10ec6f0898114de)) (q (w 0xd4105817f0af6 0x252c1fd80d702f2 0x18226f0c9671bbe 0x16245df4de78a46) (w 0x37ae6ee8de98b22 0x37864b3843b1bc2 0x233a6f6c67f0c15 0x87c53748cf8e82))) (q (q (w 0x24526f7c3fb0cf2 0x26046f789950cfe 0x37a444285ef119e 0x263c08080ef0a46) (w 0x35c2bd8de11bc6 0x259c6ef894b02f2 0x37863bc89928a47 0x224c57d8ddd0b1a)) (q (w 0x35c2bd8377147e 0x1ca21bbc9671976 0x26026eec64307e2 0xcc41a288f306ee) (w 0x22dc4c685230682 0x3752291cddf0876 0x2a844c848f38e76 0x1a5c3388b9f0ce6))))) (q (q (q (q (w 0x34441fa88f31baa 0x17bc46785931302 0x263c06b857b096e 0x1de46f284b091e7) (w 0x34444c983f51543 0x22dc31785871302 0x377c4a580d70af6 0x148c07f8103131e)) (q (w 0x23ce4798bbe8c5f 0x2a861fa87371541 0x26046f8c87d1ba9 0x23cc2c789931542) (w 0x3b44c788850c5e 0x263429180ff0206 0x5e406b857b116e 0x148e6ef894b02fe))) (q (q (w 0xafc5f9830908a1 0x19ac63985928c5f 0x18bc25784b70cca 0x40c6ea88f390fa) (w 0x377c0bf88b7131a 0x1dcc64e4aa18a46 0x378c4c74bf39326 0x161c2c78bbe98e7)) (q (w 0x37ae21d8dea9bc7 0x35c2bd876f1675 0x377c4a583fb1332 0x379a6f9caa112ce) (w 0x23cc4ca86510a4a 0x15ec21d8def06ee 0x259c4c0894b01ae 0x18bc33686651542)))) (q (q (q (w 0x37cc4c688b710fa 0x5fe291817f1bbe 0xf921bbc4fb0d75 0x369a15bcae9056e) (w 0xc4c1728cbb051a 0xdda146c20b0d32 0x11341b8828d0cca 0x2662146c699095e)) (q (w 0xa3458d8523971a 0x2bec1f98899152a 0x37ac15b8981069a 0x5d40c081db0af6) (w 0x2da40ef89930ef2 0x22dc4c68c2f0396 0xacc6e98ae88303 0x252c19d8c9b0d02))) (q (q (w 0x26341f983fb1302 0x18cc5b6428d916e 0xd146ea86970d6e 0xade2c689931bd2) (w 0x60422884251ba9 0x24b43f4894a8a4b 0x15ec29283410676 0x29f2292c58d1326)) (q (w 0x260444c834d152a 0x21f43a7894b132a 0x375433986810cfe 0x1de4292809f056e) (w 0x264c2bd88b7131a 0x6046f4828d0b1a 0x11442118dd4851b 0x604639828d0662)))))) (q (q (q (q (q (w 0x264c3f289988303 0x614018807c851b 0xade22281ad0706 0x115422783451635) (w 0x18be5aa89888a4b 0x14941dd88f3925a 0x22dc4c68dd50ef2 0x16344c9818112ce)) (q (w 0x1cec2118dd89543 0x72c6178dd50d32 0x162445b898d1542 0x33aa550c58d1bd2) (w 0x1d41764c7386be 0x14940e58b6899d7 0x1a6c3b44da39b46 0x32344cb85b11ba7))) (q (q (w 0x2da42228a970e06 0x2a5a6efc8b7131a 0x15a42b687630dfe 0x379e4c98cc30b26) (w 0x379c34d8c6b132d 0x2e4c4cc8da31bbe 0x2a8445b898d1326 0x31ae64687289543)) (q (w 0x26545cf8ddf8c86 0x26345d8873b0d2e 0xeec4968de3116e 0x259c55081df08aa) (w 0x21125d8cdd50302 0xd1415b8dd50d2e 0x378c5d88b690676 0x259c550858f03be)))) (q (q (q (w 0x22dc4c6817f0302 0x60634b876882ff 0x375215bcbe11721 0x57c0d68bbf0302) (w 0x21160bf8189035e 0x2da42288b1b1ba9 0x211645b898d108a 0x1144550c3110d75)) (q (w 0x22dc4c68b69013e 0x32763bc8c9c9763 0x265c6f1c7030e4d 0x32743b4869b1bcf) (w 0x6b42eb89930ef2 0x13640c48bb1035e 0x5fc0c78845099a 0x13342eb828c908b))) (q (q (w 0x6d40c5802f00fa 0x5fc5b4844f035a 0x263445b8da3108a 0x22dc6f8428d88aa) (w 0x3b41e14bb1931a 0x3cc1e14c9d81ce 0x327664e88850a2e 0x1de44c988491331)) (q (w 0x40c07a80670ede 0x24b40bf88b7131a 0x37c607b83c29bd7 0x264c6f8810b131d) (w 0x37ac4b38cbb01ae 0xa345d884510682 0x1dbc5aa4deb908a 0x37ac42489991312))))) (q (q (w 0x26342288341125a 0xf0a6f5c17f116e 0x1afc55086a70c9e 0x12bc26c84cd0d76) (w 0xf340aa818b00fa 0xd3453687f30286 0x40c07b810112ce 0xff442280d702fe)) (w 0x266439c828d088a 0x263445b8deb1636 0x2ec44c0894b07ea 0x1543)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,121501739647029),(4,14942159955973048942596),(8,1053962173398220933),(12,1053962173398220947),(13,1053962173398220963),(14,1008895386771816544),(16,25692699171557228517990405),(19,128654404575399),(21,22838394147670992534588661047346903572227323732101),(33,10847144907794660253730),(44,9740205152083120300036),(45,435807185773713845787870887989),(49,83572548509828),(50,92368641532036),(51,544757697216952384430357348393),(54,436895897461628953),(59,66498483964537087903080581),(63,14794640053176776130566),(71,193137990749621265948722987014),(99,126033542186047456325828627),(125,604180029024783596613562187909),(131,579421832443704357601647198357),(133,436895896656183316),(137,10256777044239291965458),(138,12617996332616766644249),(147,819742003801809042),(148,963857191877664914),(149,963870386419859607),(156,70376663851049),(158,8449410519962276364451),(159,10805747849),(161,3383611),(162,3547451),(163,74356870862036485904154771),(179,120409074008211),(191,995401632736059446),(192,140203504943294),(200,777463219196383572383053914143),(203,115457138711704186634117151),(213,609128766129402734851728318598),(225,15768827489706427505415407523157715917190005353995799535599620),(226,237708063293524588112805756934),(236,33551602663466231138893870),(248,140204511772879),(251,124825206662251983023669283),(263,973040820109872077192202076164),(264,148379895306585960579731324446134734209028),(291,4422075386554108150035036151021708),(292,4706083584322330994628697533776004),(297,100616521982053),(298,10847144912193109426215),(308,819750800968704162),(309,1035923583082487970),(310,1035927981531660455),(311,1035927981531652258),(323,93394020850040255082283034),(324,7919444009),(326,477900472467248608990750441526),(328,42373929568970059643888409655230308486),(339,102263171792937),(342,1148555359705088183),(344,71032730632416633300484259),(347,17047142527),(353,56221544649715656311455884),(355,517282373208651426170562980280448250691629),(359,7600927858112060326022),(360,12214861896),(362,119686534117683002794442758),(366,1144042962843959422),(367,923334692245422220),(368,927846538478362758),(375,7084364974254185283648),(380,1067482317055287474),(386,9408915944018034483334),(396,96718788228420168709431337),(402,105565196361787),(403,9408965512754617630815),(404,510089633756252594936701231238),(405,70375522623529),(406,8560158545546373832856),(419,36875816549438196097187865),(423,14647012061241271173124),(428,11584834533905108590618),(438,41543364945226588714589561438342660276),(443,8781713151756799967376),(449,101167217803412),(454,69823915520289693616095396),(459,11437512780696078565398),(465,855785096552431766),(469,4989982852131919602931171549454470),(489,609128765797343324377130909840),(495,9261373541367982907558),(498,104466155389082),(502,17046626376),(504,17047535735),(517,11806488200064943972400),(519,1098977825887854739),(531,792728653582860397),(540,6789181034780523896965),(542,1148555360443310255),(555,3286111874179291240596150509764612),(556,2150185509078721673959301611405318),(557,38387305919409498479984711),(558,186923151433795),(560,887298196832829572),(561,109412279795844),(562,950348591616016516),(563,1022406185653944452),(565,127558852665510),(567,1012660644502643295159494787078),(568,4649879618738274144777370498251304225227350022),(569,65305221562288814459220574658107686918),(570,11953940561512800755716),(575,125358554316997),(576,116561924366468),(577,125358017388676),(580,55616823422429918951276689),(581,179227241136199),(582,1753287),(583,1884359),(589,257522057164195006273020002312),(595,14942340130748496445506),(597,923326993851793540),(600,38690127647600019186876436),(602,986377388634980484),(604,128657491853447),(619,995408229403304106),(631,815240602996326472),(632,1513262256791060496),(637,123159329734800),(641,1531274456545263635),(648,981902380739747986),(651,6715430083433273114678),(657,139650191589430),(658,9408767325230331068550),(660,990910679573102740),(664,10330559516384881221640),(666,12618104422856248696902),(676,999917878962077846),(679,9408965512754416640190),(691,129661795582611912733114394),(714,927838841628508294),(715,8412471985915394564120),(716,14499438098204019703812),(718,1112489723677573271),(719,9076667381809868628134),(720,12913288357932669026334),(729,1008928926708973726),(730,1144037465621479582),(731,1144036915530088606),(733,93393098625440303915671572),(735,12987084341976450637856),(736,1585337444088799264),(738,7600927850414539522182),(742,105561035636777),(743,11275395177),(752,2048768509300306193827614299308036),(753,1711438234326442044),(760,1053968771944571042),(764,11048961975042603975086497905054463774527431422252892943695892),(774,8707903660212067082409),(776,9003074083389556687011),(777,1062977070777794724),(789,1071984270166769830),(791,100064148504617),(799,1058450378587562157),(814,124826092376219787239112746),(830,269902968788186869195566759980),(840,1648378493627318318),(841,1648386740300070958),(849,9408965512754416304303),(851,1144045712696983726),(856,77077618196594137348055174),(857,1148548761762881719),(869,4722780860768634445849),(871,3726625148993387438105),(874,2474746155116667824822939088732185),(881,1112518865903722660),(901,11437553316941149913126),(903,11437445230550093021225),(917,64878166155329),(937,14093889002893577470031),(948,140203706269886),(949,12885745728),(960,14352044320389790793794),(961,9408852908468806017184),(962,14647012050793696116740),(963,5071181815189021458868478737162394),(964,14794766178158820032578),(965,14610172612439680614406),(966,3318039),(967,15089733908562725355524),(968,1071984269763879057),(969,316938342239774122232986730516),(970,9408708773487305949344),(971,3481897),(972,3514709),(973,3547417),(974,193140408490553001469529890820),(977,3219725),(978,3350797),(979,74356059205296692592320662),(980,1908864),(981,127243058301481241373081635),(982,12483108922),(983,257515709381291294091886379016),(984,3514697),(985,3320801272524500590615),(986,3252503),(987,1744480360882367976155257424183302),(988,9003002020299303198868),(991,3449113),(992,1098979476296278179),(993,3514649),(994,14056905430107817787428),(995,100065961246871),(997,8560118009301033877543),(999,3514711),(1000,3416379),(1002,10883930309550351187974),(1004,3350823),(1007,3449129),(1008,1337602078235050020),(1009,3547433),(1010,1040481),(1011,3416365),(1012,436899744946954281),(1013,3547437),(1014,193133457167108237248782532614),(1015,3285297),(1016,1071984270166646947),(1018,9408884439714182324393),(1019,121506639339669),(1022,9261373514976482222246),(1023,1058469072567173324),(1025,3449143),(1027,3547447),(1028,131403183644834),(1029,14499618272979467206722),(1031,1053968771944571045),(1036,3350847),(1037,6980034615),(1041,2892097),(1042,3547457),(1043,3252551),(1044,3252549),(1045,3252585),(1048,89070240825423),(1049,89070240825416),(1050,126456052408487),(1051,1126004372998037667),(1052,14610298737421724516418),(1053,9076653869361651851427),(1054,774708206148550700),(1055,15053020595190753755202),(1056,1035927430970384486),(1058,58337386131910949931712566),(1059,73752924434039987816964244),(1060,631417430230392503160695685254),(1061,267426484283635825972804730948),(1062,117110337872019),(1063,9408767324130752200838),(1065,756693807639068712),(1067,1144003375592931454),(1069,1026909785281298532),(1071,3514721),(1072,89070912028804),(1073,3416421),(1074,14056905430107817787460),(1077,3383655),(1078,1616842849465811012),(1079,3449191),(1080,1035916984536039526),(1082,963859390498111574),(1083,134705677983913),(1086,77076621928288521381191814),(1088,810737003167514676),(1089,864780198695960640),(1090,819744202422255670),(1091,729666712316706840),(1092,1044961022799421613),(1093,954852191243370580),(1095,38690127670122965797142560),(1096,5172588922630239930253390938054790),(1098,316949526131933281338052157481),(1101,9076838541686392299686),(1102,4949452701291341407418559786696836),(1107,1053962173800874068),(1116,12483305530),(1119,65894279507321682803384404),(1120,8080516166485946712196),(1121,11437512784544503603238),(1124,990909029164671124),(1125,1130522268021588116),(1127,1058448728179105946),(1133,1031425481885515820),(1138,5172598824639396938776754376679558),(1145,100066833465398),(1148,1126002723462176941),(1161,47152018080079915230937104),(1162,8707894651364685938852),(1165,156),(1178,135802438246554),(1192,425883413369146834369548369936),(1193,1148524020402372762),(1195,28412966877252667945926681),(1206,62870636635070970534658181),(1209,1053962173263806516),(1219,1148522371134931114),(1230,837765198806908986),(1232,140204578537530),(1239,140200283398314),(1250,842273747042033821),(1251,8634089657922559262883),(1252,1144006124372000887),(1254,9003078578194030895252),(1256,986394433817075869),(1258,986391134744920196),(1260,1148520721598988442),(1262,75566940582470409327886514),(1272,116555279663145),(1276,510088726951234441669277515834),(1298,8523224525002375504008),(1299,1603340847884836900),(1300,1013416031782568093),(1301,8301962670360853979270),(1302,1053966022695256104),(1303,71333670855769177309012108),(1304,1049465169162641573),(1305,1908854),(1306,1148524020402331808),(1307,3416373),(1308,7919697985),(1309,70376663867493),(1310,1711438234393215035),(1311,3449141),(1312,2023552),(1313,8191327264458147020934),(1314,2023528),(1315,2150158270771006118228631549427716),(1316,3416405),(1317,1387141674270367764),(1318,3481957),(1319,1607818055877279780),(1320,2629913),(1321,9261278953679904940192),(1322,8707894628272794050705),(1323,3383607),(1324,852071),(1325,843877),(1326,8590786663),(1327,6980165697),(1328,1013431976714305681),(1329,3416445),(1330,3121473),(1331,9408911453614627152062),(1332,14056995480657270898720),(1333,71335257271255916770336908),(1334,169328750534676),(1335,32644391600752967066877972),(1336,11363649245956488470569),(1337,9003056068993060544676),(1338,619032286222306828269533659270),(1339,8301962680807086891142),(1340,604184865318429923084078465157),(1341,11363649245956354228269),(1342,1387164214124494893),(1343,11363464594523139973161),(1344,8707655931444088512657),(1345,959366238378950813),(1346,15436415081),(1347,4989982851225225242723798423306374),(1348,966721),(1349,843841),(1350,2793781),(1351,2531609),(1352,26297272793356932942602248),(1353,9076798002144061595846),(1354,3547445),(1355,966753),(1356,62266579589669222207414406),(1357,75566055071195379099230367),(1358,8191327263356756344951),(1359,12618104419007823659030),(1360,527420794121757952902358499382),(1361,4482954797575102453441908524089478),(1362,9076870067985375895718),(1363,3383679),(1364,8191345281055680061594),(1365,9076770979996407218326),(1366,316941969976585268889523978308),(1367,38689611138754958726660128),(1368,73752777004220180550033565),(1369,74356833941526190025367704),(1370,2150158270771006118235229424582662),(1371,1004422574141300882),(1372,1071984268623225001),(1373,1071986469257093289),(1374,837758600931737658),(1375,7859114700806403817619),(1376,954858789118541908),(1377,8412530542063915925548),(1378,2629941),(1379,65894058146394448495747235),(1380,1098984424098439315),(1381,1098979476296114323),(1382,7971828805501675551770195547144212),(1383,9408839395470833500310),(1384,1531271707766587412),(1385,125906430894243),(1386,1148547663124029610),(1387,1098979476296245411),(1388,83569930477592),(1389,510089633645599152091604164742),(1390,1062977070509195409),(1391,7121271975400382447766),(1392,567041827846105093127747567750),(1393,1013430876934242449),(1394,15385070996815083905060),(1395,869295345141883030),(1396,7600927858112328761478),(1397,332152148266247925844697762570082508513316),(1398,1148555359906439351),(1399,9076626847213192241302),(1400,70124191579785292424700040),(1401,7600927850414807957638),(1402,1130524467246309524),(1403,42374213577181429352155366463240552598),(1404,15385021453371227734036),(1405,1711438233319465013),(1406,6494033130150792765585),(1407,14020102026597329502253),(1408,1026943871617933408),(1409,1148555360443621566),(1410,70126220757662197494259848),(1411,9408668240540568117398),(1412,9002826357370961289364),(1413,9003074085041173471428),(1414,8590786615),(1415,2596408416322885267374721183416329),(1416,619032286222284303674125713542),(1417,73753035317191154599231620),(1418,240186059693377558900690329608),(1419,1053962173263740972),(1420,105560163524672),(1421,9408767325230800699526),(1422,1048663),(1423,77078097640791172657332374),(1424,62266210636771150550663302),(1425,15637414006),(1426,7919640641),(1427,815240603533221912),(1428,9224214307853240131738),(1429,544759510605740353169678114956),(1430,1148555359034204350),(1431,9408767324131020636294),(1432,6863008545114228703285),(1433,106115221495968),(1434,1048631),(1435,9408708773487305965718),(1436,1098979476296147091),(1437,576511333865267220),(1438,8117382631936224231557),(1439,11363577188362316300313),(1440,9003074085041038721187),(1441,7932955736791659724950),(1442,8301904132363334844573),(1443,9224214310602354712733),(1444,1053962173263904832),(1445,1711438233319473203),(1446,3449173),(1447,855784546460819582),(1448,725165861937872960),(1449,1148545462288375977),(1450,8590532649),(1451,257522057164172482776318492708),(1452,606652885829453025520542392454),(1453,139653278597193),(1454,94905362591999278646181930),(1455,869291496448434329),(1456,1540282755446382614),(1457,8191327264457341984921),(1458,1711438235668676668),(1459,13134568226422474448932),(1460,927847637989965958),(1461,8560320698775009304709),(1462,852065),(1463,8523792481),(1464,1148544911861596326),(1465,1148545463832068286),(1466,77078097843478997297979561),(1467,267426484283635819374929559620),(1468,73752444949314404688797829),(1469,1099007517265797316),(1470,927838841360072838),(1471,3121463),(1472,9003074084491282948259),(1473,8302025743848535761049),(1474,9408965512754617917659),(1475,571990564950823309456392192134),(1476,9076811514592278274246),(1477,1108014716520554694),(1478,1048703),(1479,631419546256490775023692816518),(1480,1040502),(1481,127),(1482,7600855791170697257094),(1483,2555776747748960717202868393869318),(1484,74357129233564152391524505),(1485,8523792449),(1486,1040449),(1487,1148555359906701527),(1488,17047060524),(1489,1098981125765111972),(1490,869299193029795985),(1491,75566940622992358264578211),(1492,107598235323386772274618404),(1493,1387137825644060708),(1494,1035932928931324066),(1495,3383639),(1496,7121285485648502038582),(1497,126456051859558),(1498,89464311135655545251635236),(1499,940942028977687639730667618340),(1500,852023),(1501,74356870835014338048475289),(1502,2810137),(1503,1053962173263822902),(1504,119859250946199),(1505,128655344099495),(1506,8707786537483153735837),(1507,7919689801),(1508,843849),(1509,12544168821175362166809),(1510,8117490725474308169876),(1511,73753182900152593737392292),(1512,990878239079800859),(1513,55617339931263982684496008),(1514,10330505466592283009044),(1515,74356870862036485904154777),(1516,12544240884268099248148),(1517,10330613566177009647636),(1518,7969961829224420925593),(1519,32644797613767974040444964),(1520,17047142519),(1521,968375087236694163),(1522,1144013821423296638),(1523,3837377677627759034388),(1524,1099008066954502308),(1525,9003042531802678141076),(1526,1031430429688086697),(1527,852055),(1528,74357461157846844609806505),(1529,1144037462869270582),(1530,200569863221943473470368251910),(1531,1004422576154566802),(1532,1008892082800304153),(1533,139653278597246),(1534,1144031415488389246),(1535,1261090910469521416),(1536,8590786647),(1537,108203214782563847118823494),(1538,1391629878721413128),(1539,2695477),(1540,14462598659850004201478),(1541,11437373172956055093273),(1542,2089338269688743300261433269583892),(1543,13134550210374361522217),(1544,1387138925357015076),(1545,1531277205324840980),(1546,70376663867465),(1547,65289853454972069885542548),(1548,53174109757298990929394134008413290519),(1549,117658147291287),(1550,153933305774087),(1551,18135842874288826065518600),(1552,9076653868811560468503),(1553,316932297315451567319388700680),(1554,1098981125563646100),(1555,102266661511229),(1556,1144019866924589109),(1557,869294245227561108),(1558,73752740128746430700650644),(1559,7600927848764735201414),(1560,4390739467441862516756),(1561,42207978893596004802757520400305283222),(1562,77078245471474781429055651),(1563,1148545463832297670),(1564,62266800982128802745548934),(1565,8117346601489669456017),(1566,7919698017),(1567,631411686836476516760007344262),(1568,9002853382267797348521),(1569,8523238030303229690019),(1570,6899875012220888047756),(1571,15348267565816939511856),(1572,794679),(1573,1058441031597719692),(1574,7600927853713879728262),(1575,140202162643094),(1576,5172603779724801119059680322502790),(1577,11363464595622852927529),(1578,1148553159742546110),(1579,869299194036560032),(1580,869299193969451168),(1581,75566940623001156505100451),(1582,140203236565190),(1583,15033229408),(1584,106115624263849),(1585,1053962173263708200),(1586,869295894494945425),(1587,7919689769),(1588,15385161068809309159484),(1589,14362787944),(1590,15570952368),(1591,106114214789273),(1592,125356540199009),(1593,819754649997312054),(1594,237708063957665923211175526406),(1595,1148544913942257857),(1596,1044961020786155693),(1597,6778445865),(1598,3691824450017725527766046182178870),(1599,1071985917890527405),(1600,1148547111555825837),(1601,1148545463832150192),(1602,106115221528736),(1603,14093889002893308837950),(1604,130855642439825),(1605,6383294111765882896529),(1606,14362787959),(1607,186922681524244),(1608,619044377583409274917980520580),(1609,14647165196274395291652),(1610,73751559361460586662789268),(1611,14362787968),(1612,1067476271821963476),(1613,106115624181920),(1614,55919534528713237984354358),(1615,792728653180010605),(1616,105565331128384),(1617,7919673417),(1618,1711438235668545596),(1619,1144019321196298385),(1620,1044961020786090153),(1621,8781690636508180324518),(1622,92366023991336),(1623,1148547662922703024),(1624,1008898683427356745),(1625,1044961020786090148),(1626,130855843790957),(1627,8590762025),(1628,4722780860768567336985),(1629,6715389554328785559589),(1630,1715904446934171684),(1631,1098984424232886420),(1632,7932955736791659724959),(1633,130856716443824),(1634,153933775577095),(1635,96718788507646094385455145),(1636,815240603533221972),(1637,4787228088294237820824163638861981),(1638,10330469437794794242065),(1639,1098984424232886436),(1640,100067638698036),(1641,11363577188362718978073),(1642,15301681193),(1643,15301869609),(1644,1013431976714674336),(1645,89464347776934416151093256),(1646,8590975080),(1647,116556823167017),(1648,11437512782895235981337),(1649,5172603776400070688219906205548678),(1650,9408852908468738850976),(1651,9408879935014439674046),(1652,9408938480160462266546),(1653,8707655931444088512645),(1654,77078097811945552831226054),(1655,1008905833206161504),(1656,96718788228420167501291537),(1657,887309743919513732),(1658,1531274456948449348),(1659,477897147109416775134441111605),(1660,9076622342513851834518),(1661,140204243247326),(1662,999917328065290387),(1663,6491148538203333280464840870477855),(1664,58035154771588933200576660),(1665,8707732492637753811089),(1666,1130522268021661844),(1667,127008962420909),(1668,9408852907919050186912),(1669,819753550150434983),(1670,1013428677710028960),(1671,604183656060523895077528502469),(1672,102266796204086),(1673,1126004372997906579),(1674,74356833937021490886369432),(1675,1031430429688012948),(1676,9003002018649834152084),(1677,7600927853713074397318),(1678,56221544649715656646959237),(1679,292182262238213470250569220116),(1680,73753035317191153525366917),(1681,604186074354943536047022768293),(1682,75566940623006105717063858),(1683,9003002018649968648388),(1684,2941257),(1685,1878051627853299780),(1686,1040435979809480854),(1687,11806492703664705503277),(1688,71939609680748272356761658),(1689,8560176560494236450949),(1690,8560118005452541960325),(1691,8032775076166046087549045615116348),(1692,118780098020886115820675078),(1693,860287595661549730),(1694,12986944728738130567193),(1695,9003056068993060732965),(1696,73753035317191154599469229),(1697,11806353092076122800153),(1698,1711438234326106157),(1699,1071986469256929449),(1700,843817),(1701,1908823),(1702,8590778409),(1703,140204511649951),(1704,923333042709495965),(1705,544758907139085341769740632196),(1706,1108014716520554662),(1707,8560158544446459527332),(1708,852033),(1709,9408839395470833500358),(1710,7969822189595405746312),(1711,1048627),(1712,1445725853157072916),(1713,1148555359436677295),(1714,1148555359705112759),(1715,968391031162069145),(1716,1148524020201087152),(1717,42373889006630359676255567456345555030),(1718,8338788606713825362083),(1719,18740564079057115447328794),(1720,1126004372998103194),(1721,74357461333478982599090322),(1722,8560118005452542083217),(1723,896316943174353028),(1724,14020102023848282202172),(1725,7969822190145161576581),(1726,1148553160010981566),(1727,98967589724219),(1728,68614657803417266240544902),(1729,74357461130824696754151574),(1730,8412530538214551748708),(1731,631424986976067842369496899746),(1732,9371761233896812986494),(1733,70126146975193350909526149),(1734,74355948497810652570755219),(1735,70126147105814232777859205),(1736,8560118009301034123397),(1737,9408668240540568248489),(1738,1107986675685277831),(1739,73752887684684622807072900),(1740,4949487368146134812267670765019284),(1741,7785341243557791547526),(1742,604179122256514814108337602694),(1743,7896030720696392024215),(1744,5071211541165059919798140304507026),(1745,9408767325230331043974),(1746,1026920231715643492),(1747,1071984269696827553),(1748,9076626847213796245663),(1749,8117409651884117090444),(1750,6510272577),(1751,9003056068993060470853),(1752,4949482416687028394395379795402885),(1753,62266801009150949997125766),(1754,70124818809616195195641989),(1755,58336906516562834594365585),(1756,70124486700667224745771140),(1757,4361228154418754740303500282036358),(1758,1040457421293019305),(1759,9224430485583491866778),(1760,73751264213560905203613829),(1761,73751264213560905203654789),(1762,4706088536082561891598145462485128),(1763,1035923583283822759),(1764,5152276789468475225108085965226110),(1765,8191345281055680061597),(1766,9224430509775969018029),(1767,77077802695573816066187432),(1768,9002839869819446337689),(1769,140203236507838),(1770,17047142454),(1771,8117436673481881297029),(1772,5172633490890170038550290805153950),(1773,986392784549593245),(1774,139653412593705),(1775,117659958812713),(1776,123157517180982),(1777,1048679),(1778,794707),(1779,126456052056118),(1780,8634071639123922493494),(1781,477902285855978030934512500790),(1782,9003069581441411858596),(1783,3726656666494197669908),(1784,64382126009540375590707349)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456476,get4 s2456476 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456476 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18cc3b78be10e49 0x1f426c84cd0d7e 0xf340aa818b005e 0xd3453687f30286) (w 0xff442280d702fe 0x266439c828d088a 0x263445b8deb1636 0x2ec44c0894b07ea)) (q (w 0x24b43b780669be7 0x37cc4b380f50776 0xa34422817f1542 0x37ac58d89991762) (w 0x1c92146c98d116e 0x2d9c4cb48458ee6 0x1aec35f869b0c66 0x55c22c89889543))) (q (q (w 0x18cc30084bf156a 0x2a84346865f0d7a 0x17cc33c8def0ac6 0x252c4c588b5130a) (w 0x11663258c8282af 0x141c4c98581131d 0x378225fc5790bae 0x2a8639e84bf0b4a)) (q (w 0x2d9e33f86970d75 0x2a863a48aa10e99 0x12fc4c987790e95 0x19cc35d87610bae) (w 0x2d9c5df873d1542 0x265410f8156897f 0x62c03880af097e 0xa9415082a302aa)))) (q (q (q (w 0x293444983cb079a 0x1fcc3fc8a3f0286 0x34441fe834d14da 0x263443e84511302) (w 0xd14050817f116e 0x252c1fd80d7051a 0x224c3b78afe82af 0xfec10f8379147e)) (q (w 0x12fe3b789988547 0x1a9c64e82b9119d 0x1aec35f864b0ca2 0x32ec32882968573) (w 0x1e1c1f383790402 0x1d0c4ea8a95110a 0x2d945df889902ce 0x12fc15c86730cfe))) (q (q (w 0x2ac05782a3132a 0x22dc038806b02ee 0x252c1fd80d7012a 0xd142288ca71332) (w 0x59e4b38157051a 0x17a4113828b0411 0xa44ca88850786 0xd1405e82a30282)) (q (w 0x264a0a0c96701ae 0x50427c81778fca 0x62c06583d707aa 0x5fc2288ca702ce) (w 0x26644a5828d068a 0x2efa0a0c96702ae 0x1aec37a80710cc2 0x16943b085111656))))) (q (q (q (q (w 0x13e42d4875f0eba 0x19c3bc899314c2 0x2e4c4cc887d08a2 0xeec639837f125a) (w 0x3fc08180f501da 0x5fc45b898d0282 0x115414683450126 0xada0a0c28d068a)) (q (w 0x293451341578ea2 0x265422c8de682cf 0x252c1fa8d6f043e 0x2652151c9930ef2) (w 0x30d4116899718fa 0x24b403386fb0716 0x259c1de83bb18e6 0x368c0aa87790546))) (q (q (w 0x34441a2845107fa 0x21f44c0894b07ea 0x15dc39e898d116e 0x264c6eb8163110a) (w 0x2bc0c485750bae 0xa340bf8141031e 0x35ba151c1571332 0x31aa15bc3f5043e)) (q (w 0x19c3bc89930b52 0xe2c36b86fb0ec6 0xef41dd892d048a 0x265431982b712ce) (w 0x1cec34b8b670d7a 0x5bc5df801701a2 0x11444c083fd0546 0x55c4cc8da310fa)))) (q (q (q (w 0x62403880af02aa 0xd140a08dd7031e 0x26344a5828d0126 0x3782057c17f116e) (w 0x40c2ba806714c2 0x24b4037818f1656 0xa363b781388283 0x2654151c23d1505)) (q (w 0x63c03a828d18e6 0x2f843b780670206 0x6b40a08c3f1332 0x2bc0bf88b7131a) (w 0x5061dd892d077a 0x19a146cc9b015d 0x1bc0818b1b097e 0xa340a0818b0312))) (q (q (w 0x26341de83bb125a 0x3214057817f116e 0x2c6c4cc4141815e 0x17e2146c76f08a2) (w 0xcec45b898d01ae 0x259c1f9834d1a22 0x26040bf80af0282 0x1d241058426856f)) (q (w 0xc2451f888d06e2 0xf3404f880d0286 0xfcc1a683fd035a 0x22dc4c68c9b02aa) (w 0x5044b38d110676 0x2bc0c7806f1302 0xa340bf82b70312 0x263415b818f00de)))))) (q (q (q (q (q (w 0x5fc057833b116e 0x1a243408bbe8283 0x1bc0c58a2f02ca 0x5fc45b898d15d2) (w 0x326c0a080af0676 0x1bdc61640af815e 0x72c5b4844c8283 0x5fe05788b7131a)) (q (w 0xa3634f873f1bb1 0x375215bc48f0aa1 0x26346178165051a 0x2bc0e581df116e) (w 0x1af426586b6851b 0xf5639f843c8573 0x109e4cc81df17e5 0x30bc146893507aa))) (q (q (w 0xa3645b898d015e 0x351410987851a6d 0x12fe23e88c888b3 0xe2c37386ed0879) (w 0x16044c786fb0206 0x1a7c3b4859b111e 0x1cdc1fa81771332 0x263461781b90ef2)) (q (w 0xa344c08993116e 0xb920bbc0af03be 0x5f464e82a98552 0x1bb421e8dd48bf3) (w 0x252c2fc838b0dce 0x2da40bf83bb02ee 0x22dc4c68c2f0396 0x10f42914177815e)))) (q (q (q (w 0x1de40bb86d70db2 0x264c4c688b7185e 0x32e20bbc0af03be 0x1cf421e45f98b02) (w 0x2e3439389990dfe 0x1d7e3bc8681177e 0x1d7c173830b06ed 0x76c61783c31aa2)) (q (w 0x263445b81cb16d2 0x5fc0ef899303ae 0x148a1bbc177015e 0x1de43d486b70d3e) (w 0x1a1427d8b528a47 0x29f45c689951332 0x1ea43a48899152a 0xd344c987370ef2))) (q (q (w 0x264c1e185230ce6 0x2cc4291c98112ce 0x5dc4b383771296 0x72c5b481db185e) (w 0x77c0eb898d116e 0x5de057817f051a 0x18ba1bbccb71329 0x148c1dd892d0ef2)) (q (w 0x2da4146817f1326 0x263461781db0396 0x2bc0eb81df116e 0x148e146898107ea) (w 0x26543afc779196d 0x289e1dd823d125a 0x26044c983f312ce 0x289e51389929543))))) (q (q (q (q (w 0x2e341e182911331 0x28fc44987490ce6 0x82c4c0834d06e2 0x34445508a2712ce) (w 0x26340bf8177051a 0x2bc0eb81df116e 0x264c3bc85231296 0x109a0bbc0af03be)) (q (w 0x76c45b81771636 0xf92057c98d015e 0x106c4c34177882e 0xa3606d850282ff) (w 0xa460c5806f187d 0x5943a189d51651 0x3bc6f4852e884f 0xd741c345038a12))) (q (q (w 0x298c5a583728a47 0x12bc3ff4987946e 0x1c2e208870a8fff 0x6240c680ad00f9) (w 0x2a863608748944f 0x29c621f8ac514e1 0x2a0a594c68b0035 0x1a241234b318452)) (q (w 0x6b404f424785d2 0x6c2f788cf1ada 0x88c6228afd00f2 0x54007842706d2) (w 0xb8c3384b4b855e 0x29d421b8d6d0622 0x17bc4678741035a 0x1bc00d8ae9165e)))) (q (q (q (w 0x3c213836900f2 0x29c2171c2af002a 0x25e44c989bb07ee 0x2ca221bca191282) (w 0x164400d46718d06 0x3c213818b119e 0x91a341c2af002a 0x109c2ca8a719696)) (q (w 0x6b41718015001e 0xda415783e107ce 0x10fc572881e9653 0x2f7c4be4ae587ee) (w 0x2b944bd89671256 0x8ac33882ea95cb 0x2cc41708a708ce3 0x109c15782e306d2))) (q (q (w 0x2ca2538c015001e 0xb8c538868307b2 0x2c82341c3691662 0x29c600a8c45066a) (w 0x29c41b48b31048d 0x1e415783e502ba 0x3c2138683158e 0xf940ae8595002a)) (q (w 0x1a0e15780150d06 0x2b1a590c25b1885 0x3c213807905c6 0xfdc4c142e3802a) (w 0x2a6654c83e4958f 0x1232598c4d50315 0x2a3c0974b4b8b52 0xb941148246951f))))))) (q (q (q (q (q (q (w 0xabc1948b2105c6 0x2d4e00a800f084e 0x2d9e49e86431415 0x3c21382e3048d) (w 0x8241148b21002a 0xda415785ed04ca 0x5415789c50b2a 0x20843bd843e9763)) (q (w 0x2f7e1fb8379147e 0x2f7c5f9c007136d 0x82c0c2818b01ae 0xf9417583fd05c2) (w 0x165400d815d0d12 0x2ca41238741062a 0xabc00a800f084e 0x2c841b7868305c6))) (q (q (w 0x224c5db424796a6 0x2ede3fc8a3f149a 0xe461cc86c70721 0x3c21386810035) (w 0x16541744399802a 0x6c467815d0732 0x3c21382af05c6 0x1dc421b4399802a)) (q (w 0x116a21bc9bb143a 0x292430d875717b2 0x1f6c3ee886b154e 0x177c31c824f176a) (w 0x261c623424f8e12 0x19d4127445b87ee 0x259c4ba897b12fe 0x1df4572845b12fa)))) (q (q (q (w 0xd2c606424f84e2 0x25ac4de89bf1306 0x163c06b8437049e 0xf640c581850af6) (w 0x8a4594872f0e7e 0xabc17186710416 0x12ec341800f084e 0xc541fe82710732)) (q (w 0xbaa127c01505c2 0xb8c12783d98d12 0xb7a127c399055e 0x10de1cc82af05c6) (w 0x5421b824f1531 0x165416f424f855e 0xb8c1f2815d086f 0x116e1cc8015055e))) (q (q (w 0x292a30dc2af05bd 0x24ac1fb843f158a 0x614114877101ae 0x2cbc0ae82eb128e) (w 0x24b419e85950d12 0xb8418a83fd1262 0xabc1cc824f0c36 0x93e00a845b05c6)) (q (w 0x29c4175815d1661 0x186c170824f0446 0x5415782e308b6 0xca416f42238732) (w 0x5415782e30446 0x271421b42238732 0xabc17183990446 0x8a41ec4223802a))))) (q (q (q (q (w 0x93c5868966849f 0x2ec415782e30732 0x25fa16fc223048e 0xb7c127896b0ee2) (w 0x2d4c15782e30732 0x24aa16fc223048e 0xb7c127897b0c86 0x109c15782e30ce2)) (q (w 0x2c841cc8015001e 0x10da111c223048e 0x88c39f83e1085e 0xabc171839906d2) (w 0x2ba46d94223802a 0x1dec6a6424798ca 0xb7e31a8a5e849f 0x1c1c171c76f0e49))) (q (q (w 0x19441a08c6c8733 0x102c5328b6487b3 0x109e31d89e08817 0x116e3bd87030e4a) (w 0x11aa30dc7031475 0x1dd439246718c9e 0x1a0e52785fc8ceb 0xe120f8c71703e1)) (q (w 0x59c3fc47578762 0x194411b8d5682cf 0x116e22d8a008ee3 0x1a341ec89b50ce2) (w 0x1a323edc4b30952 0x17ce25984a90be6 0x263413084271401 0x1dec380840b1472)))) (q (q (q (w 0x281462e845a8817 0x31b418a84e70816 0x17cc4fe83f90ca2 0x102e3ed89590ce6) (w 0x102c4da83d90d19 0x26321ecc4b30952 0x2802205ca0104c2 0x1c043818a0518ba)) (q (w 0xf6449d442789ce 0x1c0c383840a87b3 0x139435e86330e52 0xf6449d833709d6) (w 0x116e3bd8b0c8817 0x102c3388a5b1401 0xf6434389fd1276 0x1dbc213872687b3))) (q (q (w 0x31746338a008817 0x109c273840b140a 0x190c66e440b87b2 0x109e1ec840b13fa) (w 0xe842a88c0113e9 0x1bbc2f6876d04d2 0x30dc23587130dd2 0x109c502861b1402)) (q (w 0x139c04e84e909d6 0x102c4fe864304e2 0x2764da877b07b2 0x2814213c7010e51) (w 0x9c427384eb1b9e 0x2802235c9fd0c86 0x27f4321846b14b2 0x2761ec840b013a)))))) (q (q (q (q (q (w 0x18c21ecc10d0aa1 0x7c462786e90742 0x28044c689f50ed2 0x1c0c3838705140a) (w 0x13a427586ff0e02 0x7c6319872909ce 0x3d465f409d813a 0x40c37d8cbe8817)) (q (w 0x12a61a9870a88d7 0x30aa259c6331089 0x8c467544e7845e 0x17ce01c848289d3) (w 0x175a302c52f0c0a 0x8f461246718372 0x1c745eb470b8df2 0xd6c1d983868fb7))) (q (q (w 0x139427586b48fbb 0xea204ec1f1013a 0x18f458641f1822e 0xd6c1d9838889cb) (w 0x211607a838289d7 0x16761d2859d0745 0x2faa3c3c78707c5 0x1d40c6486b8df2)) (q (w 0xffc21f48cf81fe 0x25662368bca9277 0x44a4c3c4691a7d 0x1f8414147b58f6a) (w 0xc5413e47e18d8e 0x184c35b824b0416 0x192c33f86951aaa 0x281c3678a1284fb)))) (q (q (q (w 0x1e64609498d93ca 0x1b3c1ba89e70ff6 0x86c36286c701c6 0x27165468b3e936b) (w 0x27862c3850b1b95 0x82c24f8c0706e1 0x1b1c304860b08d2 0x17ac3a08dcc93eb)) (q (w 0x28062b986f493fb 0x4d40c980a7011d 0x29e46dc408f8262 0x14aa502c5e51ae6) (w 0x281251dc527006e 0x38c5ed4a058c9a 0xe366b9838c949f 0x184a532c3f71221))) (q (q (w 0x30bc148447b88f6 0xd40c74a71813a 0x135e03c82e509ae 0x6140c7856f02dd) (w 0x2a661fd8964951b 0x28aa23dc68b08f5 0x27404f4a2b813a 0x224604e8890813f)) (q (w 0x29d2562c09d15d1 0x2745884a75813a 0x2ba604e8b8e95cb 0x2d6253bc09d14ed) (w 0x2745b44b11813a 0xf4e04e83d29643 0x27e22cac09d0b29 0x27454349f9813a))))) (q (q (q (q (w 0x21f604e887c950f 0x2cba58dc09d1635 0x2744274b29813a 0xb8604e82e0909f) (w 0x6a167c09d059d 0x274194401b813a 0x2bce04e8af28653 0x4200cc09d0031)) (q (w 0x27461c4011813a 0x2cc604e8c4c965f 0x21225a9c09d19c5 0x2746654849813a) (w 0x2da604e8b7c96b3 0x30ba5bec09d170d 0x2746284b87813a 0x1ac604e86b0971f))) (q (q (w 0x23925d8c09d1865 0x27456d48e5813a 0x2ed604e8d1a95b7 0x36ea5ebc09d1b1d) (w 0x2740d54bd9813a 0xdb604e836c8357 0x41a5edc09d1ad5 0x2741d54107813a)) (q (w 0x2e5604e8b948757 0x14924e3c09d138d 0x2741484525813a 0x171604e85c48523) (w 0x10da5efc09d1b31 0x2741114437813a 0x27604e82468447 0x91e11985e514e5)))) (q (q (q (w 0xdcc50780d715e9 0x22642b68a95167e 0x1a2c3318aa105ba 0x1b1c119860b0ce6) (w 0x318a331c6e90e02 0xbcc3ce468b8e7a 0x1a6c3144a73833e 0x85c18d87e097d7)) (q (w 0x301e3be84409803 0x15e2606c1f904d1 0x306c1f14c2b82c6 0x30ce1fe8440985f) (w 0x271450489591431 0x271636286c71412 0x251c51086cf141d 0x30e602583a2986b))) (q (q (w 0x38c61fc5811861 0x30e60248c389887 0x2bb2621cc43136d 0x30d44f64305860a) (w 0x31162478546986b 0x1532623c69f013d 0x27b22a6c049009a 0x1dec5aa4c4d96aa)) (q (w 0x27044a389ed189f 0x32dc5094c518e02 0x31b63bf872c98cb 0x335a63ec48d18b9) (w 0x1dfc5aa4c838efe 0x32e6320872c993b 0x34ec3b64cbb9286 0x14ac23e853d19e6)))))))) (q (q (q (q (q (q (q (w 0x13428286f70a5e 0x30cc3b642038406 0x223c44c859b104a 0x1bd4101857b0e96) (w 0x1df40e086c10dfe 0x80e28286f707ee 0x14ba619c3630de9 0xd9c419847d0202)) (q (w 0x1bdc4c4891706ca 0x1cb45878c1e9997 0x6c4194b0f8d8e 0x11f423b801919c7) (w 0x267c58780d70a5e 0x1bd4674873f0e76 0x1c1c37f8b551996 0x14140e0877f0dee))) (q (q (w 0xdc413b872c961f 0x22644128a951a86 0x1dfc36086c70e96 0x31f41fb8b0f0af6) (w 0x2d544f542778bca 0x1c0c3bf8277161f 0x30ce39f8c3284ef 0x31f63bc8b551361)) (q (w 0x279a13bcc5104ee 0x33ae3bd8ccb96aa 0x9de13b8d119376 0x356268dccb7143d) (w 0x34de13b8c831602 0x34ee4de875f1375 0x51a13bc2771a6e 0x2c2c01c885319e6)))) (q (q (q (w 0x2a841fe867317d2 0x1bfc41088930882 0x1c0c4a283f70ef6 0x1c1c4968705127e) (w 0x273433f868a99e7 0x82c06b8be90406 0x33cc51f837106e6 0x317434d87f10c52)) (q (w 0x1b1c37f86330b9e 0x3144096836f078e 0x1414383892d0382 0x179437b8705127e) (w 0x1c0c4a2893107ee 0x80e498877b0e5a 0x250c345ccb9126d 0x25043bd820319e7))) (q (q (w 0x110a101c2771262 0x1cb46b0827784f6 0x7043bf80e3162a 0x2d9c3964d3799be) (w 0x1b1c1fb8d369a7f 0x24f269bc77f0406 0x34de1018d3700da 0x594319847b1691)) (q (w 0xf8c396863f1106 0x88c1b1842b1a26 0x266c4a789bd0e7e 0xfcc1fd820b0436) (w 0x310c085877914ca 0x26dc498898301c6 0x1c1c1018c511a6e 0x11ee32389e68407))))) (q (q (q (q (w 0x80e1018d111281 0x1ad424284ed0939 0x127634d864b18ba 0x34de2468c5d1429) (w 0xdc26b5c69b1419 0x2d544f24bb7976e 0xe844c44d6d8e0a 0x192c3b4862916aa)) (q (w 0x2b3c247869b0bca 0x1bfc28285531526 0x229a6c7c5a90e0e 0x1cf4427895b1912) (w 0x2e7c3b48c010e76 0x1a6c3238057009a 0x28344c789e318ba 0x1dec38387031b1e))) (q (q (w 0x335a600c5a907ee 0x35b46008d8f8ef6 0x30061018c510ef6 0x307a4c6cd371319) (w 0x2d4a13bc6c704ee 0x2a142e789890d36 0x191c13b81b9131a 0x2cec6b0872d0af6)) (q (w 0x144c071877b07ee 0x1c0c1018c511802 0x174a13bc7070e0a 0x2d244c6c4f50b16) (w 0x1da439d873d109e 0x154c2a6869b173e 0x1c0c4df86ff0a0a 0x26e42d487071306)))) (q (q (q (w 0xd8c58f4b3b8e0a 0x6e41928c1e963f 0x1343598b531336 0x1b3c4de8c5d0d36) (w 0x38c00389b100ae 0x260c2d48b3b136e 0x1b1c13b89bf1372 0x1c0c1018c5106de)) (q (w 0x318a13bc7070e0a 0x1cec39e884f131a 0x153434d8b9f0ed2 0x251437f85050aa6) (w 0x16a4383892d0e06 0x31443828277127e 0x1a6c5cf46cf8406 0x2c2c59dc6d9131b))) (q (q (w 0x11a42fa86731286 0x1e644498bcb1542 0x2cfc31987fb147e 0x24f43bd83f70e5a) (w 0x24c44a2893f0d9e 0x80c381870504ee 0x80e36286c718a2 0x1bd43148aed1a15)) (q (w 0x10f42f2869b0c96 0x1b3e3bc8c4c84ef 0x9da5a9c701143a 0x1a8457642778a0a) (w 0x6c00888709803 0x1a6c5764c518032 0x1bfc13b8d369a17 0x1bdc38287030406)))))) (q (q (q (q (q (w 0x6400d846084ef 0x366623e84770972 0x9dc6d1ca8516d9 0x342c4c9427796a6) (w 0x80c13b8db39436 0x9de5a987070e06 0x80a6ddcd0b1919 0x2d4c38383771a16)) (q (w 0x1de468d877904ee 0x80c6d982770e06 0x9de5a987070e06 0x9dc5068d0b131d) (w 0x2d4c38387030406 0x346e008824284ef 0x1a6c34286870fe2 0x3736319860f0c12))) (q (q (w 0x1b64374836f0e5a 0x1de439d873d1b32 0x373e38387790c5e 0x19cc06b857b14dd) (w 0x18244658d270416 0xfcc3258ce70c1e 0x28444c989a70842 0x1c1c38282031b9e)) (q (w 0x366439f86d90dd2 0x2d4c13b873b0e7a 0x232c6d18a1a9197 0x1c1463248cb8e06) (w 0x339e3bc8cd694df 0x15c09982671841 0x326c4f381b9170e 0x1f0c5268c0f12be)))) (q (q (q (w 0x2d3c1b887fb0ff2 0x269c210821b07e6 0x339c4c98a191602 0x1c0436186c70dfe) (w 0x1cfc37687070406 0x9de4658b5304ee 0x9dc50d875f143d 0x23a13bc7031196)) (q (w 0x246a047c28105e2 0x1de466f427784ee 0x262213bc2771412 0x1de45aa89eb1a16) (w 0x1c0c6d987070e06 0xa9a140cb530e0e 0x183a153c7790bf2 0x11a43f886851a36))) (q (q (w 0x1a6c3258c9b093a 0x6e43d887991796 0xfcc5368c1f0ff6 0x269c210864700ae) (w 0xa9c50d899313ce 0x1b6439f873b0e7a 0x1b1436382810dd2 0x38c383870306de)) (q (w 0x1276101827716a6 0xa0450c873f054d 0x80c5a9849d136a 0x6c00e427784ee) (w 0x21d2140c0190022 0xa9e00880190036 0x10845768d7d0d42 0x1c0c37f8c8d142a))))) (q (q (q (q (w 0x187c1d6449d8e0a 0x131c04f8b0b024a 0x28522fcc4f50996 0x154c529461f9b76) (w 0x26d619c8a749197 0x215c23e8d210a59 0x1bd41b383650c96 0x1bfc37b85050aa6)) (q (w 0x285c1f885e517c2 0x27a529c7010e0a 0x18fc4d64b5384ce 0x27d2610c3f31532) (w 0x15c610864b0cfe 0x168c16e89ed0c8e 0x2f842ed85d509da 0x1c1450b83f10bca))) (q (q (w 0x11a413e4ce78e02 0x1fe43cc87971796 0x1bfc6108b3f0ff6 0xfc45f086c50d8e) (w 0xc4a13ec0570e02 0x27d404f839b0d56 0x326c53082c1168a 0xfcc1b28b210c96)) (q (w 0x26b437a815f09da 0x274428585790bae 0x15c13e82dd0b46 0x238c37f89ed0c8e) (w 0x285c1f885e517c2 0x294c50780070e0a 0x9dc0ef87010876 0x26d44d642c18406)))) (q (q (q (w 0x238c1f98a9908a2 0x2f2c2348b0a8627 0x1fec3cc864b0d0a 0x77c1608313167e) (w 0xfc45f086c50d8e 0x9dc5298a0f0406 0x1a1416e42c18e02 0x1af435f85a30d2a)) (q (w 0x192c1a284f914c2 0x2d4a1cdc8e3059e 0x15e41d68a6102be 0x4c416e810d0b46) (w 0x1bfc4f6805704fa 0x285c1f88be111c6 0x283c07189270e0a 0x90a13ec70114a6))) (q (q (w 0x34b426d86130062 0x192c64d868509e6 0x27b402b8131021a 0x1e645e5846904fa) (w 0x1b7c36e87fb0f86 0xe6c18982c1167e 0x38c003892703be 0x1b143638a53141e)) (q (w 0x9dc101843b06de 0x1c1450b83f117c2 0x232c67342438e02 0x154c36c81df0b1a) (w 0x9f63808705142e 0x9f42ed84f9059d 0x154c49381df0b1a 0x1c1450b8be111c6))))))) (q (q (q (q (q (q (w 0x64c63a427d8e02 0x1f0c18b831d0262 0x307c10b87fb0fc2 0x326c54c8965167e) (w 0xe6c4f6864700ae 0x38c003892703be 0x285c121827d141e 0x280c5f083f10e0a)) (q (w 0x10ec38086c711c2 0x64e13b85b90406 0x34244ee858b06d9 0x49c53b80cf0f06) (w 0x1084212841b0846 0x2b3c2a686f7165a 0x1542121c5530b52 0x187a13ec05717fe))) (q (q (w 0xb063828703165a 0x90e4c785050485 0x80c13b82c10325 0x29dc530809e8583) (w 0x108c64688b70b52 0x64c1608421084a 0xb06383820304ee 0x1c1424e858b140d)) (q (w 0x2cb421082428627 0x1bfc16080070626 0x64c21d812d06de 0x90e383820304ee) (w 0x64c160c7031a6d 0x366469343138e0a 0x29dc2eb43178aa6 0x229c3528b4f0bf2)))) (q (q (q (w 0x16a43b48a0d131e 0x1f0c13e431d862e 0x29b43fd848f13d6 0x1a6c13ec5a91356) (w 0x1c0437f831d01c6 0x1b6437687070e06 0x1cf439d873f0dd6 0xc4c2d487690486)) (q (w 0xc7610182770326 0x154c6cc81070a59 0x24721cdc58b0b1a 0x1c1cd88a70b1e) (w 0x4b41b78313063a 0x1b6413b82030876 0x90c39e873b0dd6 0x1c2eb43138326))) (q (q (w 0x29dc46584f5131e 0x323445b8bbf013e 0x1d7421084250846 0x90c39d873d0626) (w 0x80c21d81930e0e 0x30845ab419384ee 0x1b1c06b852908d2 0x90e3808be10d86)) (q (w 0x303c02b808f0505 0x1f0c3cb8a4d13da 0x90c1ba87fb0ff2 0x280c47086c30d8e) (w 0x23e38086430436 0x1f0c0dc8bd513d9 0x1b1c1ba87fb1a1a 0x1c1450b85530436))))) (q (q (q (q (w 0x77c2ed42438e02 0x35c2948927098e 0x285c2a982dd0486 0x1eba121c7010e0a) (w 0x17542e981b909da 0x121408689ed00ae 0x90c2d18b890a96 0x1bfc2828553011e)) (q (w 0x1c1450b86430876 0x64c61a408f8e02 0x79c57142438e02 0x2f84471808f059e) (w 0x1c043828a170aa6 0x23c2c68926811f 0x80c3808a210486 0x3002047c19304ee))) (q (q (w 0x1a9453b42438e76 0x16a42a988cb188a 0x1ac465a43138dd6 0x29345a78ae90bfa) (w 0x1fe4376869b09e6 0x1b0c36383751b76 0x90c15386430436 0x35f43818a15191a)) (q (w 0x2e3a18ec7050dfe 0x2d3c4e686b104ce 0x1bac34d8b7316e2 0x12346dd86ed0db2) (w 0x90c153831d01ae 0x1c046468a151426 0x1c1438186ff1afa 0x77c189810686eb)))) (q (q (q (w 0x1cec3c1854d15ea 0x2cb428285530ed2 0x4b41b783750b52 0xc72083c6ff1afa) (w 0x1c045098a0701c6 0x16a46e943138e0a 0x64c0838313063b 0x121613b8203011e)) (q (w 0x1cfc37586ff04fa 0x1c0c0838313165a 0x80c13b8193011e 0x38c2428a0c84fb) (w 0x64c381810704fa 0x41e1018277011e 0x29dc13eca611635 0x1c1c64688b70b52))) (q (q (w 0x23c08384210846 0x281a083c20304ee 0x2a4a189c70506ea 0x271c008801908c6) (w 0x35ac1bac58b0aa6 0x16a459687690e76 0x1c0c37f8d7d0626 0x1d8a189c43b000e)) (q (w 0x12161ba873b0d42 0x265c4c785a90b0a 0x1c1898421191a 0x23c08387030e0e) (w 0x10ec37f82770326 0x2c8415c408f8406 0x13439e85b118c6 0x192c68582430ed2)))))) (q (q (q (q (q (w 0x24b4210869b18ba 0x2514382893f0e0e 0x80c38089470e06 0x25043bc8cf3011e) (w 0x24b4210831d011e 0x1c143838945127e 0x80c04789470e06 0xd9c6bb408f8e02)) (q (w 0x36643a182be820f 0x35cc104860f0616 0x1504091866308c6 0x41c37a86290cd2) (w 0x98444d864d16d6 0x179437b8be1011e 0x285c28286ff07e2 0xdc20c9c7010e0a))) (q (q (w 0x37c06c896508b2 0x35841238a3714c6 0xeb41fe8441103e 0x2dac0838c290326) (w 0x238436086c70dee 0x7043bf8a0313b6 0x984326889b1382 0x179437f808f17c2)) (q (w 0x283a101c70107e2 0x1c044e0820300da 0x28744e0877f17f6 0x2c422a42038e02) (w 0xd0414d8d9100c6 0xed4130812d0c9e 0xfc45f0808f0406 0x208460c812e8407)))) (q (q (q (w 0xdcc3fd8a3f0f86 0x183a13bc6c70dfe 0x97404f43139b32 0x1ecc32b83d088b3) (w 0x13142be8b97156a 0x1d243a5819f05e6 0x224c0978d430882 0x1540a187c31042)) (q (w 0x307c3f987fb147e 0x1c0436086c706e6 0xf463be83f70382 0x127613081071135) (w 0x136e21583630759 0x18aa27ac1650501 0x3234130850b891a 0x1bd22bec64f0d36))) (q (q (w 0x19342f28b6b093a 0x193c34d850a8bf3 0x80c2be808e8a17 0x195c262867c8afb) (w 0x1d243a585630592 0x298c1e683cb06e2 0x207440f8143146e 0xeb44d483fd0882)) (q (w 0x248c5ef854109b6 0x1b1c37f89fb13a6 0x187e28283f70d82 0x298c23885f70e91) (w 0xeb41fe8441103e 0x277c48b8bdf0a82 0x1bfc32088c51386 0x14141fb877b0d82))))) (q (q (q (q (w 0x35c30f872d0382 0xfdc3bd81c104ee 0x279c65c8a1888e3 0x1bc42f284710c3f) (w 0x18a46aa862b0db6 0x15f43bd86ff04c2 0x80c34d808f0c9e 0x2b541b582ba88e3)) (q (w 0xaee39d89dd0cfe 0x366429e873d1855 0xaec6f485030a56 0x1fd4314825b110a) (w 0x179462e824717ae 0x140e34d864f0a0a 0x140a32bc77b1971 0x35c32b89950dee))) (q (q (w 0x262c486898907a2 0x11c44c988b5130a 0x80c04786ff0afa 0x2772238c7070e0a) (w 0x14bc6cc85038e76 0x166c2d7888f0af6 0x1b0437f836719fa 0x36622bec6f70a0a)) (q (w 0x183c37a8ce90cde 0xd942f482270412 0x2f5c2be887104b2 0x195c50f86f70ca2) (w 0x123c4f583d101ae 0x249450a81c10a0a 0x237450d89d713fe 0x1dec1fb8471132e)))) (q (q (q (w 0x1c0c101808f0dfe 0x2faa1e8c7070e0a 0x984238c64d0bca 0x15f465c89bc8afb) (w 0x26fc4c187791362 0x1c0c38383d11376 0xf46101808f0dfe 0xed41d286ed1b75)) (q (w 0x1bfc64682610842 0x15f61e88203011e 0x9843168d91020d 0x1bb468546638de2) (w 0x10841da83a50cfb 0x16bc1b646b184c2 0x23c37f86b086db 0xdb61b687628f2f))) (q (q (w 0x19fc1b6873d177d 0x1a6c65782b910fa 0x1bdc3fa8b870682 0xdbc37f864d0bca) (w 0x26221b6c707116e 0xdb43d7c9951972 0x23c3bc8797121a 0x1c1c2be83d10406)) (q (w 0xdb4358899286db 0x80c04786ff0e0e 0x1c1450a436d87a2 0x12c2cf457d8e06) (w 0x31820d5c3b50356 0x1c0c38389970842 0x80c04783d106da 0xf461fb89b686db))))))))) (q (q (q (q (q (q (q (q (w 0x1d1c19a806f193d 0x266c4a7889314ea 0xc941fd820b169a 0x42c2c08c130ef2) (w 0xdbc36286c100da 0x1c1c5638a65011e 0x167e1b683d101c6 0x2c00a806d1105)) (q (w 0xc944cd406d8026 0xf44036859e864b 0xfdc192406d86da 0xf461b7873f064b) (w 0x2e5a036c20300da 0x294539459f8342 0x842e08441092a 0x2c54527872d0886))) (q (q (w 0x23c138877f0382 0x28fc410885f0f86 0x2cfc3fd87991796 0x263c010c6c50d8e) (w 0x1b4383836d1306 0x195c2388a0a8f2f 0x984621802113c6 0xdb4101808f0dfe)) (q (w 0x26fa3cbc79700da 0x1b43cb8a0d0042 0x26ea010c70306da 0x17944e2406d87ee) (w 0x193c34d862913ce 0x286c4c9826100da 0x80c04786ff0042 0x86383870306da)))) (q (q (q (w 0x1ac4057c0af1219 0x1bfc04782030042 0x2c43842038e0e 0x6ac4d546b18026) (w 0x38c61f892507e6 0x80c50689971436 0xdb438187070042 0x26e2010c08f0dfe)) (q (w 0xc920d5c70507ee 0x10ac596420386de 0x30a41e881ab0406 0x2b1a0d5c0210e02) (w 0x18c20d5c1ab0e0e 0xc5a101c6a10bd6 0x19a452185a30736 0x294c37b81930c52))) (q (q (w 0x27b45ad864d0bca 0xdbc37f85530a0a 0x23c1308021025a 0x1c043828a1711c6) (w 0x6ec3da88388327 0x9dc05f8d450262 0x1b7c6b98965092a 0x1824309860d13da)) (q (w 0x19cc2fa8a210bca 0x224c5e58aa108d2 0x15fc31987c30f32 0x1cb43fd8a3f0b06) (w 0x283c0718b3f0d96 0x2704382877b0326 0x1b1c37f89db1406 0xe3c0d587010d8a))))) (q (q (q (q (w 0x2e7a0c9c08f04c2 0x1a6c31541bb87be 0x16141ba42778c9e 0x1fc42f58d81062f) (w 0x154c282854d0c52 0x23c13086ff0c9e 0x1414567869b0042 0x8428585a90aa6)) (q (w 0xc960c9808f04c2 0x284a1b6c48d0c61 0x2f2c55085f508e2 0x1fec51f87991126) (w 0x281c3bd8b3f0e5a 0x23c36286c70dfe 0x193c0dd43758e0a 0x23c01083750377))) (q (q (w 0x23c130869b0dfe 0x256423889bc86eb 0x2cfc3fd87991362 0x64c1928375136e) (w 0x1b1436386ff04c2 0x2efa0c9c1ab011e 0x1bd46748d050e76 0x2dac44280cf0192)) (q (w 0x2652067c5050dee 0x188431180cf1972 0x2a4c4c48a9d04b6 0x32342d486ff0aa6) (w 0x1a6c0dd43258e0e 0x260c3bd83250377 0x23c37f8707191a 0xc960c98be10042)))) (q (q (q (w 0x2a843398b3b0c11 0x23c32685e50ef6 0x260c6468be10042 0x2f2c2348a3f1126) (w 0x6ac59f87fb0f32 0xc94383898f0d8e 0x26221bac6c50326 0x1e641ba899512b2)) (q (w 0x1c1c4c78b3f0ff6 0x1b143638193064a 0x123c54941938356 0x123c67e43258aa6) (w 0x184c11c822710e2 0x2f2c55084690ce6 0x28fc31987991126 0x283459f872d0ff6))) (q (q (w 0x1b1c37f877b064a 0x16a40d5808f0d8a 0x26fc01083f10afa 0x64c3818707132e) (w 0x16a437f832486eb 0x64c01083f10afa 0x1e644ac89ea864b 0xc945068b3f0ff6)) (q (w 0x64c3818375143e 0x64e36286c70356 0x10841da87fd0ecd 0x16343c141ab84c2) (w 0x367a192c55303be 0x6ac1d183a50b5a 0xdd61308421076a 0x2f6453b833f0f29)))))) (q (q (q (q (q (w 0x2ed4493433f9b26 0x64c5f0839b91c6 0x32321e8c701011e 0x24321bac6ff06ea) (w 0xccc5144325864a 0x26044a5890d0836 0x16a40d583f307f6 0x16a40d5832487bf)) (q (w 0xf44010812d06ea 0x1c1c37f808f0326 0x256463b8994864b 0x263c59f87fb0f32) (w 0x6ac4c483df064a 0x1b1c37f83750b52 0x1c1c047812d0d8a 0x6ae0c9802107a2))) (q (q (w 0x20ec37686b1067d 0x16a421083b50ece 0xf440d5857d132e 0x840c987030e0e) (w 0x23c2010c6ff011e 0x19145d4408f87ee 0xd414941938d86 0x35ec0a782e10357)) (q (w 0x193453c432580be 0x34d41708148867f 0x9841d183a90cc6 0x14521bac05f0772) (w 0x14521e8c6c508da 0x2a545a68371130e 0x16043a588991126 0x1b0436389e713c6)))) (q (q (q (w 0x16cc3b643df8d8a 0x6f60de81c28c1b 0xe9c133811b013d 0x70e6ca884f074a) (w 0x188636186c716ad 0x83a311c21b08da 0xdcc1b8802501ba 0x1ac01d420f8d8e)) (q (w 0x213c54346458472 0x213c66046699b2a 0x99431646a1813e 0x1b2e39e8d988d63) (w 0x2ee35a80bb0d6d 0x155c2d4848f0a91 0x1d742a54549823e 0x1e5e37686eb074e))) (q (q (w 0x1ece360877d1af1 0x372a3dac01117b5 0x6c42d47e19546 0x23f23f8c0110032) (w 0x27a3fec8ed0e22 0x18404f48cb83aa 0x4760a68153023a 0x27a4acc019110d)) (q (w 0x16bc3b1498784be 0x193c6a349b58e7a 0x1d8c29e8626938b 0x7840e7809e938f) (w 0x27d6075846293a7 0x2bea267c4cf0b25 0x285636383f3197a 0x1db2514c73f1a25))))) (q (q (q (q (w 0x14b2527c73d0b5e 0x1f143a44a539b32 0x29962d8809e8f8b 0x36622a7c73b0a9d) (w 0x1bdc296852b18aa 0xeae13083aa94e7 0x2c84376811b160d 0x11f45bc4aa39a16)) (q (w 0xee413083a295ab 0x226c08383a895d3 0xea41b2885695eb 0x1c046264afb97c6) (w 0x9841ba8af4960f 0x313c1f64af58772 0x1bfc3258af5128e 0x285c5f0811f11c6))) (q (q (w 0x270401089050e0a 0x190c6ac4af58e02 0x2bd451089c1162b 0xdd457d4af58e02) (w 0x238c1dc82610c9e 0x2bd44a34afb823e 0x24145f086ff15f6 0x1c043828a170042)) (q (w 0x272407389269677 0xedc5d881070752 0x285c5f0811f0dfe 0x1c0401089050e0a) (w 0x41c4e483a896a7 0x47c37f8d6701d6 0x1c043828a1717c2 0x2d40038b829393)))) (q (q (q (w 0x283c0a8843b00ca 0x5345a982711392 0x2cec08f83b71af6 0x844828705142e) (w 0xb3a032cbe10e02 0x1944a38ae900c2 0x285c08f88e302a2 0x241459d83b70e0a)) (q (w 0x1965f087010042 0x28744e4c64716d9 0x285c03289ed0aae 0x1c0401089050e0a) (w 0x36dc0d5885680cb 0xea4167836500c2 0x9841d58ae917c6 0x2cec1db8065128e))) (q (q (w 0x2f8408f88e30dfe 0x844828705142e 0x99c56f40658e02 0x2bd40d5c3b713a6) (w 0x1c1450b811f00ca 0x2f84010890511c6 0x2bec4a340658e02 0x2f844828a1700ca)) (q (w 0x1c1438080210dfe 0xeae5aa88f480cb 0x2b7e01088ff0efe 0x33fc18c820f1811) (w 0x83e36086c707d6 0x18a43b483a10f2d 0x16a434d864b173e 0x19437f85e515be))))))) (q (q (q (q (q (q (w 0x9c41b783c711e2 0x1c1c476870511fa 0x2b7c47847978042 0x23c1b84adf8042) (w 0x2bd601086c7152a 0x2bd4434819311e9 0x1e5c48082710b2e 0x1b6457541938042)) (q (w 0x1d2c34d857b173e 0x23ec282808f0ef6 0x2bd444c8adf0326 0x1e5c48085970c86) (w 0x1b0c36088f111fa 0x9c403287050042 0x19438282c0811f 0xb0637b8ad48327))) (q (q (w 0x1d745398d2d13e9 0x152c08386f50e76 0x1bdc2f2811f1ace 0x18bc2cbc5050582) (w 0x1dfc38386ff00ca 0x1c1c37f85971326 0x337a3cbc08f00ca 0x64c3cb8a090efe)) (q (w 0x260c2cb89b68f2f 0x1c1437f87971372 0x1e5e04780650e0e 0x1cb4319864707bd) (w 0xf7e3bf85130bca 0x1a1c0a580b50d71 0x25540dc809f0b2a 0x1fa4447826701ae)))) (q (q (q (w 0x1a6c2c086291862 0x1b0437f86330c8e 0x16c439685e500ca 0x1b742a6854b0b36) (w 0x47c37f877f07be 0x23c1fb8ceb00ca 0x18ba0a5c7970326 0x264c3bf854b8e0e)) (q (w 0x26ea0a5c7070296 0x52e0a5879798fa 0x14a407bc0f71235 0x11a4449874b0af6) (w 0x86c1b88621147e 0x2c0450c8a090ef6 0x9c436086c71906 0x1fa60a5808f07ee))) (q (q (w 0x86c310846d13cd 0x86e6418b011432 0x86a4fac15d013d 0x1fa40a5827107ee) (w 0x31920a5c14b1a76 0x1dec6b641938326 0x2b3c375898c8437 0x29ce2d4811f0fd3)) (q (w 0x6a10dc0650436 0x18ba56ac73b0e7a 0x23c0a5821b0ef6 0x29cc4c1421b8e0e) (w 0x23c0a5821b1372 0x23e03287070e0a 0x26e4508877f0325 0x191c311414b8e0a))))) (q (q (q (q (w 0x64c69b8a128327 0x156450389e507ee 0x844dc88fd0296 0x23c03287050e06) (w 0x64e01083aa8297 0x209454a80a1041d 0x2264698884f0286 0x1ecc359876d111a)) (q (w 0x270c4ef869b0a7a 0x191c2e78c37118a 0x9c403286ff0c66 0x1b64396814b011e) (w 0x155466f85e507be 0x23c1fb81930296 0x335c383862f1996 0x23d20c9c7970ef6))) (q (q (w 0x64c2ab88f1189e 0x23e010808f0296 0x52e008801b12b1 0x8447f8ad916d9) (w 0x83e2aa85968327 0x86e0478dbb00c9 0x9c41b78dcd16d9 0x1cf439d86d90dd2)) (q (w 0x1dc48f43ab80ca 0x29ba03bc705000e 0x1dc50384790756 0x2f040f082650956) (w 0x2df41d282a7022e 0x1cfc39d873d0f4e 0x1bfc508821b0dda 0xedc61c843b0e0a)))) (q (q (q (w 0x19404784210326 0x86e33e87a680ef 0x1bfc2108077023e 0x152c0c9808f00ca) (w 0x64e3bc88fe80ef 0x113a1d5c7791421 0xedc61c811f0356 0x64c04780650842)) (q (w 0x1c1403b83ab0042 0x1de38380771bc2 0x30e40f28aa308a5 0x342424241ab876e) (w 0x7943c18007131e 0x323447685a90aae 0x10ec38380210dfe 0xeae047806500ee))) (q (q (w 0x10840d5831d11f9 0x8404780770756 0x127203bc0650e0a 0x1b7c3788261067e) (w 0x359c07d8462811f 0x2faa07dc11f0aaa 0x87c4af41ab8c66 0x11b442786210872)) (q (w 0x279c00e8a190016 0x984032806d1412 0x1bc40d5872c80db 0x1dfc50841ab8752) (w 0x1dfc4a0431d9372 0x193c1ba433f9262 0x1b43bf88830016 0x1bcc1b2808f01f6)))))) (q (q (q (q (q (w 0x2ba41d48be30dbe 0x47c19f83b904c2 0x1dc38286ff063a 0x29943b3406d8e42) (w 0x142c032408f974a 0x1c1403b893f04c2 0x1b642cd8af681f7 0x124c30785bd0dbe)) (q (w 0x14545b6820b08d2 0x2a545a6885f06e2 0x160444c8893112e 0x192c62e893d0f66) (w 0x1b1c37f85e5041e 0xfdc49b811f0d8a 0x1dc032802111ce 0xc7603b89371976))) (q (q (w 0x37421f81bd0881 0x28540a1882501ca 0x160444688991862 0xfdc36086c70f66) (w 0x24f41078cf281bb 0xff4215892f01ba 0x239c03286ff063a 0x22a449989390042)) (q (w 0x108410d40e580ee 0x250408f80e51262 0x19401086ff11ce 0x11c2072c0fb00ee) (w 0x2db20dec0650dfe 0x240447a820f8c82 0x98401088ff037a 0xee40d541bd81ca)))) (q (q (q (w 0x19437f81bd023e 0x396072826101f6 0x108457487791281 0x3940c9806d023e) (w 0x1dc032802101f6 0x3ac15d8a5280db 0xb0437b8885048e 0x19343fa85550a0a)) (q (w 0x1a6c552825b0bca 0x16f436c832681cb 0x82c23484930c1e 0x2d3442f83710a2a) (w 0x22644498897152a 0x3944c787b30b02 0x19345b6869b149e 0x1de436286c70bca))) (q (q (w 0x23b403b892d1312 0x1bfc0328c8d0042 0x1b44c18ac71326 0x83c4c440eb8e0e) (w 0x6ae383806d1326 0x33c07285af1539 0x179464687070aaa 0x1a6c552825b0c9a)) (q (w 0x58406a40cf8dfe 0x221436f86dd0232 0x82c23486450c1e 0x2ca41b8851500c2) (w 0x260454a8b4d01ae 0x226444984b1121a 0x263c3d9858101ba 0x1a6c552825b019e))))) (q (q (q (q (w 0x179432680eb07fa 0x260c56381ab132a 0x22d436286c10d8e 0x1de445b898b130a) (w 0x844768077125a 0x264c37f8065191a 0x2efa067c70700da 0x32bc15c89b50cfe)) (q (w 0x1bfc326869b0682 0x1b44968c8d00ca 0x396067870700ee 0x9244e380350239) (w 0x17ac3408423053a 0x114c27d80b50e76 0x369c35e89b5177e 0xd043278caf0572))) (q (q (w 0x33c1e080e50d36 0x3234476892d116e 0x841b786ff00da 0x1b603b80650e0e) (w 0x47c2d485570fd1 0x1c1401088e7127e 0x2d6036807700ca 0x2d407d82610375)) (q (w 0x2d637f806500da 0x1bac1868b99013d 0x26340dd87910ed2 0x155c2d4869b0c9e) (w 0x23b449688b7019f 0x1dc03680b5191a 0x1c1c01086ff00ca 0x1b62478d6680cb)))) (q (q (q (w 0x26fc4a2877f161d 0x145203bc0650e06 0x2d3437886df1b5e 0xff4449820b074e) (w 0x160406e87b3142a 0x275c46e86c50ca2 0x26ac1f5877f13fe 0xfc408f83b9163e)) (q (w 0x1dc0368a0d137e 0x844818707132e 0x1c0c03286ff0afa 0x1cb432089ea80db) (w 0x1b450f89bf0efe 0x9aa036c0650e06 0xd9437683a3087a 0xfc421087a7076e))) (q (q (w 0x15f408f806d0dfe 0x1c1c4cb80211206 0x23a03bc70300ca 0x30e4376807715ce) (w 0x1b421083b70f4e 0x240c08f83f10dfe 0x1c0c38389970042 0x265a036c0650afa)) (q (w 0x240c2be87070a92 0x1b450d83f10042 0x3242010c0650e06 0x1ac2032c0f1020a) (w 0x8d46cb406d8bda 0x252203bc6fb0712 0x222a047c3f707f2 0x2a7c46840b580ea)))))))) (q (q (q (q (q (q (w 0x2872022c041008a 0x270206ecb251736 0x37606e89bb16de 0x2202072c6410e45) (w 0xc6c22140eb81e6 0x3a407c888281f7 0x6f62ca82e88357 0xeb41f0830704d5)) (q (w 0x91e2ca82ec8437 0x9261d6820107c1 0x4c0b08c8b013d 0xc3605181c48577) (w 0x91a18ec3071b8d 0x2eb467c43278d0e 0x904116801c867f 0x30e422c83a28757))) (q (q (w 0xfae0e488ca87bf 0x10e603081d50291 0x27a21ec4651139 0x3cc21c81490392) (w 0x8d4445445980be 0x8d44414471844a 0x2da41494479844a 0x89411a801c890b)) (q (w 0x142e19a809e893b 0x41e379810717b9 0xf4a2a4c1f91921 0x2c60a7814d0162) (w 0x24822a5c71d023e 0x15dc288459781ea 0x1b3436486828aef 0x365c01c852c8b7b)))) (q (q (q (w 0xec2b784ce8b9f 0x133e03a818f030a 0x26ea2b7c31b1a5d 0x120a310cb6f1736) (w 0x90443846238066 0x8ec1c5462f845a 0x5846df80188c8b 0xd746e8467d86d6)) (q (w 0x1ac60d6816a8d07 0xf9a359c3ef1299 0x2c32358c3e10d62 0x2a42e146c988f6) (w 0x1c8631a8c028d9b 0xe0a3cbc0f51235 0x343c69347a7845e 0xe2411b80768fd3))) (q (q (w 0x1fd637d8d9c80ef 0x22761b080e90711 0x12741c148cb803a 0x24ce31d89e6925f) (w 0xe0a4a6c77f1669 0x1624acc0f90482 0x1e7e2cc80598f3e 0x4d23bbc7771719)) (q (w 0x208c220405180a2 0x261617f86b89047 0x270e1ad83b1070d 0x88c07680ff10a5) (w 0x12124e3c9071252 0x33bc1c344859b52 0x27fe1ad83b115ae 0xc9a50ac30b14d5))))) (q (q (q (q (w 0x384028423f847e 0x3fc076846680a3 0xc9e111870b1112 0x248c4b082231b09) (w 0x1ede02087b69113 0x145a527c7ad0e59 0x252c4868223081e 0xd741c589c70762)) (q (w 0x1eb63d68d5894a7 0x1882532c0330901 0x8b45a046218876 0x8ec114885294df) (w 0x8d441e4a739252 0x29ce539822f044a 0x218254ac71b17e1 0x28b254ec907046a))) (q (q (w 0x15fc3a54a9f8c7e 0x2b1e11788449547 0x119a56cc55716c5 0x39c0754adf83fe) (w 0x2b9e36e8bdc81d7 0x36e2575cdc51a65 0x56c06a4af59a6a 0x163c0c741218242)) (q (w 0x2bee076851695ef 0x243420785171849 0x19f43a08018961f 0x2cee2c3858f0cfb) (w 0x1bc57287430cf9 0x1d0c6894b4180f2 0x58459d818896a7 0x10e0f9804296af)))) (q (q (q (w 0x3fc43a41f38796 0x2dbe1eb818496b7 0x2de66d580790cf9 0x8ec1be88851676) (w 0x24344a58223161e 0x6240ee8ae496fb 0xdf43a181650b0e 0xd741118b0f16fa)) (q (w 0x338a1bec94b116e 0x2cfa5bec0190022 0x19cc35a4b3f8696 0x2e2638e8bba9707) (w 0xd6c10d8c1b1ae1 0xc3601f830c8437 0x2f325c6c6f91929 0xefc5634b8f8b1e))) (q (q (w 0x1be441d8da4958f 0xec462083830dae 0x1d457b4b99845e 0x49404f4b9b977e) (w 0xd441b94ba58092 0x2ea61ad8c7286a3 0x2112311c4d30c45 0x1c6c0364845877a)) (q (w 0x80e389820280db 0x2c7a2a7c7130a9d 0x1c5c26d4b1f8e2e 0x26d638a89b489b7) (w 0x3aa537c6f914dd 0x8446140eb81ea 0x2eb638b8c329187 0x2d1a5d8c3bf1b85)))))) (q (q (q (q (w 0xd9c0904b4786c6 0x6ee38a81ba8243 0x70a331c6e70cc5 0xee433441c38e36) (w 0x116600584588cd3 0x1c9a11fc00b047d 0x843944bbb8042 0x19e13880669783)) (q (w 0x36c25e6c3f51add 0x88c6e44bd58472 0x19637d806497b7 0x33a1bac00b06e9) (w 0x1c6c2fc40cf8e2a 0xc9600583248bf3 0x30522f0c45f0bc1 0xd941244bdd8e1a))) (q (q (w 0x18e631c87288493 0x121203bc6fb00ed 0x1c4436a44859b2a 0xae049802a8dab) (w 0xdd2334c7170cd1 0x1bdc2fc43758e36 0x18e638186388bf3 0xaa1bec37d1219)) (q (w 0x14042b3402b895a 0x1ce40f984a88a03 0x6c64841f386a6 0x34c2bb45678022) (w 0x15de1d88b4281a7 0x1ce61d8871b1b05 0x21fa5a1c3b11529 0x19640f986910fb2)))) (q (q (q (w 0x12a45ae875505fa 0xd4c52b8143154e 0xbf6380867483e7 0x19d631d863513d1) (w 0x21fe07c82410711 0x2d7608280f1110d 0x19f25efc7d10799 0x11825f8c5910b12)) (q (w 0x179c6f64bfb8072 0x30061118cc88bcf 0x1182601c623031d 0x149e2938a3b01de) (w 0x7251dca3b1aa5 0x318a604c0ef0202 0x4040c74c0f8b22 0x149e293852a9827))) (q (w 0x30661118cc90e15 0x3662610c3f91295 0x1a143044c2b8e86 0x1bc5b78afc9863) (w 0x19ec33b883e96df 0x1867 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,121501739647029),(4,14942159955973048942596),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(16,974901),(19,128654404575399),(21,340316931007193313763440874919893052563589),(33,10847144907794861588519),(34,1540348728224423943),(40,10330559509787811454981),(44,14462571634952765513732),(45,435807185773713845787870887989),(49,83572548509828),(50,619044376439724661944037318790),(51,66498742336049359281455145),(54,1044962120432017571),(59,534854480019640030567171694740),(63,14794640053176776130566),(71,98967589756989),(78,7121285486748617646214),(79,95668115996806),(87,12953501750),(88,609131788111892360949530804372),(90,64079451742694310860136532),(93,130857723297937),(99,126033542186047456325828627),(103,77077544409622788701364358),(105,117661972979867),(110,139653010686070),(114,70376663851081),(117,729669461565677620),(123,14295441557),(125,96718788228420167769858080),(131,7969961814379738636420),(133,436895896656183316),(137,10256777044239291965458),(138,12617996332616766644249),(142,4381532844222661455497714086346886),(144,7748456757111532191891),(147,819742003801809042),(148,963857191877664914),(149,963870386419859607),(156,70376663851049),(158,8449410519962276364451),(159,10805747849),(160,69219268305191571295502484),(161,3383611),(162,3547451),(163,74356870862036485904154771),(165,1053962173263577112),(171,1491071),(179,1391671665398423588),(187,869297544165146778),(191,1148524020402372778),(192,140203504943294),(200,777463219196383572383053914143),(201,123155503915032),(203,115457138711704186634117151),(213,7084364964907732607040),(221,9408879932815281823910),(222,8707642418995536167046),(225,77077544224957612397109392),(226,237708063293524588112805756934),(236,33551602663466231138893870),(248,74355727132375418844422291),(249,562167740377491012995884182697385478512680),(251,124825206662251983023669283),(257,1148547113099509926),(263,6778789961),(264,148379895306585960579731324446134734209028),(269,340323245347292954234041078001098510581912),(273,102815948365981),(287,1031419433027993733),(289,1148547113099468983),(291,8707642415697001283718),(292,75566940379785334338379926),(295,6912745513),(297,100616521982053),(298,10847144912193109426215),(308,819750800968704162),(309,1035923583082487970),(310,1035927981531660455),(311,1035927981531652258),(315,1148544911861424294),(318,631417430304242529850384187526),(320,1053965472738410592),(323,93394020850040255082283034),(324,7919444009),(326,1531274456545304595),(328,5172559200885515615945678212251782),(337,8449568151997353664669),(339,1053962173935091798),(340,6494042138999314997388),(342,1148555359705088183),(344,71032730632416633300484259),(347,9076834034239615418518),(348,130857454641328),(349,463042169349179571497212215443),(352,8449581680390569140357),(353,56221544649715656311455884),(355,517282373208651426170562980280448250691629),(359,869299743725060230),(360,12214861896),(362,119686534117683002794442758),(366,1144042962843959422),(367,6913040449),(368,105015240040582),(369,8523792488),(375,7084364974254185283648),(380,1067482317055287474),(382,8523677761),(386,9408965483613935558790),(390,29017097570010325697363977),(393,604185469892033728732838142116),(395,74357571995958167096451285),(396,96718788228420168709431337),(398,126455314186407),(402,534847829968333896031388483717),(403,70126146988706898839314566),(404,58337570675921678262050950),(405,70375522623529),(406,8560158545546373832856),(415,4990042272649342409390900605296790),(419,36875816549438196097187865),(423,14647012061241271173124),(424,1387141674135879699),(428,11584834533905108590618),(438,9076870067985174937766),(442,70126220757662196756037765),(443,1026920779188977705),(446,604182748148534446607990964268),(449,101167217803412),(454,609136323243927384943985213586),(456,1396149973036613654),(459,11437512780696078565398),(460,8523677751),(461,1144020420506493054),(465,855785096552431766),(469,8449617691592382103648),(488,12544321954009664102473),(489,74355727132375418508853392),(490,1148553157863235759),(492,9076798001593970114583),(495,57430765657765662059315344),(498,104466155389082),(501,783714856385847430),(502,17046626376),(504,17047535735),(517,9002880403315805626521),(519,1098977825887854739),(531,1040488),(539,7563944286425543966854),(540,55616823408919120069165201),(542,604181237950387018668943917188),(555,3286111874179291240596150509764612),(556,55617007930405251917725829),(557,6979854391),(558,186923151433795),(560,887298196832829572),(561,109412279795844),(562,950348591616016516),(563,1022406185653944452),(565,959372835784401053),(567,1012660644502643295159494787078),(568,7822234731705210650708),(569,65305221562288814459220574658107686918),(570,11953940561512800755716),(572,7084364968756828586048),(573,123152349528105),(575,125358554316997),(576,116561924366468),(577,125358017388676),(578,609122116668419432823647404168),(580,55616823422429918951276689),(581,179227241136199),(582,1753287),(583,1884359),(589,257522057164195006273020002312),(590,8264956589474239889504),(595,14942340130748496445506),(596,1396185707433091110),(597,923326993851793540),(600,38690127647600019186876436),(601,128101628428385),(602,986377388634980484),(604,128657491853447),(607,8449599694786998206597),(615,4543784690086724127251892030996613),(619,61963942288379895728021637),(621,1148520721598955670),(626,70375656841257),(627,869294245496037524),(628,8707655931444424056965),(629,9002835366218879410324),(631,815240602996326472),(632,1513262256791060496),(634,70730425507637967457575008),(637,123159329734800),(640,129661795582611912733138970),(641,77078097856988695796269234),(645,6530931123547442233478),(648,981902380739747986),(651,6715430083433273114678),(657,1098981125765111956),(658,1148524020200898694),(659,604181238061297200778131513478),(660,990910679573102740),(664,10330559516384881221640),(666,12618104422856248696902),(676,5071211541163288802656540727230596),(677,65289927187904619238072468),(678,1108004270019068039),(679,140203505017022),(691,5071211541165355067697819817230470),(695,11806492703664705478697),(699,64986773391292577327947926),(702,15436791927),(714,97318390186118),(715,1008905832602181728),(716,14499438098204019703812),(718,57430765657770610398552216),(719,2555818842243952729146609094492166),(720,12913288357932669026334),(729,1008928926708973726),(730,1144037465621479582),(731,1144036915530088606),(733,93393098625440303915671572),(734,37178453918299658996064292),(735,12987084341976450637856),(736,1585337444088799264),(738,869292046204256390),(742,105561035636777),(743,73752887684684622807212180),(752,250093812170447533423001124868),(753,1711438234326442044),(755,1099007517265797284),(760,1053968771944571042),(761,125358017388709),(764,75566387153117803982545065),(770,604185167217784900915444359316),(774,5172633493308538213648956292317342),(776,9003074083389556687011),(777,1062977070777794724),(781,8590778469),(783,125359359000672),(784,123153826103361),(785,15302434957),(789,1071984270166769830),(791,8486533697737938059366),(796,6913040425),(799,1058450378587562157),(802,9002826357370961166469),(811,6778593345),(814,124826092376219787239112746),(817,70126220762173494709846185),(820,9408663734191557648528),(824,1013431976714698785),(826,15301681255),(830,8043699253277296402579),(833,9002853382267797217433),(837,92367567495208),(840,1648378493627318318),(841,1648386740300070958),(848,631414406587574302241830600838),(849,9408965512754416304303),(851,1144045712696983726),(856,75565907348601459046580370),(857,837764093053476908),(868,1008876691718070313),(869,9408970009756571443397),(870,106390194929469981697769489),(871,139646433239081),(874,302086991478316143573624832025),(881,1112518865903722660),(901,1031427131153162388),(903,11437445230550093021225),(912,13208400242012121243718),(917,64878166155329),(924,8523220020303370723478),(937,14093889002893577470031),(939,9002835366219819065508),(943,6778789929),(948,140203706269886),(949,12885745728),(952,1031430429688012966),(955,8523620417),(960,14352044320389790793794),(961,9408852908468806017184),(962,14647012050793696116740),(963,619040748924423076706566578330),(964,14794766178158820032578),(965,14610172612439680614406),(966,3318039),(967,15089733908562725355524),(968,1071984269763879057),(969,316938342239774122232986730516),(970,9408708773487305949344),(971,12147957909),(972,3514709),(973,3547417),(974,193140408490553001469529890820),(975,1460496911638618596537382763282436),(977,3219725),(978,3350797),(979,828761848849703060),(980,1908864),(981,127243058301481241373081635),(982,12482781242),(983,125356540428342),(984,3514697),(985,14020061477706935050300),(986,631420150498008126055739801686),(987,212949262803023434589264822288),(988,9003002020299303198868),(991,3449113),(992,1098979476296278179),(993,3514649),(994,316949526279520746378428383268),(995,100065961246871),(997,8560118009301033877543),(999,3514711),(1000,3416379),(1002,10883930309550351187974),(1004,3350823),(1005,7932955736791659724953),(1006,1098978926540300436),(1007,3449129),(1008,36890519250726862565056394988616843398),(1009,3547433),(1010,1040481),(1011,3416365),(1012,604183656060523896177241505996),(1013,3547437),(1014,193133457167108237248782532614),(1015,3285297),(1016,1053967671761666148),(1018,64383085249239957564981382),(1019,121506639339669),(1022,963870386016935960),(1023,129207650459860),(1025,3449143),(1027,3547447),(1028,131403183644834),(1029,14499618272979467206722),(1031,1053968771944571045),(1036,3350847),(1037,6980034615),(1041,13023977812529536008224),(1042,3547457),(1043,3252551),(1044,3252549),(1045,3252585),(1048,89070240825423),(1049,89070240825416),(1050,126456052408487),(1051,1126004372998037667),(1052,14610298737421724516418),(1053,9076653869361651851427),(1054,774708206148550700),(1055,15053020595190753755202),(1056,1035927430970384486),(1058,869294244891959449),(1059,73752924434039987816964244),(1060,77077323026163812831330438),(1061,267426484283635825972804730948),(1062,117110337872019),(1063,1148522920622030982),(1065,756693807639068712),(1067,1144003375592931454),(1069,1026909785281298532),(1071,3514721),(1072,89070912028804),(1073,3416421),(1074,14056905430107817787460),(1077,1031423832416952468),(1078,1616842849465811012),(1079,3449191),(1080,1035916984536039526),(1082,963859390498111574),(1083,134705677983913),(1086,9408708775135029731462),(1087,73752924434039987816833157),(1088,810737003167514676),(1089,864780198695960640),(1090,819744202422255670),(1091,729666712316706840),(1092,68915671615550885360074796),(1093,954852191243370580),(1095,38690127670122965797142560),(1096,631419546219453162339865665670),(1098,316949526131933281338052157481),(1101,9076838541686392299686),(1102,9002839869818506780819),(1107,1053962173800874068),(1116,12483305530),(1119,65894279507321682803384404),(1120,8080516166485946712196),(1121,1396149973036736550),(1124,990909029164671124),(1125,4949462596045873596113318614958176),(1127,8117382639083049926789),(1133,1031425481885515820),(1138,631420754960805335682658869382),(1145,100066833465398),(1148,1126002723462176941),(1161,47152018080079915230937104),(1162,8707894651364685938852),(1165,156),(1175,67706635115482810118455392),(1177,123152349585504),(1178,135802438246554),(1181,96718788228420168709496880),(1190,6510092343),(1192,425883413369146834369548369936),(1193,1148524020402372762),(1195,28412966877252667945926681),(1196,1031425481885556869),(1206,62870636635070970534658181),(1209,1053962173263806516),(1218,8781713156155114905771),(1219,8523156962210663760006),(1222,1148555359436939479),(1230,837765198806908986),(1232,140204578537530),(1239,140200283398314),(1242,140203706245335),(1249,1098978926540431508),(1250,1071986469189820585),(1251,6899897527468902678568),(1252,6510157865),(1254,9003078578194030895252),(1256,986394433817075869),(1257,869290396399902854),(1258,986391134744920196),(1260,1148520721598988442),(1262,75566940582470409327886514),(1264,8302034752697527656605),(1272,116555279663145),(1274,6899865996224600604806),(1276,57430765657768410838335546),(1278,129208119943341),(1279,9003020014904254210144),(1280,74357940935343790536409266),(1282,4990076947061397710151019712938130),(1290,591806674035683027318484590732),(1298,8523224525002375504008),(1299,66498447125092136012382340),(1300,1148522371134759059),(1301,1013405584475791494),(1302,1053966022695256104),(1303,71333670855769177309012108),(1304,1049465169162641573),(1305,1908854),(1306,1148524020402331808),(1307,3416373),(1308,7919697985),(1309,604181238061297200779406622854),(1310,1711438234393215035),(1311,3449141),(1312,2023552),(1313,8191327264458147020934),(1314,2023528),(1315,2150158270771006118228631549427716),(1316,3416405),(1317,1387141674270367764),(1318,3481957),(1319,12483297338),(1320,2629913),(1321,604171263279443107033356009512),(1322,8707894628272794050705),(1323,3383607),(1324,852071),(1325,843877),(1326,8590786663),(1327,6980165697),(1328,1013431976714305681),(1329,3416445),(1330,116561924366477),(1331,9408911453614627152062),(1332,14056995480657270898720),(1333,71335257271255916770336908),(1334,169328750534676),(1335,1062977070777671843),(1336,5172559200885552567980620787171462),(1337,815242252061605928),(1338,75564763632451740893315206),(1339,1013416030708703366),(1340,604184865318429923084078465157),(1341,11363649245956354228269),(1342,1387164214124494893),(1343,11363464594523139973161),(1344,8707655931444088512657),(1345,959366238378950813),(1346,15436415081),(1347,609123930057148854766536884358),(1348,966721),(1349,843841),(1350,56220954281838906400981132),(1351,1391629878721429524),(1352,26297272793356932942602248),(1353,9076798002144061595846),(1354,8523251547150365376681),(1355,966753),(1356,1144008871808311349),(1357,75566055071195379099230367),(1358,6678464537692285845544),(1359,557139817840559853723381465128),(1360,1711438235131805756),(1361,14020102023847879548988),(1362,9076870067985375895718),(1363,3383679),(1364,8191345281055680061594),(1365,9076770979996407218326),(1366,316941969976585268889523978308),(1367,38689611138754958726660128),(1368,73752777004220180550033565),(1369,74356833941526190025367704),(1370,2150158270771006118235229424582662),(1371,1004422574141300882),(1372,1071984268623225001),(1373,1071986469257093289),(1374,837758600931737658),(1375,7859114700806403817619),(1376,954858789118541908),(1377,8412530542063915925548),(1378,869299743993495686),(1379,815246651652546713),(1380,1098984424098439315),(1381,1098979476296114323),(1382,7971828805501675551770195547144212),(1383,9408839395470833500310),(1384,1531271707766587412),(1385,125906430894243),(1386,140204578537635),(1387,1098979476296245411),(1388,8302034750497363517593),(1389,58337460022478833164984454),(1390,1062977070509195409),(1391,1022407834921386116),(1392,567041827846105093127747567750),(1393,1013430876934242449),(1394,75564763609927145485369478),(1395,9039877491847981359257),(1396,8523251546599669833878),(1397,38552277319775392979926055206345834629),(1398,1148555359906439351),(1399,9076626847213192241302),(1400,70124191579785292424700040),(1401,869292046472691846),(1402,70124486700667224745771157),(1403,8301958159064376705164),(1404,15385021453371227734036),(1405,6715430083433810010166),(1406,6494033130150792765585),(1407,14020102026597329502253),(1408,1026943871617933408),(1409,1148555360443621566),(1410,70126220757662197494259848),(1411,139646567637033),(1412,9002826357370961289364),(1413,9003074085041173471428),(1414,8590786615),(1415,73751374898530596020305974),(1416,74053606357933454424907910),(1417,73753035317191154599231620),(1418,6778527785),(1419,1053962173263740972),(1420,105560163524672),(1421,1148524020670529670),(1422,1048663),(1423,1148520721666203798),(1424,106114751643782),(1425,15637414006),(1426,7919640641),(1427,815240603533221912),(1428,1148522920890466438),(1429,544759510605740353169678114956),(1430,1148555359034204350),(1431,7121271975400248180870),(1432,869295345544462470),(1433,106115221495968),(1434,1048631),(1435,9408708773487305965718),(1436,1098979476296147091),(1437,8302030231502895423635),(1438,8117382631936224231557),(1439,11363577188362450542617),(1440,3793251354828830221730260119036038),(1441,8523251546600475345065),(1442,8301904132363334844573),(1443,1126002723462045853),(1444,1053962173263904832),(1445,140202833862855),(1446,3449173),(1447,855784546460819582),(1448,725165861937872960),(1449,986392784549421203),(1450,8590532649),(1451,68008977214817165452148883),(1452,584378428746742609997659922589),(1453,64684209800406805001683030),(1454,7859128216003466666008),(1455,869291496448434329),(1456,1540282755446382614),(1457,8191327264457341984921),(1458,1711438235668676668),(1459,1026937274548166740),(1460,97318121750662),(1461,8560320698775009304709),(1462,852065),(1463,3874403277071281158368234816307345),(1464,1148544911861596326),(1465,1148545463832068286),(1466,77078097843478997297979561),(1467,267426484283635819374929559620),(1468,66498963701488990584733843),(1469,1099007517265797316),(1470,128657491853384),(1471,3121463),(1472,9003074084491282948259),(1473,130857454665837),(1474,9408965512754617917659),(1475,869290396399935622),(1476,7932928714643804045465),(1477,1108014716520554694),(1478,69218087537905727257641108),(1479,8301958166211403686036),(1480,1040502),(1481,127),(1482,797232802361991302),(1483,2555776747748960717202868393869318),(1484,57430876338236702393180260),(1485,38884482958666480544794121893686845494),(1486,1040449),(1487,1148555359906701527),(1488,17047060524),(1489,1098981125765111972),(1490,968374536876777616),(1491,75566940622992358264578211),(1492,99517815881782),(1493,1387137825644060708),(1494,9408938480159858057399),(1495,3383639),(1496,9002826357370692771973),(1497,126456051859558),(1498,869295344739131526),(1499,316945294891564609244750037028),(1500,852023),(1501,1048629),(1502,2810137),(1503,1053962173263822902),(1504,852021),(1505,128655344099495),(1506,8707786537483153735837),(1507,7919689801),(1508,843849),(1509,12544168821175362166809),(1510,2287662006658077589530),(1511,73753182900152593737392292),(1512,990878239079800859),(1513,55617339931263982684496008),(1514,604184865318240770800217137285),(1515,8560320691625230835845),(1516,532372554352735999789439778950),(1517,628940037776913478527738871934),(1518,70375657103433),(1519,126035017979635242799349786),(1520,17047142519),(1521,968375087236694163),(1522,1144013821423296638),(1523,3837377677627759034388),(1524,1099008066954502308),(1525,9408947490659057287334),(1526,1031430429688086697),(1527,852055),(1528,8154420250116200046739),(1529,995412078766850101),(1530,200569863221943473470368251910),(1531,1004422576154566802),(1532,1008892082800304153),(1533,887299847174111366),(1534,1144031415488389246),(1535,1261090910469521416),(1536,6899897530218219479124),(1537,8412706197842211086484),(1538,1391629878721413128),(1539,11806353092076257116192),(1540,8265100700813488201824),(1541,11437373172956055093273),(1542,819750800968704165),(1543,70730314890238214372827176),(1544,1387138925357015076),(1545,8117526747124300087429),(1546,70376663867465),(1547,65289853454972069885542548),(1548,8449451058406706356308),(1549,117658147291287),(1550,153933305774087),(1551,18135842874288826065518600),(1552,819749694543994934),(1553,316932297315451567319388700680),(1554,1098981125563646100),(1555,102266661511229),(1556,1144019866924589109),(1557,9261319493223376789691),(1558,73752740128746430700650644),(1559,75565759788164616591442071),(1560,9003056068993060806852),(1561,15053034105989635784749),(1563,1148545463832297670),(1564,104465954168967),(1565,8117346601489669456017),(1566,7919698017),(1568,9002853382267797348521),(1571,1148549307223376006),(1572,794679),(1573,1058441031597719692),(1574,139646567694377),(1575,4899479593),(1576,1053968771273293926),(1577,11363464595622852927529),(1579,869299194036560032),(1580,869299193969451168),(1581,75566940623001156505100451),(1582,140203236565190),(1583,15033229408),(1585,1053962173263708200),(1587,7919689769),(1588,15385161068809309159484),(1589,14362787944),(1590,6980116545),(1591,106114214789273),(1592,125356540199009),(1594,237708063957665923211175526406),(1596,1044961020786155693),(1597,6778445865),(1598,105559626350633),(1599,1071985917890527405),(1600,1148547111555825837),(1601,125350835658793),(1602,106115221528736),(1603,14093889002893308837950),(1604,130855642439825),(1605,6383294111765882896529),(1606,14362787959),(1607,186922681524244),(1608,619044377583409274917980520580),(1609,14647165196274395291652),(1610,73751559361460586662789268),(1611,14362787968),(1612,1067476271821963476),(1613,106115624181920),(1614,53331213426729),(1616,105565331128384),(1617,7919673417),(1618,1711438235668545596),(1619,1144019321196298385),(1620,1044961020786090153),(1621,8781690636508180324518),(1622,92366023991336),(1623,1148547662922703024),(1624,1008898683427356745),(1625,1044961020786090148),(1627,8590762025),(1628,8590762057),(1631,1098984424232886420),(1633,130856716443824),(1634,153933775577095),(1635,96718788507646094385455145),(1636,815240603533221972),(1637,123153893031977),(1638,10330469437794794242065),(1639,1098984424232886436),(1640,100067638698036),(1641,11363577188362718978073),(1642,15301681193),(1643,15301869609),(1644,1013431976714674336),(1645,89464347776934416151093256),(1646,8590975080),(1647,116556823167017),(1648,11437512782895235981337),(1650,9408852908468738850976),(1654,77078097811945552831226054),(1655,1008905833206161504),(1656,96718788228420167501291537),(1658,1531274456948449348),(1659,477897147109416775134441111605),(1660,9076622342513851834518),(1661,140204243247326),(1662,999917328065290387),(1663,6491148538203333280464840870477855),(1664,58035154771588933200576660),(1665,8707732492637753811089),(1667,127008962420909),(1669,1148555359436677303),(1672,123158187999273),(1673,1126004372997906579),(1674,74356833937021490886369432),(1675,1031430429688012948),(1676,9003002018649834152084),(1678,56221544649715656646959237),(1679,292182262238213470250569220116),(1681,604186074354943536047022768293),(1682,75566940623006105717063858),(1684,2941257),(1685,1878051627853299780),(1687,11806492703664705503277),(1692,118780098020886115820675078),(1694,12986944728738130567193),(1695,1026937274548355156),(1696,73753035317191154599469229),(1697,11806353092076122800153),(1698,1711438234326106157),(1700,843817),(1701,1908823),(1702,8590778409),(1703,140204511649951),(1704,923333042709495965),(1705,544758907139085341769740632196),(1706,1108014716520554662),(1707,8560158544446459527332),(1708,852033),(1709,9408839395470833500358),(1710,7969822189595405746312),(1711,1048627),(1713,1148555359436677295),(1714,1148555359705112759),(1716,1148524020201087152),(1720,1126004372998103194),(1721,74357461333478982599090322),(1722,8560118005452542083217),(1725,7969822190145161576581),(1726,1148553160010981566),(1727,98967589724219),(1731,631424986976067842369496899746),(1732,9371761233896812986494),(1733,70126146975193350909526149),(1734,74355948497810652570755219),(1735,15301353513),(1736,8560118009301034123397),(1737,9408668240540568248489),(1738,1107986675685277831),(1740,1053968221517553861),(1741,7785341243557791547526),(1744,5071211541165059919798140304507026),(1746,1026920231715643492),(1747,1071984269696827553),(1748,9076626847213796245663),(1749,8117409651884117090444),(1750,6510272577),(1754,70124818809616195195641989),(1756,70124486700667224745771140),(1758,1040457421293019305),(1759,9224430485583491866778),(1760,73751264213560905203613829),(1773,986392784549593245),(1774,139653412593705),(1775,117659958812713),(1777,1048679),(1778,794707),(1784,64382126009540375590707349)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456476 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa8a61ac0db0f1d 0x8dc3ab42a386b6 0x2a0a61fc3630df2 0x30141bc4c4386ba) (w 0x311633283e6980b 0x1f6a62ac22f0789 0x28323edc35b0766 0x1c043104c619686)) (q (w 0x31963208bc08c43 0x31ce009800b110d 0x278a63bc57f19e9 0x17dc5b24c9f8c82) (w 0xd3c1098baa8bef 0x22f4405434f8f0a 0x22f6691860a9017 0x1aca269c4d314c9))) (q (q (w 0x8ec12346b387f2 0x2d5a123c00b00ea 0x4c0768dab1682 0x1d046df4a6586ba) (w 0x17fc10885fa9683 0x3112108cc770bc2 0x1e463145e18e82 0x24a46ed863f031e)) (q (w 0x1d4a2fdc907125a 0x22dc4fa45ff8e62 0x2a8a3a9c2ab121a 0x2d0c4b149f58e6a) (w 0x1d4c1f04aa39296 0xe0c36c83b107c6 0x1c1c551822f184a 0xd741fe87270e06)))) (q (q (q (w 0x34023a9c0a101ae 0x1cfc5148a7514e6 0x241c4a389291156 0x44c3c68816988b) (w 0x308c38284130227 0x14c1908727166a 0x4b40508753188a 0xf241fe8b9d0876)) (q (w 0x22a2190c0db01ae 0x21ac5a188d9196e 0x2e5c45688b511ba 0xc8439387030e0e) (w 0xd741e483fd173a 0x1cfc596432181ae 0x25944af895d0ea7 0x25040ee85fa8f1b))) (q (q (w 0x17ee1ae8907188a 0x284c51087531431 0x205e1ae878d10d6 0x376c6a880111109) (w 0x2f8448682b31452 0x1b641d883e1106e 0x2a8c117838b0706 0x205a454c70306ba)) (q (w 0x15ec2c085fb196e 0x35c5ce843b025a 0x250454f85fa916b 0x1cb413d8929125a) (w 0x223c44c879b0266 0x10ec09688b50e96 0x22a438286c1173a 0x205a45ac0d70e4e))))) (q (q (q (q (w 0x15ec2fdc5fb0c86 0x207c53187b30e96 0x22a445a84430e5a 0x68439386c10e0a) (w 0x4b41908409033e 0x35c1fe8b9d0876 0x1ccc26087888643 0x1d2c3a78c6908ba)) (q (w 0x102653189f51492 0x28462288a90e4d 0x308a22ec43b025a 0x1fc020803f0646) (w 0x145a01fc7ef08ba 0x2a8c3398b591732 0x376c07686550bc6 0x246c3c487031542))) (q (q (w 0x323c4fa85830e4e 0x1ef45248a630812 0xd7418a80a5026a 0x17d402a86488083) (w 0x298c3df8aa1026a 0x1cb4381881f1042 0x10439384430f26 0x88c22b4041938e)) (q (w 0x22b445280ed01fe 0x1fc0008003000a 0x2054415803f0082 0x2e7459a84131026) (w 0x619083c907fa 0xe6668a5119e1 0x18cc321832711b1 0xf445688a50e5a)))) (q (q (q (w 0x1459a8b96800b 0xf245ce80010006 0x31e46d240018642 0x17d43c688170446) (w 0x1b14550851908d2 0x2be45b087271236 0x18cc5d78a4914c6 0x4bc39687bb0f7a)) (q (w 0x2e74000819f0342 0x452000c32107fa 0x15fc28040058b36 0x88c486403d8e6a) (w 0x22a42fd403f961e 0x2102020c7050876 0x222437c8b0b14de 0x3fc3c984690bea))) (q (q (w 0x19cc2bd804101ae 0x1ecc55086330e96 0x1cb448d86c10e06 0x298c5ce812d0e4e) (w 0xbcc2038443103e 0x272a000c3fd0002 0x202c4084041965a 0x250a02ac413172e)) (q (w 0xe0c37c89950762 0xb4c10582150716 0x2961ae83e1053e 0x1e143d0811580d2) (w 0x276a10ac8390f02 0x1c9a020c9cf0082 0x1c5c4c842d38d82 0x2862190cb9f0eca)))))) (q (q (q (q (q (w 0x19e41908993187e 0xc8c19089408647 0xc8e61f8a208643 0x19e419089471332) (w 0x7b440482d30e92 0xf8402088390f0a 0x7b66a282c506ba 0x1cfc4a389c31331)) (q (w 0x3840f643218db2 0x160c2c089f501b6 0x7dc237864883db 0x146412a86790596) (w 0x1b143818aa1018e 0x292439386c70d86 0x4bc39687bb0f7a 0xa7c3eb887303da))) (q (q (w 0x1041f084a7107e 0x16046a289f506ba 0x19e419140c78b06 0x1cfc3a489471332) (w 0x2c7406341f78e5e 0x154043819b033e 0x27d41e483fd0b06 0x1d2a02ac1f71a8a)) (q (w 0x45202ac05505a6 0x21ec43c87850f46 0xa7c10a865d0d26 0x21e1ae832107c2) (w 0x291c3d587d904a9 0x21c33b82cb1866 0xd7419083e1053e 0x1254052879e810f)))) (q (q (q (w 0x160c33d85150986 0x36c1908041010e 0x4bc69e801f01ae 0x67c0d0803d0266) (w 0x1b1438187050336 0x2e5c36386c10d86 0x217c66287270e5a 0x225c3cd87eb169a)) (q (w 0x15444688991126 0x2e7418f831b166a 0x7e00083c907fa 0x104c0cf81ed025d) (w 0x7dc0208c331032 0x33144fa83c907fa 0x36c0898c22807b 0x20400180530826))) (q (q (w 0x1eac5234003973a 0x1561f08041053e 0x36c02a873f07d9 0x308c097827904ea) (w 0x1440018b97033e 0x331433d803d16aa 0x1d2c4fa8d450f66 0x1c1453187bf0e92)) (q (w 0x208436386c10d86 0x2cd4393872d103e 0xff45ce801f0886 0xe000835d0792) (w 0x20e401184951925 0x7b402081350a32 0x7e6a289f503ee 0xb343c9820d1869))))) (q (q (q (q (w 0x1e94414806908ea 0x27d43f38c331072 0x1d2433c867b1a8a 0x207c53187270d82) (w 0x20843df805116aa 0x1cfc020403d8886 0x19e400f803d13b6 0x1d243a587b30cf6)) (q (w 0x1c145248a630f7e 0x207c41086c10d8a 0x101c22187270e5a 0x22404182f305ee) (w 0x41fe8b9d0006 0x33142cf85be8003 0x226444b879b10be 0x7e33580268007))) (q (q (w 0x1bd201ec8090ec9 0xf842888809040e 0x1cfc6ed8d130eca 0x163c03c8b3c8083) (w 0x344c16e885700a3 0x249c41b82b31bb6 0x215a02aca1d12ca 0x2f6c0c580cb01fe)) (q (w 0xb74111858f00f2 0x1d0c50e8965124e 0x2ad2034c73f0e82 0x2c4a041c9cb11a2) (w 0x332c4a040878df2 0x1c0c50d8b430113 0x2cb44c980a58e4e 0xf2063c35d07fa)))) (q (q (q (w 0x306c01ec7170492 0xb1409680c71322 0xd741fe83e107c6 0x2fe4596891e818f) (w 0x40e080c68227 0x2c1c4a340c7966a 0x45639383f11686 0x1be407f82410715)) (q (w 0x66e08a8998826b 0xd741fe8b9d018e 0x66a063cb1d166a 0x2e74063873f166a) (w 0x2e3a063c35d07fa 0x66e4c987b50a2e 0x21d415380ff15ed 0x369437c8c90833f))) (q (q (w 0x2cb40cf41a181fe 0x66c5a78a7500de 0x57441b83e10566 0xd746ed8d1307c6) (w 0x2cc540419f80d2 0x63c11d8c99099e 0x1bc0cf8cef003a 0xacc0cd8b4f14ea)) (q (w 0x344c0ae878d106e 0x1a41f083e31bb6 0x144c08980b386ba 0x6e40e08b9d00d2) (w 0xf8401e894a8227 0x2e6c442403d86ba 0x32420cdc9930a2e 0xc720cfc0ff06fe))))))) (q (q (q (q (q (q (w 0x2c7c26d83b11606 0x2cd458e811283db 0x1541fe8001018e 0x704063806907c2) (w 0xff45ce80010372 0x306c01e400186ba 0xd741f1878d0a66 0x22dc515819a807b)) (q (w 0x2d3c51580b280ab 0x15458e80b386ba 0xf441b82b30556 0xfe45ce8513025a) (w 0x344c1ae8ddb07c2 0x44e580872c818f 0x21ac11d83830762 0x264c41b8cef003a))) (q (q (w 0xfe468980c712be 0x306c0f640c786ba 0x24344908717165a 0xf8c0968b35018e) (w 0xd741fe800107c2 0xb745158050818f 0xaac6ed8d1310ae 0x259449388370566)) (q (w 0xf8406388e3143a 0xfe41ae83fd173a 0x8ec25540518002 0xf940b881610716) (w 0xb7451582230556 0x238c50e8965124e 0x1cfc3a0874300d2 0xff45ce80510db2)))) (q (q (q (w 0x14600083f906ba 0x32dc49440699892 0x4d41d880c792c2 0xad4183883d0b3a) (w 0xd741f083e3025a 0x1ea435c419b9a26 0x1ffc0c78b950172 0xaf407f806b05f2)) (q (w 0x16e42898809107a 0x66c04f8d1307c2 0xf8c0ae8b9d169e 0x1b44b1406b86ba) (w 0x2eb4319863d0a86 0xec4494837f0e5a 0x2e3465b896080db 0x306c1d8892900da))) (q (q (w 0x80410382490b3a 0x252c38b806b03f6 0xfe421d812d00d2 0x41f183e100a2) (w 0x91a028c35d07fa 0x94c396406b8d12 0x2d3c0cf81a1074a 0xe0a0cdc35d0a2e)) (q (w 0x32dc53988530762 0x20dc689888510b6 0x420d0c35d10d6 0x376c0cd81a100d6) (w 0x20dc1f1815d1a26 0x2e741ae83e10566 0x221411d803e8343 0x1a40d086d70e2e))))) (q (q (q (q (w 0xff46898051106e 0xfe48d800107f2 0x57442b806b05b9 0x20dc1598ddb1a26) (w 0xf8401f8965124e 0xd741fe8b9d07c6 0x191201fc00107f2 0x32dc4a3405181fe)) (q (w 0x21ac510822f00d3 0x14442b80ed081e 0x1cfc4b289270446 0x41fc803f0db2) (w 0x2ada000c35d173a 0x1dec000403f8aea 0x2c743a989f28003 0x25420f6cb9d1406))) (q (q (w 0x1ecc1fc89190342 0x217453187270e0e 0x7b44fb81c10b82 0xff458e89f30e2a) (w 0x1284046808b010a 0x1cfc3bd84a50946 0x65ce80011406 0x2cb20f6c1230aed)) (q (w 0x7de3bd8c9707fa 0x8364c08c49134d 0x1db210ac1f70002 0x265c2cd82558d36) (w 0x160437f8703111e 0xffc4c98a970382 0x7dc10a83ef0e6e 0x311a0fbc77b07fa)))) (q (q (q (w 0x8563b387650b5a 0x350a13ccb1d1349 0x102440f885d0d9a 0x2e745cb8413102a) (w 0xb362c081c10ef6 0x1c9c40f8a630f65 0x2a5a17bc77b1a86 0xb3404080030f66)) (q (w 0x1dec5ce82f705e6 0x43d640038382 0x137c29a89f28103 0xbce2be8726859b) (w 0x1dec59687650d36 0x2a45fa43078e2e 0x14542e184bd0926 0x2d3442f84e1198a))) (q (q (w 0x224c44b888f0f36 0x7042c082f71132 0x1cb405286c50f66 0xfbc1ad877b0e4e) (w 0x100c18380a58e6e 0xff40fb80810802 0x26641ad811483ef 0x1dec0fb89ad07fe)) (q (w 0x7de00083fd173a 0x16a437086eb056d 0x28ac2c78a60860f 0x175c34f8a2a863b) (w 0xc7e279858f0ed2 0xc7c34d8049060d 0x2602190c5a90ed2 0xc9e3bd8323966a)))))) (q (q (q (q (q (w 0x1cf45df83211219 0xc9c1ff8c970e76 0x1dec0fb800107fa 0x2684190890e864f) (w 0xa7213cc77b04f2 0x12ac54e805d0f52 0x21c21f6c2710642 0x2da41f680111bc6)) (q (w 0x1cf437083b11076 0x2e9409181250e76 0x1da434f869b060e 0xc8448d41258b52) (w 0x2b546a6887087db 0x4941f6801118c6 0x1da434d83070246 0x1dec39d873d0b52))) (q (q (w 0xfb63768b9d169e 0x1bb43bd8b4305e5 0x101e58e893e85e7 0x99c15c857d1645) (w 0x101c0338a2b0602 0x9ec39644078b1e 0x20943cd84430266 0x1ea435a427b9132)) (q (w 0x6e413d87490ce6 0x43458e893f00ce 0xc7c3ac8407075a 0x1b84289812d0b1e) (w 0x2e745a7877b0e5e 0x9e41f782f30dda 0xfb448d827989e6 0xbcc58e82a685e7)))) (q (q (q (w 0x1cec39e800107da 0xc9c0fb83fd0ef6 0x170c249898885e7 0x225c5a6885f0a2a) (w 0x1b143d9872d1126 0x264c54b81c10b02 0x410683ef07fe 0x100c052420d8ef6)) (q (w 0xff410680810802 0x1dec08a408185e6 0x2044d683ff1332 0x2e7400081f70dda) (w 0x444547400187fa 0x2960718b3f0103 0x2cd2041c9f30105 0x2eec4b341158ef6))) (q (q (w 0x7de3bd8001022a 0x2cb4106cb1d12ed 0x832179c00107fa 0x1cf439d89730642) (w 0x41fe82f31216 0x2ef460e420d8ef6 0x832179c533008a 0x2a02106c77b1776)) (q (w 0xc8627b86890056 0x5844b9833d1102 0x18fc53a822302ca 0x23c4d783e31216) (w 0xff44b4800306c6 0x25c445981f7071e 0x410689791162 0x166c12a897c8007))))) (q (q (q (q (w 0x1cdc54b888f0e06 0x1c5c1fe800307de 0x16043be81c103ee 0xe000820d12f2) (w 0xc12ac77b1775 0x6bc2ba85b28007 0x9ec3ce8132864f 0x14543db80e10926)) (q (w 0x36b436280a90962 0x1e6c54b82f70e5a 0x224c5a6828d1132 0x1d2c44b885f0b86) (w 0x100c0e085810efa 0x25c44bc89690802 0x1cbc10681f7071e 0x4001873f184e))) (q (q (w 0x9544bf400384aa 0x2e7400180010153 0xe0f58a8c8003 0x32420fbc0190acd) (w 0x12e40fb420d80a2 0xe2c62a838683ef 0xbde3bf8bba851b 0xec40768d890709)) (q (w 0x16fa19ec35b1386 0x264c2cd81c11046 0x1c540008b2d0ece 0xb4c1a343ed8ef6) (w 0x4541f689908803 0x101e34b87b487db 0x28ac5308587063a 0x103e2c78cd88813)))) (q (q (q (w 0x104e3b1869703ee 0x110e2d484090ec5 0x88c0288b391109 0x243445b844288af) (w 0x264a221c9910e2a 0x1dec59484430802 0x10bc0008115116e 0xc8a1f6c3ed085a)) (q (w 0xfb61f683239172 0xc8e1f6873f0645 0x1c9c381898d132d 0xfb63bd8b351322) (w 0x20941e68bd10881 0x110e44688990286 0x24345df85a9063d 0x1dec59a8991116e))) (q (q (w 0x11761f6873b0e7a 0x209426686710881 0x110e2c788990886 0x103c27982e10d75) (w 0x110e6af844288df 0x110c3a4867308dd 0x2cd445b890d177e 0x11743ad875d0ef6)) (q (w 0x41f6873d0e76 0x264a1f6c3230e6e 0xd1c1f68443822a 0xc8e19180010e6e) (w 0x24341ae837d08ad 0x15742ea43479296 0xc8e58e832287db 0x168442c8d391599)))))))) (q (q (q (q (q (q (q (w 0x15940ce865b03ea 0x7d63bd8322833b 0x1c62c780711655 0x344c02082af0419) (w 0xd6c38b873f135e 0x1cec13c82a6841b 0x77403882a684f3 0x9e43b282150d2e)) (q (w 0x144c2d485ad041a 0x35f41ad8b9d169e 0x353463140718e2e 0xa9c00c812510e2) (w 0x1a6c34b801115aa 0x1c43b4831f0ece 0x1c5c5ce8b4f1afa 0x2d6a038c77b06b6))) (q (q (w 0xec44e18d151672 0xc5431986bc824b 0x2264412843f0e5a 0x24fc033857b0e96) (w 0x28ac39b84f9024a 0x1d8446989a5109e 0x10c43bd87170b52 0x1ea43c841258856)) (q (w 0x104c39d875b145a 0x213c5158a610b0e 0x22aa106c4310e2e 0x83410acd950762) (w 0x20ca106c35b0e2e 0x2b5400c801116aa 0x29842c384130e76 0x1c5c4278a2b063a)))) (q (q (q (w 0x2d5446342798862 0x494106877b04f2 0x4289812d00e2 0x852038c77b06b6) (w 0x8bc3ab412586b6 0x1c448d420d86b6 0x8564ff894080e3 0x9e63bd80010801)) (q (w 0x1dec0388ccb0429 0x344c648407184f2 0x1dec58e8070842b 0x161c530407183ea) (w 0x1d2218fc41303eb 0x34e4239432394d2 0xf34022819c8803 0x1f4452487cf0796))) (q (q (w 0x200440284e108be 0xd4c1ca89570daa 0x1cdc27f85330222 0x67621583a4808b) (w 0x2d5c514842d1455 0x88c028887501da 0xc7a209c35d11a6 0x1d9c34f8b291456)) (q (w 0xc7e39f835d0ec6 0x2992022c7110089 0x101a22bc1611676 0x27845968b9f085e) (w 0x101e2d485330e7e 0x259a22ec25512f1 0x117e3938b350042 0x9e422e446f8ef6))))) (q (q (q (q (w 0x11d6038846e88e7 0x25f2249c69703ed 0x6ea253c2551516 0x1c14495897704c2) (w 0x1dec4b7872716aa 0x3142253c4a704aa 0x129a258c40f19f6 0x1c4239847500e2)) (q (w 0xd2c1a6898080e3 0x27c204891a88eb 0x123c2a880490362 0x2cb434f85a90a66) (w 0x1b6436b898d173e 0x9e422180710dba 0x28ac0fa84b08813 0x2e945448703124a))) (q (q (w 0x1b5c2d4898d0092 0x1c436c8b9f0d3e 0x1b5c2d4898d056e 0x7d603886dd0db2) (w 0x9e430f44098812 0x1c437c84090ef6 0x1b7436b82b684f3 0x11bc0fa8472856f)) (q (w 0x19044f341f584f2 0x2864204c72904f3 0x11ce6468a888887 0x166424a827500b1) (w 0x2b4464787290046 0x201c52481310722 0x6fc1ab83550f36 0x347c4ab885510a2)))) (q (q (q (w 0x44427f80010a6e 0x19044f2400185e6 0x1dec65c89e48047 0x25dc37c8a1303ea) (w 0x25f202cc1f500e2 0x2a22038ca1f0df2 0x95402c81318e0a 0x6fe2b885b680b3)) (q (w 0x26620fac5730b6d 0x9d65ce877b166a 0x164493833d00b2 0x1645ce80a9173a) (w 0xbcc626894685e7 0xbce02c8b9d0ef6 0x27b219ecbbb12fd 0x2e7402c877b1972))) (q (q (w 0x2e7417986f91442 0x1645ce80a900b2 0x174118803a80b3 0x16a418e84068077) (w 0xea02ecb29085a 0x132c268896d02e2 0x1d404f833509d2 0xaac159897302ba)) (q (w 0xf846ed83e31102 0x8c611188b31a26 0x13a2179c5b10ed9 0x12ac155815d0a16) (w 0x88c68983e107c6 0x29cc6a8883c86ab 0x2c00a84b907f2 0x278418f8cfb0026)))))) (q (q (q (q (q (w 0x20f218fc2710b52 0x2c00a835787f2 0x2b8c59444078026 0x10421684071456) (w 0x1d8c35785d28083 0x11c025859b052e 0x323406b819f0002 0x309422b833706fa)) (q (w 0x8341178c410826 0x144c02082c50446 0x10602c831f06ba 0x1784023c0d30de9) (w 0xcdc20340d38cc2 0x171c06986bb16d2 0x7dc67d86970b5a 0x102069c58f0b0e))) (q (q (w 0x4b418f80d30aba 0x1061ae80590a26 0xd1a069c3f912b9 0x5c41f6419f87f2) (w 0xfb218fc715126a 0x1c5418f842d1456 0x9c41fc8a72863f 0x10437f8a88868f)) (q (w 0x2cb4215805c8083 0x368202ec059080e 0xdf61f08ddb040e 0x7ec0ff804707cd) (w 0xdf421583c5070a 0x3fc0768c9100ba 0xd74289843b025a 0xf2023c059080e)))) (q (q (q (w 0xf61c7842b07f2 0xd7421d8387078a 0x2e7409680470b72 0x5e418f404780b2) (w 0xd5c2cd81fb07ce 0xe1406b80ff0002 0xf140cf8b39070e 0x1bfc38a871701a6)) (q (w 0x10ec0968407008e 0x61ae80590a26 0x12c26d8b35033d 0x11e3bd80590092) (w 0x1dec0238a411921 0x4111805108ae 0x3082000c35d0082 0xd5c56b83b1166a))) (q (q (w 0x1643bd80ff01da 0x63405681888083 0x11c3ff82bc808f 0x344c1f3842d1652) (w 0xe2c112834702c2 0x101c1ae85130082 0xfe4036404180b2 0x81c1c283c50492)) (q (w 0x4b41f0837d03f6 0xd5c1ae85130876 0x17602c80ed01fe 0x10ac036c1151841) (w 0x10402c877b00ba 0xaf417c86b880bb 0x7ac04a80b9016e 0x13244c240d39012))))) (q (q (q (q (w 0x1ffc2c98c99057a 0x1cb431980d3031e 0x7ec64888090062 0x26bc5a38d131bb6) (w 0x32541c383c50856 0x10ec096804100ba 0x101c3bd835d0a26 0x1063bd8a4100b2)) (q (w 0x8bc6208b3514a5 0x176162877b04e2 0x12c26d8b35116d 0x1dec0768c910092) (w 0x1041ae80510446 0x10ac5a7821481a7 0x1740698387078a 0x88c5ce843b025a))) (q (q (w 0x29041ae804100a2 0x117a000c0010ef6 0x117a020c77b0856 0x23c020823106c6) (w 0x106000877b00b2 0x1654440832112e5 0x18fc4fc8d131bb6 0x23e421589af168e)) (q (w 0x1041e3846f06c6 0x404788b30446 0xf2402c843b025a 0x1b7c6c383e08003) (w 0x1b402c40418dae 0x4a42d4804080bb 0x10ac5a38d131076 0x4b402e83b1163e)))) (q (q (q (w 0x145a020c0010dae 0x115c111806d822a 0xacc08a805481a7 0x1b7c1f08ddb0556) (w 0x10422b82230b72 0xcd45b740558002 0x12e20bcc09f1456 0xada0cfc58f0b0e)) (q (w 0x45445b41fb8b52 0x154216842f02f2 0x156020822f01a6 0x2d1c09485330165) (w 0xec458f8d930856 0xb1422b8055071e 0x2e74289812d0082 0x1062dc80010dbe))) (q (q (w 0x2e74096803d00b9 0x221201ec5b900b2 0x1b4680823b022a 0x115c111843b025a) (w 0x16a4581821a80ab 0x1d9c2158223025a 0x10401e80550856 0xd5201ec0010dae)) (q (w 0x27c03a803b09a2 0x22dc28b8885177e 0x5746ed8d130446 0xf8415982ab1ae2) (w 0x1063bd86df166a 0x144c442847f0075 0x1cb424b89888077 0x1ef442e81330b86))))))) (q (q (q (q (q (q (w 0xb4c3a340558382 0x354086805514c6 0x2bec02384d50076 0x2a0457e867307ae) (w 0x160404f833500de 0x1b7c08a8993116e 0x88c3bd86f90dba 0x104217842d045e)) (q (w 0xee02e803d0002 0x1be459a83771259 0xee3bd80010076 0xd1c41d819b0705) (w 0x344c1c78b9d0762 0x31a01ec0590856 0x1dec01e805907f2 0x10ac16281a0807b))) (q (q (w 0x1be401e877b071e 0xee000803b0dae 0x2c44689823f1101 0x88c237842b168e) (w 0xec04788b30dfa 0xfdc02c85130002 0xfbc527400180b2 0x246c02c80010ef6)) (q (w 0x439f87ac8003 0x9d4000c05907de 0x3fc07688568077 0x1061d887a6807b) (w 0xf43858a2100d2 0xfe44b282230076 0x2e7400080590ef6 0xee0008b9d124e)))) (q (q (q (w 0x2e7401d83ef1359 0x30a201dc00100b2 0x402c897f0876 0x292a000c03b173a) (w 0x154c676403b8102 0x298c40e82c680ab 0xfe44008a570fa2 0x1d8453040598e6e)) (q (w 0x16442c4828080bb 0x1b633c8a0a80d3 0x9da040c2270529 0x3664618408f84c2) (w 0x31e2a987828167 0x7ac04a83351a39 0xd9c0a340d38346 0x51e2c388a68253))) (q (q (w 0x6220bcc6810021 0x704603419b82ca 0x7ae08a898e8343 0x51c53041ff8002) (w 0x123a0a3c1dd063a 0xd6c0918cfd0e72 0xa4c1d081fa842b 0x1b64014898d165a)) (q (w 0x11c41c183850212 0x33ec1a18147042a 0x364c38b85a90d42 0x281a084c35b0762) (w 0x4b40848147963a 0xf82084c0010ef6 0x10ac3b283a5003e 0x8561ad87170e7e))))) (q (q (q (q (w 0x1b63398a5500d9 0x1c9c1fe870318c1 0x444c88250342 0x1d2210dc35b0ef6) (w 0x424504821b00da 0x1a8410a89a30e6e 0xd6c1d881251b26 0x44ad83f90ef6)) (q (w 0x1afa036c1ff0e2e 0x2eec4ba41098d0a 0x43bd806d03ff 0x1b6000877b028e) (w 0x123c27c89870375 0xc5c06385d3034a 0x1c542a6805519f6 0x154c2d48505159e))) (q (q (w 0x1dec0368c9700ab 0x26d415c8bbe818f 0x18cc4cb869b0a9e 0xc54393872d0e06) (w 0x14aa0a3c3fd1a86 0x1a6c5b9810314ce 0x1d2c4cb890d0af6 0x1cb436087030c66)) (q (w 0x51c40f8a630e4e 0x141412a89670df6 0x179c6cc414787fa 0x40c29789b5046e) (w 0x24342bd869b132a 0x18cc3a589970cf2 0x1cb436087031542 0x68440f8a630e4e)))) (q (q (q (w 0x259c37d8505028e 0x3234592414784aa 0x252c6108993028e 0x31c3bd806d022a) (w 0x154c37d8ab0818f 0xebc1d241478a0a 0x7f41d241a186b6 0x194414e41bb83f2)) (q (w 0x141c0b741fd846e 0xecc2af42158a12 0x1bd210dc35b0712 0x12b439e84830c06) (w 0x8fe39e85788463 0x303a124c73b1a49 0x2c0439442758b12 0x1db42c8849284ef))) (q (q (w 0x2dc05c86b8856f 0x199c33689af151a 0x92437a86530cc2 0x1c5c00880310e76) (w 0xd6c54185910b12 0xaf637d81031386 0xaf2163cad5174d 0xaf6282800d0126)) (q (w 0xaf442782f30005 0x1bd4333866d135e 0x163438b846b0a0a 0x3408186fb0fba) (w 0xd6c54180310016 0x16442c480110e76 0xade2c482b68007 0x16440fb86970ec5)))))) (q (q (q (q (q (w 0x1c5c2c4858d0b66 0xa9a15ec35b0df6 0x11ac39d8b490262 0x1522169c5910b12) (w 0x61455f83ad0062 0xadc0d481af0366 0xb4c15e80970866 0x2a0c08187170df6)) (q (w 0xf6413d403186b6 0x118c447874b0b36 0x441f7877b0382 0x9d41408b490296) (w 0x15ec397873b1342 0x14142c885890b1a 0x21c416f885a8297 0x9244ee80031106))) (q (q (w 0x1624235814b03ee 0xb1c08189c30fba 0x164454180310a0a 0xe37d835b0e2e) (w 0x5ec330866d0379 0x277455f86f5048a 0x48400c81230e76 0xb1c001800d0026)) (q (w 0x2a0c4e180310a0a 0x1c5c1ad81030df6 0x30da001c5910b12 0x4400d86e908c6) (w 0x18cc124801903ee 0xd6c1d88dc0801b 0x284c321893e8063 0x52e39687270e0a)))) (q (q (q (w 0x1acc4a783f51335 0x1cec00c816e8353 0xe456f41b38e7a 0x310c5d68d13169e) (w 0xd6c3a8842b0e7e 0xc08186fb0a5e 0x26f43af89308073 0x195c49b41bd9376)) (q (w 0x1dec66b82459286 0x6f61d8846b037a 0x92639286c31129 0x190c13acbef1371) (w 0x52a13dc9bd1262 0x9ec3bd81470762 0x11ac0de81470762 0x52e1168464828f))) (q (q (w 0x344c01c8135169e 0x1d44215873f1886 0xd6c09a403986b6 0x1bec37585091922) (w 0x86a09ac71706b6 0x2afc11f81230b4a 0x11846cc823102c6 0x14bc295850308fa)) (q (w 0xd6c08186fb026a 0x21c209ac0030e2e 0x22ec3bd8d4d18ba 0x4c005804d024a) (w 0x11ac0a38717026a 0x4d63bd856e824b 0x33ec2d98a2b15c5 0x199428286110a3a))))) (q (q (q (q (w 0xafc25b873b13ba 0x10cc1ce884f0412 0x1c5c1ad86fb0862 0x5415180390006) (w 0x51c092822d0bd2 0x140c36586f48073 0x1a1448a41bd8a5e 0x141c3758d9903ee)) (q (w 0xd6c38b8003037a 0xab20fbc6fb0206 0xe40de81f70dd6 0x51c09285e9045a) (w 0x1c5c1ad81030df6 0x9040a540038006 0xd6c00183868073 0x2baa001c1030df6))) (q (q (w 0xd6c0f64125805a 0x1c5c3278b74828f 0x6f60108a968297 0x17320f6c0211465) (w 0x1c4c5f541f78042 0x1c92118c64f0437 0x31944d8423f9632 0xa8e58c872884f7)) (q (w 0x3012156c27b1379 0x34c64a42b780ae 0x233c11d835d031e 0x211a069c05100ea) (w 0x5da15ec35b0762 0xba20bbcb870556 0x2e12163c2b30652 0x1c5c0ce42d38e7a)))) (q (q (q (w 0x22342fb8370833b 0x1d0461542f38fe6 0xc561af8b0885f3 0x123215bc217056d) (w 0x1b443e243178a7a 0x25da18ecbb70b7a 0x1a8a18fc0210e0a 0x11d41b843218e76)) (q (w 0xd1e26484fa8687 0x36d21aac4210fb5 0x15d45fb43578472 0xdf62f28bce86ef) (w 0x190c1cec0210e49 0x36606c8350878f 0xc321a8c7030271 0x9fc141819505f6))) (q (q (w 0x6563f18825087e 0xa0e33f86850021 0x2f0217dc69f14ed 0xf66138830d950a) (w 0xfde39e873b18a1 0x62a203c76f1775 0x1d4609441382ee 0xe141af884088af)) (q (w 0x1f54021445f8706 0x33fc17880a704e6 0x24ec22083930796 0x1c1c4128807028a) (w 0x19a2021c3ff06a6 0xee408b83670872 0x89411a8870828b 0xe9a0a2c0f5028a))))))))) (q (q (q (q (q (q (q (q (w 0xd6c00b8117067e 0x18bc50f42738766 0x32dc03842f1996e 0xc492433f86de) (w 0x156a238ca0d08df 0x18421c8153023e 0x237c6c9866907d6 0xc07a83b306b6)) (q (w 0xd6c19f838888eb 0x11d44a2827305e2 0x16e41d9892501ea 0xcfe38b89bf0efe) (w 0xcfc481800108e1 0x26fc3bb8a23137e 0x26fc5ce8a22867f 0xbc2237c46f08e3))) (q (q (w 0xe240a2894504e6 0xd6c3bd892501ea 0x240c1d984710e2e 0x26fc2378a0d0002) (w 0x9ce0748bd2828b 0x1c42be80e513d5 0x26fc1b781450ef6 0xbc408f81fa85e3)) (q (w 0x28340008903028a 0xcfc50d847108de 0x3d44924145937e 0x5141ad83af0a96) (w 0x514205892483f7 0x1c4129872285e3 0x155c50d877305e2 0x47c1d4836f03f6)))) (q (q (q (w 0x288c1ad83af0e3a 0x7ee0a2835507e2 0x94e0a2846b1249 0x251450f84211bb9) (w 0x117c56b8ad30376 0x210438e8145075e 0x21e2178c145197e 0x196415086910802)) (q (w 0xf341e787550da6 0x50c5538b4d06b2 0x354446889302aa 0x2fc09183f515fe) (w 0x8d4117887112c6 0xd6c4eb88dd044a 0x7ec4818253141a 0xfc41fe80710dba))) (q (q (w 0x1dbc20a89ab0e6e 0xdbc0a284211446 0x25120fdc2f10702 0xfc403881fb0272) (w 0x5142108a230ede 0x1c20fdc36f05e2 0x288c3b783f10272 0xdbc17881450842)) (q (w 0x96459182948273 0x1dbc1f883af1082 0x17140fd84211446 0x51420f8139128a) (w 0xebc0fd838311be 0xebc1c14139828a 0x113a0fdc841028a 0x98c5d2892503b6))))) (q (q (q (q (w 0x4e41d381a103f6 0xd6c38e8145075e 0x9ac180844c83f7 0x7ec0dd8871046a) (w 0x1c7409c81a10252 0x29da09cc145075e 0x1084226844f0662 0x1dbc3bc8a231436)) (q (w 0x5141d7872711be 0x171209cc1390afa 0x51622a844f083e 0x249422f8b390c5d) (w 0x1c61b78071143e 0x11320ddc1050705 0x77c49241fb8662 0x98e09c8bb284a7))) (q (q (w 0x286a135c1df08a9 0x25141a0826b152e 0x1c1c49282630c86 0x1c60388139132e) (w 0x190c0f9888d15fd 0x1cdc20882e30ede 0x106c3a942638e0e 0x16a418387668543)) (q (w 0x1c1c5c842f18e2a 0x251414489ea860f 0x265c03887070776 0x4544cb40718272) (w 0x1c603889bf0272 0x4e603881bd12f9 0xcfe28285550a55 0x5dc155817305d1)))) (q (q (q (w 0x9640404355970e 0xd6602f8d8a8103 0x1c921c0cbf10311 0x7ca179c02105e6) (w 0x2eec4be41f38822 0x31944f543cf80e2 0x102e3208bb88803 0x113c22a83451589)) (q (w 0x2e1c56281fa8823 0xa220fdc41103b6 0xfcc1b844118042 0xce45624371869a) (w 0x5da19cc455089e 0x594513417182e2 0xd04135892488bf 0x287a135c1391436))) (q (q (w 0x1006038897d0802 0x11be038825512f9 0x9ae1358471937e 0xc36038830d12f9) (w 0x16941f6426b84d6 0xfdc4728b2d18a2 0x1adc2798b1b0d2e 0x286c46f86bf15ba)) (q (w 0x1c4df85130272 0x288c39486330002 0x25f401087270ede 0xfb223ac90300e2) (w 0xbee596876905f6 0x169417d844704f9 0x1a1433f83f718a2 0x9ac09c8a1b11be)))))) (q (q (q (q (q (w 0x400389bf0a26 0x1c9c3b78a230802 0x240c038897d0042 0x1114224884884fb) (w 0x1dbc511827d08ea 0x44df80070e4e 0x4e450d802111be 0x9ac038897d1206)) (q (w 0x286c46f884884fb 0x7b435e42fb8272 0x171c2d683c30b8a 0x314434b818115da) (w 0x237c2c5858507ee 0x2834135807112fa 0x60609c8a1b04fa 0x286c0c0825305f5))) (q (q (w 0x17435e41818272 0x1ca449286330b1a 0x11142238b1b09f2 0x25f401088df0302) (w 0x9f4506826b00e2 0x1a9a02ec1391436 0x101c4be41818622 0x11c402e8a2300e2)) (q (w 0x1adc19b8a8480bb 0xfc1f141ed8c66 0xfa129c01706d2 0x20241f083e506d6) (w 0x1cfc3b2876704a6 0x94e3208a38807f 0x25f41a083d91289 0x1c623789bf00e2)))) (q (q (q (w 0xf0432888911689 0x1dbc5118071061a 0x17423789bf11be 0x24941e781391436) (w 0x114593405d8802 0x220a022c1891992 0x4c0058071973a 0x12c26d88e3002a)) (q (w 0x18f452241398092 0x17461c83b51156 0x267445b81390e36 0x4e604b80910132) (w 0x4e4038c41500e1 0x238c00a800b0026 0x24404c899d09b6 0x22dc024804b012e))) (q (q (w 0xd8c03883ac8273 0x238c00a80130016 0x4e4024804b09b6 0x26404b8091133a) (w 0xc4304071916e 0x220c21a80011582 0xeb46ca8c73075e 0x1240098ba919f2)) (q (w 0x24402580150016 0xf2445b8099012e 0x6f400e407180e2 0x1240098aab0aa6) (w 0x22cc02680150016 0x2dc4178409980e2 0x1dbc46b88570842 0x1240098bbb152e))))) (q (q (q (q (w 0x13402580150016 0x1c445988b70042 0x235c2d48ad88093 0x228c5ce8857152e) (w 0x222c02488830002 0x1c445980210132 0x13400a800b0026 0x2c744694049916e)) (q (w 0x3652024c0490ef6 0x22dc0058ba9075e 0x1c45dd88b280e3 0x22aa04cc0491176) (w 0x4e602e87290c7a 0x174455863d1781 0x108461c8b71076a 0x22cc04c876f10ae))) (q (q (w 0x4c02488bb00e2 0x13402580150016 0x1dbc5204049916e 0x22dc024871711c6) (w 0x1142038cb350093 0x18f45dc40998682 0xd0432886be84d7 0x1c4c34d82d284fb)) (q (w 0xbc61e0829285a7 0x220a17dc77b00e1 0x2c00981df0ef6 0x2fba186c071002a) (w 0xd0402e88ab0c7a 0x106c469845116e2 0x1dbc45d88570542 0x5400580130ef6)))) (q (q (q (w 0xc34038804d0096 0x2dc41a081388543 0x1c1c026804b08a2 0x4c3b788570092) (w 0x1dec45d80150016 0x22ca09cc30d00e2 0x1ad431980451782 0x234c09c83fd0ec2)) (q (w 0x103c0c58ce509b2 0x25c25c816f09e6 0xfd4024830d0b72 0x215c45782a1157a) (w 0x5400580130ede 0x2ee4024404580e2 0x4e602e88c70c76 0x1dbc169c85705a6))) (q (q (w 0x1c400a800b0026 0x62c257807c86d7 0xa841b5816f008a 0x25c048800b0026) (w 0x7b43944045861a 0x215c10186810d2e 0x5400580130ede 0x124383804d0096)) (q (w 0x215a024c04500e2 0x62c3b7816f146a 0x2c00984b900f2 0xc340388097002a) (w 0x12402282fb1176 0xb4c3b78070808b 0x4c022800b002a 0x12633f86b4808b))))))) (q (q (q (q (q (q (w 0x1dbc42b82030271 0x2c0098045033e 0x1c4026804b002a 0x1143bc801c808b) (w 0x1c400a800b0026 0x2c009801510c2 0x29ec10f81668017 0xd744a940138696)) (q (w 0x11630a871e802b 0x172025c6151461 0x289402e404d8c96 0x24630a848e80e3) (w 0x17204bc6150d4d 0x17ac02e41398bca 0x67e30a85f082cf 0x1720f6c615101d))) (q (q (w 0x189c02e42038d36 0xb4e316805c8543 0x17217dc62900b9 0x18c402e430d8c56) (w 0x9be30a826e86d7 0x20d2136c61504d9 0x1c6c02e43c98c2a 0xf6630a8652879f)) (q (w 0x1721f6c64d00b9 0x1c6402e43f78c9e 0x103e389805c8803 0x172130c26100b9) (w 0x1a5402e44358bda 0x11be352805c8893 0x172238c69d00b9 0x96c02e426584ca)))) (q (q (q (w 0x11d6312805c84b7 0x17212fc25f00b9 0x2e0402e426784ce 0x123e61b805c88ff) (w 0x172249c6151509 0x32bc02e449790ee 0x12c662e805c894f 0x17225ccd4f00b9)) (q (w 0x2fa402e44bd960a 0x130e6aa805c8983 0x172267cb7300b9 0x358c02e44d99a0e) (w 0x13ee6b9805c89b7 0x172280c89b00b9 0x281402e450393fa 0xe361c6805c8a17))) (q (q (w 0x1721b6c36d00b9 0x342c02e437586ea 0x33e067805c8a23 0x17228bc5f900b9) (w 0x90c02e45199616 0x14762a7805c8487 0xfc229acae900b9 0x271402e43f18c2a)) (q (w 0x14f6331805c8a6f 0x1722a1caa500b9 0x36f402e41c38386 0x153654a805c8a93) (w 0x1722a7cb4300b9 0x2e2c02e45658e72 0x15ce655805c8acf 0x492047c08f00b9))))) (q (q (q (q (w 0x86c02e41258c2a 0x8c6118805c8437 0x1720a5c14b00b9 0x3402e437d86fa) (w 0x17630a8180801b 0x60634f84230ed1 0xfdc1e7826105a5 0x1c0c5d4800c85a7)) (q (w 0x2a2439686ff0e0e 0x12d43bd8b9d10ae 0x220437d84650956 0x2c000888b04aa) (w 0x12ae0578982801b 0xf741ed802b013d 0x135c1768a2f0556 0x1d40ae817515e6))) (q (q (w 0xae00584c909aa 0x27a0bac30104d1 0x2c562409f8016 0xf760058ae487b7) (w 0x1652264c00b1641 0x2c54345778016 0x15fe005887c8afb 0x2ca22cac00b1635)) (q (w 0x2c42745998016 0xb8600582e08b3b 0x16a167c00b059d 0x2c521405b8016) (w 0xca600583288b3f 0x12d2232c00b08c9 0x2c23344b58016 0x1186005846088cf)))) (q (q (q (w 0x27522d0c00b15e5 0x2c46045bd8016 0x17060058b2e8b7f 0x2b822e1c00b1661) (w 0x2c5b445cd8016 0x178e0058b868bc3 0x2ed22f2c00b15b5 0x2c5ec45eb8016)) (q (w 0x17c60058d528bdb 0x14922fac00b1b35 0x2c14845258016 0x171600585c48523) (w 0x29c204ec00b0139 0x2c21b45f78016 0x1960058064886f 0xc12067c00b019d))) (q (q (w 0x2c08e43058016 0x17e600589d2823b 0x10f22fdc00b0fc1 0x2c3fa443d8016) (w 0x18460058a3a8c07 0x2fea293c00b0a4d 0x2c1f546158016 0x5de005817687d7)) (q (w 0xb1a01cc00b0071 0x2c20942c78016 0xd5600583548827 0xce20fdc00b03f5) (w 0x2c0b843398016 0x516005814482e3 0x1bd2005c00b19ed 0xeb230fc5050802)))))) (q (q (q (q (q (w 0x88c35843ad879e 0x27a312c017055e 0xc040d280b7816e 0x8420441a5889e) (w 0x11541a282ce8c4f 0x18ae1db844f0c53 0x1e52316c6271431 0x10742fc462f876e)) (q (w 0xf8a318c62b089a 0x13c5ff463f87b6 0xf3c29e80710752 0xa244f3407184c2) (w 0xe72322c9410a7b 0x2c045e046498c6a 0x193634c809e8c97 0x213400e849d0375))) (q (q (w 0x193e1fb830c8377 0x1022329cb39125d 0x80c3b144098e0e 0xecc1ad887e8cab) (w 0x25e408189208caf 0x18c40e784c88cb3 0x4de09b8cf88cb7 0x19761af83610039)) (q (w 0x104a330c3fd0fb5 0xca42d082d902ba 0x94060834e85b3 0x961fd834306e6) (w 0x50c1e680c502b1 0x1e2c3e480250fe6 0x27dc4e788d500fe 0x1fe4d3873707f6)))) (q (q (q (w 0x30625382b90d19 0xfdc101854302ce 0x9444a0840f0462 0xa1a062c24b049a) (w 0x1e2c03f80250ac6 0xfec4fb89cf11aa 0xbc2012c9a70e6e 0x82c10b894100c2)) (q (w 0x43c0cc8193179a 0x230c12580c5004a 0xe3c010895f072a 0x28743bd89bb0696) (w 0x9605089a70ede 0x35c0aa80471241 0x28dc3e88373079a 0xff42bd80251002))) (q (q (w 0x16541a5895f07f6 0x269c39b84250992 0x26ec3b78a1d0836 0x2f5c51340258ef6) (w 0x12ec2c18a090ca2 0x15ec2b1883f1242 0x554061874d0f1e 0xf2c1e682c9054a)) (q (w 0x27dc4e788d50e6e 0x29ec50c8a630fa2 0x25045d58213043a 0x28dc1b980d714fe) (w 0x257c1fd834b1002 0x103c101876480ff 0x3165e389e68187 0x1cfc061410f8042))))) (q (q (q (q (w 0x43c3b78025143a 0xc3c2fc40259776 0x1841ed84531b4e 0xd041e08295053a) (w 0x36642c881408287 0x162422f41418502 0x179c5eb8141095a 0x28220a0c6510dee)) (q (w 0x23fc490814101c6 0xdcc328814301ae 0x2eac1058a7b1432 0x200451b8a7f1282) (w 0x269c1a5895f07f6 0x943a7414180fe 0xfec3bd843f0596 0x200451b8bab14c6))) (q (q (w 0x26ec03f89a70696 0x295c40e895f0282 0x158426281d8804b 0x1d546a28ca516ca) (w 0x84398876f190e 0x4e410d407f87f6 0x31ec50c4141809a 0x224c03f8a1d0282)) (q (w 0x9343f98a3f154e 0x273c4a08c530e1e 0x92c1a5895f07f6 0x17f203fc0251186) (w 0x29f43fc8a4d04f2 0x28642ee8679043e 0x50e1a581410462 0x50c0accb911439)))) (q (q (q (w 0x28720a1c24b0042 0x19e40094193884e 0xae4140401387f6 0x766190869f0333) (w 0x230c03f80c50285 0x964af8021004a 0x14f203fc5e908cd 0x147406040c58042)) (q (w 0x26ec50e83410406 0xfdc3938a890ede 0xff40108a190026 0x3144a0895f004a) (w 0x1cf41a081988027 0x1dec061851d1376 0x8439381438406 0xff401081590ca2))) (q (q (w 0x3144a08013004a 0x24cc0a14013821e 0x1dbc4dd8a1d0842 0x843938a890e52) (w 0x18b432880131326 0x962f1857e8027 0x4e01080130c89 0x170a047c48d011d)) (q (w 0x4c4bc843b16a2 0x43e3b78a1c818b 0x1832062c0c51241 0x7e013801f096e) (w 0x7c4ec83270ecd 0x2c7c0ce87db0236 0x3744d387170856 0xecc360872f0e6e)))))))) (q (q (q (q (q (q (w 0x314009897906b6 0x2844330856e803f 0x1c9444c8705104a 0x1dec4af83f90e92) (w 0x26ec0098979003e 0x208409a401f818a 0x9fc1d387df07fa 0x182c00e820b022e)) (q (w 0x1be432b8139009a 0x7c33986791432 0x4c4bc835b0766 0x3144dd895f0636) (w 0x92c38b826508f6 0x1dec4a08d4d1282 0x232a00fc0c51376 0xecc37c8657046e))) (q (q (w 0x9c30d8a18804f 0x1dec00f826104b2 0x4c4bc80c51376 0x47c58e8a10803f) (w 0xecc38b801f0752 0x3144dd877b06b6 0x37200fc01312f2 0x7c013ca1d0e02)) (q (w 0x1be4221401f818a 0xef407a8387018b 0x7c4c9870701ba 0xb8a09ac01312f2) (w 0x4d449041439602 0xeac4228920826b 0x287409a83610286 0x7c4c9870701ba)))) (q (q (q (w 0x279a09ac01312f2 0x286450e876f01ca 0x248409a80f51a2e 0x7c4c9870701ba) (w 0x149209ac01312f2 0x25e409a83bd03ae 0x1b244a041438026 0x264c0a189bb0ef6)) (q (w 0xc046064143803e 0x50409c84a70c16 0x6764da848c8333 0x66433f86850502) (w 0x84e09c8203091e 0x106c3878353134d 0x134109421b87fa 0x50e0a189208427))) (q (q (w 0x149422681e10b29 0x2c3210ec34103c3 0x264c4dd877b04f2 0x4d41df821d003e) (w 0x87600989790286 0xa7409284b90bc1 0x197402f86510c1e 0xe2437886ed06be)) (q (w 0x4d400f86f9046e 0x4c4bc8143077e 0x7c10e8a18803f 0x7e00989790b2e) (w 0xd7c11283bb0711 0x10d412d8230824b 0x1c0431a82e2826b 0x96c1fb8d568287))))) (q (q (q (q (w 0xeec329421d844a 0x8c600989791242 0x9361ad83af0711 0x264c383821304ed) (w 0x1c1c11881590427 0x4c4bc8cbf1326 0xf54012803e82b3 0x1c1c6338158804b)) (q (w 0x8c44a08cbf1326 0x286201fc01312f2 0xfc37c81598812 0x44a118c01312f2) (w 0x144450e876f0df2 0x8c44c9803f0db2 0x1272089c01312f2 0xb4c6ab848d0246))) (q (q (w 0x44c1fb856504c2 0x1b7c36d801312f2 0x44e1188993007e 0xebc3918d69021d) (w 0x18d438182311326 0xfc37c8a190226 0x43e1a0801312f2 0x44c08786391281)) (q (w 0x25e401f86f91432 0x319c4a0403f8026 0x178c292410f8e06 0x33bc0a18257143a) (w 0x43c1dd803f1242 0x1152089c01312f2 0xd0401f8293027e 0x4c4bc810f0776)))) (q (q (q (w 0x4fc1128cee827f 0x4c4bc8a190226 0x1972089c10f007e 0xfc0fe8bed0052) (w 0x25e408783bb0682 0x33ba087c1130026 0x9946774113843a 0x43c01f801312f2)) (q (w 0x43c0628212827f 0x4c4bc89930e0e 0xc1c50e8113018b 0x4c4bc813f1326) (w 0x302089c10f007e 0x3141a083f70986 0x2874101840f0282 0x44c0878993060e))) (q (q (w 0xfdc24e8d568183 0x25e41ad83a90192 0x30408783cf0026 0x1dbc044803f0226) (w 0xf3c1d28421143a 0x25e408980c106b6 0x2872060c10f0026 0x43c1dd8213060e)) (q (w 0xebc4c9803f06fe 0xfe060801312f2 0xec41c440c19a22 0x2a2c4dd40c586b6) (w 0x9a087c03f0193 0xec40dd4027807e 0x250401380c7026a 0x4504810f0182)))))) (q (q (q (q (w 0x7c47f803f1376 0x15e2009c01312f2 0x58c2af8abf0a7e 0x17a423085271812) (w 0x366437486ef0de2 0x32cc3058bd700d2 0x8cc32885e70d0e 0x282409686f70026)) (q (w 0x1a200fc9210002 0x34c27482e50cca 0x40c541865d00ea 0xcdc22e80130df6) (w 0x450489210026 0x25e2013c43b025a 0x2864013822f0c4e 0x7c200fc013003e))) (q (q (w 0x47c2b2402786ce 0x25e4508899306b6 0x8438187050e0e 0x7e00f88ff1512) (w 0xfe02383dd0311 0x7c4dd833316bd 0x5f415440478026 0xe6450e40c18bc6)) (q (w 0x9642ca86351326 0xb94104806f04b6 0x1f0436d80ff0cba 0x3042258ad31432) (w 0xeec11784e719de 0x4c00f89bb0666 0x1f4c13c82208183 0x37c0f780090e52)))) (q (q (q (w 0x36453683710726 0xf2c4068a3f1006 0xeec4bc870707e6 0xa7c18485e308aa) (w 0x9c416289cf11aa 0x1cdc02388ff0666 0x4c2f5899306a6 0x261fe801f1376)) (q (w 0xb8c179863503e5 0x841a987370ede 0x1a1c50c404787e6 0x1bc2ca8a1d008e) (w 0xccc13882e705ca 0x26ec00985eb1326 0x240608979003e 0x25e4119862c808f))) (q (w 0x4c02380090182 0xb9c18586b68013 0x11e11986870ca2 0xccc22885e30886) (w 0x17ac4c980090e0e 0x2600f89bb0026 0x5dc344868109e9 0x60c01306aa)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(1,1148535015250239645),(2,12618577296968697438233),(3,121501739647029),(4,1008899235800416315),(5,58337054090501676012666933),(6,729663412841750553),(8,128657491853445),(9,15033794656),(10,1148524020402397338),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(15,123156644495425),(16,974901),(17,117654791430230),(18,9408947469215828762796),(19,9076626847212990832787),(21,547231461933678811951114969221),(24,9002835366219214913669),(28,1031440325292630162),(29,26296350433634148407255060),(30,9371761230047985442942),(31,75565981135577753012355220),(32,824258249222332564),(33,589390329629711947256771387579588233584646),(34,1144050109400924263),(35,1031421083436556457),(36,1071985919501574352),(37,1049438230590824551),(38,15638241382),(40,9002826357370961240197),(42,1148541614467752105),(44,93998705134288352577994797),(45,53199119357139502020165685),(46,1144045712696664167),(49,83572548509828),(50,75566940483364826897465493),(51,66498742336049359281455145),(52,8634085154322931490912),(53,7563980316871830511749),(54,77076843194631911740080153),(56,5679649148818036138483153281163284),(59,534854480019640030567171694740),(63,125909316288644),(64,70126146975197199670255779),(65,529870376669163829950157144080),(67,70126147164364327273922692),(68,123156577648736),(71,1148535565005955174),(72,1630311),(75,1144045712696524903),(76,106115624149152),(78,869297544769118365),(79,11678236816),(82,26297272793356932942659609),(84,139650057355329),(87,12953501750),(88,609131788111892360949530804372),(89,604185469892033728732838142157),(90,64079451742694310860136532),(91,97318457319582),(93,130857723297937),(96,67706967183901583817810016),(97,140204511314022),(98,9002835366219215044756),(100,123158188056672),(103,9408852905716872323174),(110,139653010686070),(114,70376663851081),(117,729669461565677620),(123,14295441557),(125,96718788228420167769858080),(131,7969961814379738636420),(132,1044961021591658672),(133,436895896656183316),(138,532535),(142,534855083523274103454310801556),(144,7748456757111532191891),(146,9002880402215488741524),(147,819742003801809042),(148,9076766462650938220691),(149,963870386419859607),(152,712769),(154,140199075274854),(155,74356944617485932942270613),(156,15369789542),(158,8449410519962276364451),(161,8523669605),(162,869295895434567840),(163,7932955736241769619603),(165,1148542162075721830),(171,1491071),(172,125359358738487),(179,15772442726),(184,7121285480700766822549),(186,819752450236145826),(187,7121285480700766822554),(188,1067472972145860741),(191,1148524020402372778),(192,140202632290479),(200,777463219196383572383053914143),(201,139653009965152),(202,4828285577335654680299926548851110829153853464),(203,115457138711704186634117151),(204,631423173218448596388965318758),(205,8117553783565672751252),(206,140203706245319),(207,1053967672365301863),(208,9076667383459068944550),(210,7121298997548036710551),(212,105565599924285),(213,7084364964907732607040),(217,9408969993261010895003),(222,794677),(223,1144036915261628574),(225,77075810226508333615022182),(226,237708063293524588112805756934),(236,5172623585556467026084497643135072),(240,1148524020201029785),(245,116560447045697),(246,1053967672365326439),(250,1144052309028421790),(251,105557411668009),(253,106115422945437),(255,116560313188436),(257,17114718310),(262,1098978926540464297),(263,6778789961),(264,32522202698870588002721191892323027155048175026180),(266,959382731590189211),(269,6288178394259020577239692241985577),(273,102815948365981),(287,864761505118986304),(289,1148547110549250150),(290,125355600388136),(291,8707678449441822711941),(292,38690127701652009331826729),(294,9002880403315805683860),(295,6912745513),(297,64877964632129),(298,532533),(301,92919941062758),(303,96218610196582),(304,100616656707686),(305,38387158363452064718577709),(306,100616522457190),(307,100617059360870),(308,819750800968704162),(309,6912663593),(310,819750800968704103),(311,819750800901554279),(313,55617340025843423485517960),(314,117660629925952),(317,105559894786101),(318,1062975420101042345),(320,1053965472738410592),(321,130307497607301),(324,7919444009),(326,604172774326037168582135316628),(328,631415918076845167962118922394),(336,9076870068534930620518),(337,105561035939904),(339,1053962173935091798),(342,125357210992693),(344,71032730632416633300484259),(347,180757381578517295911472930836),(348,130857454641328),(349,463042169349179571497212215443),(350,9003042532902391062676),(352,8449581680390569140357),(353,56221544649715656311455884),(355,71335294196275308827746444),(358,12618536781615085559887),(359,106115691372688),(360,12214861896),(361,1017922379719188582),(362,119686534117683002794442758),(364,8117436689976502100125),(366,1144042962843959422),(367,6913040449),(368,12819243169),(369,8523792488),(375,7084364974254185283648),(379,6510092341),(380,1130529414847176891),(381,9076870068534930358374),(382,8523677761),(386,1148555356886466743),(387,1040439),(390,1071984267951915110),(393,604185469892033728732838142116),(394,1098977826491883668),(395,14967054535),(396,96718788228420168709431337),(398,38689611192817945464447012),(399,14362771575),(400,1148553160681832623),(401,38690127719646616766349344),(402,534847829968333896031388483717),(404,7121285482900595490973),(405,70375522623529),(406,8560158545546373832856),(412,869297544769151136),(414,139650057371774),(415,9003002018100078125204),(419,123160135082128),(423,983017480915911197966488092676),(424,70375657218089),(426,71333744642745472147267741),(427,70126147015730145602445445),(428,70126146975193350909665413),(437,9076870065234516426854),(438,9076870065235590168678),(442,70124449807171929561407590),(443,122608030015634),(446,9003074083387744747622),(448,527418980400933092786827329683),(449,101167217803412),(454,609135717120774578350027063398),(456,1396149973036613654),(459,11437512780696078565398),(460,8523677751),(461,1144020420506493054),(462,8590786613),(465,855785096552431766),(470,7010587004609114587238),(483,70375522607145),(484,100067035111527),(487,16577388646),(488,12544321954009664102473),(489,74355727132375418508853392),(492,128108406833255),(493,106115691405456),(495,57430765657765662059315344),(498,104466155389082),(501,95668317429913),(502,128108473950310),(504,17046626407),(507,15637749862),(512,16577650790),(515,1040437),(517,6778593335),(519,17114783846),(520,4899381289),(521,66498041364285305107202188),(531,1040488),(538,15235047526),(539,923333042776555660),(540,55616823408919120069165201),(542,73752592523240602864861316),(548,16040943718),(555,8117526754271327133829),(556,55617007930405251917725829),(557,6979854391),(560,108312768168068),(561,109412279795844),(562,116009349562500),(563,124805442584708),(565,959372835784401053),(567,140203772993638),(568,16040452198),(569,14362787905),(570,131404995551334),(572,7084364968756828586048),(575,9003074083387744739430),(576,116561924366468),(577,125358017388676),(578,609122116668419432823647404168),(580,55616823422429918951276689),(581,179227241136199),(582,1753287),(583,1148545463496523878),(585,11275149415),(587,134701919838310),(589,257522057164195006273020002312),(595,1148547662922252390),(596,1396185707433091110),(597,12214337590),(600,140203102093414),(601,128101628428385),(602,120407396073604),(604,140204511060070),(606,70124449807177977076711526),(607,8449599694786998206597),(608,1099008066819752038),(609,1108014716520022118),(612,12953460894),(615,1148545461617410150),(617,14228693133),(619,61963942288379895728021637),(620,125906229502054),(621,1148555356886392934),(626,70375656841257),(627,869294245496037524),(628,8707655931444424056965),(629,9002835366218879410324),(631,815240602996326472),(632,1513262256791060496),(637,74357387276285060783947878),(640,9076829517442761146470),(641,129205167038566),(645,4990076946455274525821426648367206),(648,1148555356886458470),(651,75566313294082264026914918),(652,9003074085041038983270),(654,140203504681062),(657,1098981125765111956),(658,140200686059680),(659,73752592536779443454361757),(660,990910679573102740),(664,10330559516384881221640),(666,7010586999660439847014),(667,1071986465297473638),(670,123153221943337),(673,9076870066881837711462),(676,1031433178601300070),(677,65289927187904619238072468),(678,7010591510958326489190),(679,7010587006259187490918),(690,6752323580378127450214),(691,1108014716520284262),(697,8781681621609257156710),(699,11879686302),(702,74355948493304303560368272),(703,1148524020402225309),(714,140200686117008),(716,140200551866512),(718,140200551833744),(719,999917878962176150),(720,106114751766686),(729,1008928926708973726),(730,1144037465621479582),(731,1144036915530088606),(733,93393098625440303915671572),(734,120409074065540),(735,986391133604241540),(736,869295895434600608),(737,106115154485408),(738,106114751733918),(742,69218973125745250625945748),(743,73752887684684622807212180),(752,11879653534),(753,106114550341789),(754,7121271975400248189085),(755,1099007517265797284),(758,64986884076261718724296848),(760,66498890031626628634001540),(761,125358017388709),(762,950359038520238226),(763,631415918076849678708571873434),(765,4503237213223493965460985716383892),(767,1720445434923499599),(769,7859263336088862007444),(770,604185167217784900915444359316),(776,73752592536779443454517410),(777,1062977070777794724),(778,108312969625746),(781,8590778469),(783,75566866754954021261688934),(784,15033425985),(785,15302434957),(786,9224353924389826568355),(788,869299743792488608),(789,106115154313369),(791,9408708772937080242329),(792,869295895434625177),(796,6913040425),(799,9224241334399142150288),(804,70375657218101),(805,1026943871617859637),(806,131407411396752),(807,1071965574308085862),(810,1148555360443547750),(811,9003042532902390931589),(812,1008923424519356468),(813,869295895434502297),(820,9408663734191557648528),(826,15301681255),(830,8043699253277296402579),(833,9002853382267797217433),(837,92367567495208),(871,139646433239081),(881,1112518865903722660),(903,11437445230550093021225),(912,13208400242012121243718),(917,64878166155329),(943,6778789929),(948,140203706269886),(949,12885745728),(952,1031430429688012966),(963,619040748924423076706566578330),(968,1071984269763879057),(971,12147957909),(972,3514709),(983,125356540428342),(984,3514697),(988,9003002020299303198868),(992,1098979476296278179),(993,3514649),(995,100065961246871),(997,8560118009301033877543),(999,3514711),(1000,3416379),(1006,1098978926540300436),(1009,3547433),(1010,1040481),(1012,604183656060523896177241505996),(1014,193133457167108237248782532614),(1016,1053967671761666148),(1019,121506639339669),(1022,963870386016935960),(1028,131403183644834),(1037,6980034615),(1042,3547457),(1043,3252551),(1048,89070240825423),(1049,89070240825416),(1051,1126004372998037667),(1053,9076653869361651851427),(1054,774708206148550700),(1061,267426484283635825972804730948),(1067,1144003375592931454),(1069,1026909785281298532),(1072,89070912028804),(1073,3416421),(1074,14056905430107817787460),(1078,1616842849465811012),(1079,3449191),(1089,864780198695960640),(1091,729666712316706840),(1093,954852191243370580),(1102,9002839869818506780819),(1107,1053962173800874068),(1118,73753182904656193365115084),(1119,65894279507321682803384404),(1121,1396149973036736550),(1124,990909029164671124),(1127,8117382639083049926789),(1133,1031425481885515820),(1145,100066833465398),(1161,47152018080079915230937104),(1162,8707894651364685938852),(1165,156),(1181,96718788228420168709496880),(1190,6510092343),(1196,1031425481885556869),(1209,1053962173263806516),(1242,140203706245335),(1252,6510157865),(1254,9003078578194030895252),(1256,986394433817075869),(1272,116555279663145),(1280,74357940935343790536409266),(1290,591806674035683027318484590732),(1300,1148522371134759059),(1305,1908854),(1307,3416373),(1308,7919697985),(1310,1711438234393215035),(1316,3416405),(1317,1387141674270367764),(1323,3383607),(1324,852071),(1325,843877),(1326,8590786663),(1327,6980165697),(1333,71335257271255916770336908),(1334,169328750534676),(1340,604184865318429923084078465157),(1348,966721),(1349,843841),(1352,26297272793356932942602248),(1353,9076798002144061595846),(1355,966753),(1356,1144008871808311349),(1357,75566055071195379099230367),(1360,1711438235131805756),(1363,3383679),(1364,8191345281055680061594),(1366,316941969976585268889523978308),(1367,38689611138754958726660128),(1369,74356833941526190025367704),(1372,1071984268623225001),(1373,1071986469257093289),(1375,7859114700806403817619),(1377,8412530542063915925548),(1379,815246651652546713),(1380,1098984424098439315),(1381,1098979476296114323),(1385,125906430894243),(1387,1098979476296245411),(1395,9039877491847981359257),(1399,9076626847213192241302),(1400,70124191579785292424700040),(1402,70124486700667224745771157),(1406,6494033130150792765585),(1408,1026943871617933408),(1414,8590786615),(1417,73753035317191154599231620),(1418,6778527785),(1419,1053962173263740972),(1420,105560163524672),(1422,1048663),(1423,1148520721666203798),(1425,15637414006),(1426,7919640641),(1433,106115221495968),(1434,1048631),(1435,9408708773487305965718),(1436,1098979476296147091),(1439,11363577188362450542617),(1440,1058448728716058778),(1444,1053962173263904832),(1445,140202833862855),(1446,3449173),(1448,725165861937872960),(1449,986392784549421203),(1450,8590532649),(1454,7859128216003466666008),(1457,8191327264457341984921),(1458,1711438235668676668),(1459,1026937274548166740),(1461,8560320698775009304709),(1462,852065),(1467,267426484283635819374929559620),(1468,66498963701488990584733843),(1469,1099007517265797316),(1470,128657491853384),(1471,3121463),(1473,130857454665837),(1476,7932928714643804045465),(1480,1040502),(1481,127),(1486,1040449),(1488,17047060524),(1489,1098981125765111972),(1492,99517815881782),(1495,3383639),(1496,9002826357370692771973),(1500,852023),(1501,1048629),(1503,1053962173263822902),(1504,852021),(1505,128655344099495),(1506,8707786537483153735837),(1507,7919689801),(1508,843849),(1509,12544168821175362166809),(1514,604184865318240770800217137285),(1515,8560320691625230835845),(1517,628940037776913478527738871934),(1518,70375657103433),(1519,126035017979635242799349786),(1520,17047142519),(1521,968375087236694163),(1522,1144013821423296638),(1523,3837377677627759034388),(1526,1031430429688086697),(1527,852055),(1529,995412078766850101),(1534,1144031415488389246),(1536,6899897530218219479124),(1537,8412706197842211086484),(1540,8265100700813488201824),(1541,11437373172956055093273),(1542,819750800968704165),(1544,1387138925357015076),(1546,70376663867465),(1547,65289853454972069885542548),(1548,8449451058406706356308),(1551,18135842874288826065518600),(1556,1144019866924589109),(1558,73752740128746430700650644),(1559,75565759788164616591442071),(1565,8117346601489669456017),(1566,7919698017),(1572,794679),(1573,1058441031597719692),(1574,139646567694377),(1575,4899479593),(1579,869299194036560032),(1580,869299193969451168),(1581,75566940623001156505100451),(1583,15033229408),(1585,1053962173263708200),(1586,6778593333),(1587,7919689769),(1589,14362787944),(1590,6980116545),(1591,106114214789273),(1592,125356540199009),(1594,237708063957665923211175526406),(1598,105559626350633),(1599,1071985917890527405),(1600,1148547111555825837),(1601,125350835658793),(1602,106115221528736),(1604,130855642439825),(1605,6383294111765882896529),(1606,14362787959),(1610,73751559361460586662789268),(1613,106115624181920),(1614,53331213426729),(1615,116555279802452),(1616,105565331128384),(1617,7919673417),(1619,1144019321196298385),(1620,1044961020786090153),(1622,92366023991336),(1624,1008898683427356745),(1625,1044961020786090148),(1627,8590762025),(1628,8590762057),(1633,130856716443824),(1635,96718788507646094385455145),(1636,815240603533221972),(1639,1098984424232886436),(1640,100067638698036),(1641,11363577188362718978073),(1642,15301681193),(1645,89464347776934416151093256),(1646,8590975080),(1647,116556823167017),(1648,11437512782895235981337),(1655,1008905833206161504),(1661,140204243247326),(1662,999917328065290387),(1665,8707732492637753811089),(1675,1031430429688012948),(1676,9003002018649834152084),(1684,2941257),(1685,1878051627853299780),(1687,11806492703664705503277),(1695,1026937274548355156),(1696,73753035317191154599469229),(1700,843817),(1701,1908823),(1702,8590778409),(1708,852033),(1709,9408839395470833500358),(1710,7969822189595405746312),(1714,1148555359705112759),(1720,1126004372998103194),(1722,8560118005452542083217),(1725,7969822190145161576581),(1727,98967589724219),(1732,9371761233896812986494),(1734,74355948497810652570755219),(1735,15301353513),(1736,8560118009301034123397),(1740,1053968221517553861),(1747,1071984269696827553),(1748,9076626847213796245663),(1756,70124486700667224745771140),(1775,117659958812713),(1778,794707),(1784,64382126009540375590707349)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456476 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a0414080690335 0x4c1118c090d12 0x740b08380818f 0x282460480c709d2) (w 0x15fc50e876f00b6 0x88c4dd83330182 0x33bc273401d8026 0x744bc405b8026)) (q (w 0x244d3822300b6 0x2484009801f1376 0x7631889ba8013 0x7e19d83bd03c1) (w 0x1cb4009877b1376 0x279c3238b93143a 0xe6202dc0091282 0x1c1c29e40c78c7a))) (q (q (w 0x287422884211326 0xcec00489411726 0x4c47f80011376 0x218c10840d39412) (w 0x20bc07080db1492 0x15c236849f17ce 0x82c4f38a1909da 0x2f14319804d0d76)) (q (w 0xa040ec84bb0d12 0x108c26d83210e7a 0x27dc4e788d5081e 0x26ec19d80091282) (w 0x36623880130002 0x178c06c8b931439 0x44dd892101a6 0x34e62f8a0911fe)))) (q (q (q (w 0x18843b781d70015 0x28240098a1d01ba 0x18ba005c0d31242 0x2a2c4dd8b510676) (w 0xfcc5ef40d98026 0x269c40081550e6e 0x1094211821b0bee 0x1144003857f07fa)) (q (w 0x4c21d833b03ae 0x264c1a580091282 0x26ea06cc92101b2 0x282400580d9049e) (w 0x244a0870301a6 0x2874063899281b3 0xcec1de801f003a 0x3644bc80c90876))) (q (q (w 0x34c00489410026 0x7c5808192803b 0x7e009800909b2 0x39c0d983770ec5) (w 0x16541488c3b1912 0x80c2bf8451084a 0x840058007081e 0xcec0eb801f12f2)) (q (w 0x248450480130876 0x25e2005c01d01a6 0x2c4dd825500b6 0x105c226400b81a6) (w 0xce40e585e30b42 0x7e16b8328803b 0x32c202dc3ef1275 0x31e01089e70012))))) (q (q (q (q (w 0x4c62f84d912f2 0x34e3238bb88193 0x4c34086890501 0x2c063865881b3) (w 0x1a41a38c7e818f 0x181206dc00b0026 0x37617686bb098e 0x37406c89b50325)) (q (w 0x63410a852b0abe 0x369c06d8c2d0c46 0x76c06081cb08e2 0x317c0058b510bc6) (w 0x240648b01018e 0x306009833b0876 0x173c337861f0abd 0x340c174821501a2))) (q (q (w 0x1a04281816702de 0x1a42c480db035a 0x317c005818f030a 0x326c19d80c70192) (w 0x30b2068c0130182 0x344037862301b6 0xcec06380c90016 0x300c61640d18026)) (q (w 0x2c068844900d2 0x30406380c918be 0x264c064815880d3 0x30422a8069076e) (w 0x4e49080130676 0x26ec3bd80090111 0x192c4bc40138026 0x32400580130df6)))) (q (q (q (w 0x138c30c40098012 0x2f244ef400b89be 0x845e389de8027 0x2263b785fe80d3) (w 0x1da2060c00113dd 0x31e10184cf1696 0x33c02a80c111ed 0x97c25c809e80ab)) (q (w 0x1234247830d0dd2 0x31c2ca89b300aa 0x101c50182030f22 0x104449c806907ee) (w 0x20c202ac1bd0012 0x1a600d80190022 0x22060c1df0011 0x77400440c78ab2))) (q (q (w 0x33e2c680088193 0x22068c58f0011 0x13cc00440d98b16 0x3762d4800881b7) (w 0x22070c5a50011 0x16b4004410f8b4e 0x4fe2d580088227 0x220a0c5c70011)) (q (w 0x172c00441558b92 0x59e27c800882b3 0x220b7c5d10011 0x154c004418d8aae) (w 0x66e0f280088327 0x220d9c5850011 0x168c00441bb8b0e 0x74e0e9800883b3)))))) (q (q (q (q (q (w 0x220e8c1d10011 0x79c00441cd839a 0x77e0f1800883bb 0x220f0c5db0011) (w 0x175400441e38ba6 0x79e2eb800883cb 0x16ca004c5d90011 0x16e42da41ef8b72)) (q (w 0x7ce2dc855e83e3 0x156a0fec5b90b25 0x194465442098b72 0x5161da81448423) (w 0x196a109c70d178d 0x106c012421b876e 0x2ce25680b2804b 0x1c20ccc04d0331))) (q (q (w 0x447b407187ee 0xebc182421d9366 0x8c600189128443 0x27ca128c0dd0105) (w 0x37467d42578426 0x78a13cc71504ef 0x24e213fc1e50172 0x444323898b05a6)) (q (w 0x22843e7853b0e46 0x12c4501876f0bfe 0x1c1427084df0272 0x1c1465142818426) (w 0x123414089fb050f 0x31c4f988f713be 0x3640f142918326 0x109c50141e381b6)))) (q (q (q (w 0x6cc0348cfb0527 0x1fa214fc29103c6 0x20c200829f0a0a 0x2340458085050e) (w 0x78c25284a30942 0x1544b886fb0c82 0xa7e4ef89fb0522 0x24404185051ab5)) (q (w 0x22450189df0426 0x18d4005886f113e 0x23404580850e06 0xa4425284a30942) (w 0x2e4fd829f0bbe 0x7a404f82b502fd 0x3f408181a302d2 0x9fc2bc801706be))) (q (q (w 0x6cc0f286110a56 0x95a00bc73d0a0e 0x1a467d840f0e2a 0x78c5c98a03002e) (w 0x277c148800b0dee 0x5e11688308017 0x277c02a800b12e1 0x11a469484988017)) (q (w 0x183c381863b0c3a 0x20c4125820504b6 0x41407e80f115ea 0x138c26f84dd0b9a) (w 0x1544b882370dee 0x262c08a89b28107 0x1544b883b10776 0x27cc14088f682d3))))) (q (q (q (q (w 0x5fe0c980c7062e 0x5fc32881690105 0x94450140838016 0x22c04287010e0a) (w 0x129425184a1011a 0x191c0bfc72902d3 0x277c00580831272 0x2e0bf800a8107)) (q (w 0x27ec005864113bd 0x262a005ca970106 0x1c1c4b88a030462 0x21400580210e02) (w 0x128c250808d0116 0x8dc44e400b894a 0x12c40ce82828107 0x262c1838a030406))) (q (q (w 0x182c3078037057a 0x4e41f682371626 0x1544b886f90016 0x90400b408593be) (w 0x22e026860e802f 0x277c04280d31271 0x195c126821c811b 0x27bc3078b13006e)) (q (w 0x1544b886f90016 0x80c14940d393be 0x181c24084c70d6a 0x34c12086470016) (w 0x262c0428939009a 0x1544b88139011a 0x1cf4149417f93be 0x1a14034850f0dea)))) (q (q (q (w 0x5c0bf8b7b0c12 0xf3c1ad804d01a6 0x24e4323808d1316 0x1544b886f9010a) (w 0x2ab200bc13913be 0x13742c087791bca 0x15600589ef09c2 0x79c35d82e10ed1)) (q (w 0x280c339857b0406 0x1c040b48b770a2a 0x292414486c30d8a 0x11b424c8055105e) (w 0x18cc1fb89df1272 0x2c4f784df09ba 0x2dda042c01713f6 0x80c320846d1706))) (q (q (w 0x1b0c3808a0313be 0x2c4f784df09ba 0x236042801713f6 0xa241018ab91271) (w 0x1dec3b789b31406 0x21400b89fb01ca 0x1a2042c9df011a 0x1a606e89b519f6)) (q (w 0x13844f987050599 0x1a2046c00b13de 0x21402a80db0406 0x20b45d7808d0802) (w 0x27bc23684df0932 0x27ec4ef86410016 0x22202ac4dd002e 0x2a9c02a8a030e02))))))) (q (q (q (q (q (q (w 0x19042368499105a 0x27bc26f84dd13be 0x4c00b89fb0016 0x4e11b8ac28017) (w 0x5e4748001129d 0x280202ac57705d9 0x31f449840698ae2 0x2262f285c0810b)) (q (w 0x18aa046c06f07b5 0x77416740d38436 0x5fe130854282d3 0x9840f1cbe30919) (w 0x18ec4f141e98a92 0x8760058c748437 0x712118c00b05a9 0x2c3f641c58016))) (q (q (w 0x6560058194849b 0x872005c00b0085 0x294548840d0146 0x295c67085bb1816) (w 0x841a683730fe6 0x28e1d981ea8087 0x28c46d8b671ab1 0x23ec07a8271058a)) (q (w 0xd6c05081c2814b 0x100c4c78a0f038a 0xc6402d8cc71a9a 0x22644128d2f01f6) (w 0xfe418d88cd0e96 0x1dec47d80a30e6e 0x65444c405b92ea 0xfe433c8aaf0e9e)))) (q (q (q (w 0x2d9c052895b0636 0xe0c37c820b1416 0x3d42bd82710d06 0x28e2051c0cf11f6) (w 0x2944ad40f593e2 0x263c38380f4814b 0x33c47d80a30766 0x15ec02d80a48147)) (q (w 0x28a02dc0cf12ea 0x25d402d89a30ef6 0x8ec625405b819e 0x22fc5a0800d02f6) (w 0xd7445382230cfa 0x2f8413b8c8c8147 0x103c32a40a58dfe 0x7741a2845081eb))) (q (q (w 0x126224804881f7 0x1ca20bdc1bb1235 0x109a0e1c63d07e2 0x249a0e2ca0f16ce) (w 0x6cc16e41eb819e 0x33c48d421d81b2 0x1bdc2f3831284a3 0x9de081891a84af)) (q (w 0x2f8416782670341 0xa244f642818dfe 0x84140897e8523 0x7740e9809f0522) (w 0x170c5f041c38386 0x70c148802112fe 0x31345c9877b1382 0x70e5c986cf1726))))) (q (q (q (q (w 0x872140c57503e1 0xa4602681e10092 0xfa0f5c1eb141d 0x282a01fc74302ca) (w 0x58405a4293993e 0x2d61118189031e 0x68c0358179048d 0x2d45bc888b119e)) (q (w 0x88c1ae8cc9007e 0x2d61e7817e80d7 0x5e633f8685114d 0x1d9a0bfc5e10d79) (w 0x26da123c71501ba 0x59c3b4859514be 0x1a24453429f8d56 0x3840ac8c810d76))) (q (q (w 0x74c04f869f0302 0x1a0445341598676 0x6ec0f342a58d12 0xad648e82a98182) (w 0x2215ec0c108a1 0x50c13142c982ce 0xf6c507898f1346 0x2c4a0a1c595059e)) (q (w 0x8dc37c83ed14f2 0x2c344c742638272 0xb363bd835b0597 0x263c3838a970375) (w 0x27c412641bb8856 0x28e40cb80a705ea 0x20943aa8441087e 0x23344468899154e)))) (q (q (q (w 0x1cc438089b70ef6 0x65e5ce89b6814f 0x1460288a291115 0x7f449e80a300b5) (w 0xbac57e84d5066a 0x584037888b0476 0x26dc48e836f00d6 0xd74312841b07ae)) (q (w 0x22fa02dc5750e7e 0xd7402d83e11912 0x247202dc5750e7e 0x8ec17640a38bc6) (w 0x1ac51484d51116 0x1561528054849b 0x229c155809f00e6 0x15d40d783e10566))) (q (q (w 0xb4e39f835d07c6 0xb4c16b824d1239 0xaac04f8073106e 0xf8415988a7035e) (w 0x1cfc1ae83e30aea 0x222c0b0891c80e7 0x1ca126c2290476 0x1ac0b540738ec2)) (q (w 0x283a065c7f70196 0x1664169416b973a 0x16e039824d00b6 0x139c126c1c31279) (w 0x32c02d816b136e 0x93202dc575035e 0x7448e40cb8776 0x5602d80150196)))))) (q (q (q (q (q (w 0x32e0e981dd013d 0x283a0d7c06b1239 0x6d41f1873f1726 0x15a40d742d386ba) (w 0x332464542d583e2 0xabc2cc891d05af 0xb5439f83e71ae2 0xb9602d82d306ba)) (q (w 0xb842b48cc303f9 0x1cc172873f1ae2 0x6bc02d82d305aa 0x283c00a8196835f) (w 0x229c6448598802b 0x1cfc03980e11ae2 0x16c5a081af002a 0x6ec02a401586ba))) (q (q (w 0x1bc035842f045e 0xfac16b40558b32 0xe0c57e83c507ae 0x32202dcc010446) (w 0x8ec44582bb152e 0x88c600805500b6 0x15dc2158599085a 0x1c0c48e841b085e)) (q (w 0x15639f801501ea 0x20dc36b80511239 0xd7439f80550ece 0x1460b58015802a) (w 0x306400e83bb0389 0x247402889b7002a 0x116c15a89b6802b 0x38407a8635053e)))) (q (q (q (w 0x283c54b82a50e7a 0x7650587071726 0x65c028c3af0111 0x26d45034055923a) (w 0x93c39282030e0a 0x4d202dc77b0c86 0x24f40208cc90c36 0x26dc3bd891d00b6)) (q (w 0x154507873d0442 0x744c782a51416 0x86c260401d8d0e 0x327c50586f9047a) (w 0xcec6ac89b68083 0x16e50a82e880ab 0x15435b86bf099a 0x12bc00e80150082))) (q (q (w 0x16c03c891c80d7 0x16e2578015003a 0xdac2a283ad0595 0x1da406181ef0dd2) (w 0xd843bc84ad081e 0x1cc66e8a0e80e7 0x26c5e183091116 0x1de411d82290096)) (q (w 0x36c1768a6b05d2 0x15402d86bb099a 0x7400a806b0c66 0xebc165404b895e) (w 0x11541de806680ab 0x2b40be807a80b7 0x139c1768c85005e 0xbe19d822f0776))))) (q (q (q (q (w 0x1440608c49131d 0x18cc253406b923a 0x295c38780550386 0x15ec1a98747111a) (w 0x114402d898f07fa 0x1cdc03584550b86 0x24f419d80151346 0xbe00e804b005e)) (q (w 0xcec22880fb02b1 0x1c1c51986be8097 0x10842ca898f02ce 0x1de43b78a0f0096) (w 0xbe00e833b005e 0x9c412784d91a7d 0x12e01789b70ef6 0x297202ac2030a6d))) (q (q (w 0x29a02ac0550436 0x16e4db83ef080a 0xb1402d8055141d 0x1dec1f78749003a) (w 0x268c39b802f136e 0x56025893d002a 0x1ca400a86730081 0x297a00ac98f0e0e)) (q (w 0xa5200ec9e30c76 0xec413083f7066e 0x313c49e402f845e 0x7400a802f13c6) (w 0x14448e401d936e 0x51200ac015003a 0x115200ec2cf03ba 0x2e24503404183ba)))) (q (q (q (w 0x296c505404b84c2 0x1561fa8a3c80a3 0x268a02dc5950899 0x1ae1fa891d03f6) (w 0x1a346248243131d 0x24f41fb84a70572 0x1ce1018a0b0ebe 0x1a340b385950a39)) (q (w 0x1ee10182b90d7a 0x129a044cd4b140d 0x7740f3407b80f6 0x229c0a184f71986) (w 0x3744da8cfb0ed2 0x256c039807b0112 0x1ce101840f1416 0x24f43b4875f0225))) (q (q (w 0x1cc2648341084a 0x80c01289a307ea 0x282c00a895b081e 0x1064228402580a2) (w 0x327c17140738396 0x9450780898e02 0x22450540259416 0x1c14025898e8113)) (q (w 0xefc3bd8a39161a 0xa4c1668b15127a 0x1445058025136e 0x146138806c8097) (w 0x23ec0288cb71279 0x1dec0448a0f0096 0x545058025136e 0x12e3bd8cde804b)))))))) (q (q (q (q (q (q (q (w 0xcc41ad83af0bd9 0x5e425381990176 0x12c4101848d136a 0x1be402589b7049a) (w 0x12e49e8025009a 0x268c5b28b7f0951 0x9845d1806b131e 0x26dc3b883bb0496)) (q (w 0x544ad876f173a 0x1be411b837d0ce6 0x67200ac0250096 0x5450784b10406) (w 0x12c11b837d02f2 0x3d200ac0250df2 0x18ec171402581c2 0x12e00a870913c6))) (q (q (w 0x283c02d81db1239 0xcc405140518096 0x12c507852500a2 0xeec6a4893c8097) (w 0x1ad2025c0150096 0x52028c609098e 0x12c4db877b14ba 0x222a00ac0150436)) (q (w 0x2b4c37c8acb12b2 0x357418080b68097 0xefc1ac826302a6 0x8dc307802d006e) (w 0x16e37c813907da 0x1ae3bd801503fd 0x20a036cc6513d9 0x27a041c6f9077e)))) (q (q (q (w 0x45c07384390242 0xd7c5b588568113 0xefc07e83890de2 0x28e04182370df2) (w 0x2f8454483411381 0x98c589835904c2 0xefc1f680a30272 0x9ba051c2370df2)) (q (w 0xd6432b8299065e 0x1be41df800f00be 0x2f941c4400f846e 0x1be4007885706be) (w 0x19440518083046e 0xd6c5c4400f877e 0x1c145f08261142e 0x2882051c3bf0e06))) (q (q (w 0x27b4051800f1946 0x362401e8382801f 0x249c1dd8b3915ae 0x2a5c0608b328147) (w 0x27041dd892717c2 0x29e00789050002 0x2f84056ca891381 0x2dc37d80a2816f)) (q (w 0x2702051c0a7141e 0x312053c0a30736 0x450786fb17fa 0x28c0078905014e) (w 0x2f8c58e8a16801f 0xec43bd861b04c2 0x28846c480a70146 0x283a007c00f046e))))) (q (q (q (q (w 0x29e2c480a3800e 0x29c16e85910145 0x614209803d12fe 0xb7201ec2231382) (w 0x5840b2885709ae 0x10642d0803d07ae 0xf6c03784170bc6 0xb1a051c2231382)) (q (w 0x1de407240a78d02 0x2ee0108396816f 0xb7207ac21f0639 0x1d4159885716a6) (w 0x88c5e282ed05ce 0x584015885681f7 0x10ec01e402b8446 0xb7200fc01f06aa))) (q (q (w 0x7a015c1650056 0x28c01583e505b6 0xcec07d401f8876 0x7e00f8d0307b6) (w 0x5dc21d81830079 0x2340c2403d8056 0x15ac2b4803d0bf6 0x5dc00f84d505ba)) (q (w 0x10dc16e401f8056 0x178c0b981650556 0x7c5ed81770346 0x132c05e809e8057) (w 0x135c01482ed0556 0x5840ae8857006a 0xa611180790316 0x1bc03a85bd0c7d)))) (q (q (q (w 0xb743a181650826 0xb6401581710052 0x1d4053401f803e 0x12bc25b867d10ae) (w 0xb0200fc223003e 0x74c22940298aaa 0x97c461809f07fa 0xae1ab8d910496)) (q (w 0x123201ac1d905b9 0x11c412f830d0ae6 0xfb40ee81d3013e 0x26b400f8926807b) (w 0x31ba03cc3f31532 0x1dec4e08779007a 0x19e407a408d8ede 0xd0400e844c8147))) (q (q (w 0xc041d2401d876a 0x2f63b98b34814f 0x1a414b804507ed 0x1e1c1f382070402) (w 0x1bc05584b50b7a 0x6240c580ef0202 0x16dc0fa84b702ca 0x1cc1ed816703ce)) (q (w 0x33c06083410132 0xf0c0818188808b 0x7842db80c702ca 0x11441ed816703ce) (w 0x7ec06780c100e6 0x6240818df080d3 0x30403484c902ba 0xfa034c1fb019e)))))) (q (q (q (q (q (w 0x79c0f085b70a42 0x1cc1ed86df02ce 0x1a41a08099008a 0x79201fc0cf0182) (w 0x142423240458aba 0x77c0e8809e80d3 0x3d6073891680e7 0x1b5c21485e7057d)) (q (w 0xcdc08d8da90746 0x4f404082ff0bc2 0xee41b28259044e 0x34c5ce89b08103) (w 0x20cc1b3866913da 0x3ee030805f0102 0x3d40a48b2503bd 0x45c5ce89ed0cd2))) (q (q (w 0x34c4d8870306ce 0x27a41dc863301f6 0x245a07ac63b0c6a 0x1784197811b08b2) (w 0x20407a883306b2 0x18cc31d863513d2 0x1c0c39540818772 0x20452c40f58102)) (q (w 0x40637d803081f7 0xc607c86f90061 0x34c4dc82fd142d 0x20439240238046) (w 0x8c509848d0a92 0x26e450b87010eea 0x8e07d808f01a6 0x5b2047c6fb0189)))) (q (q (q (w 0x6b42ba8281163e 0x143404480d519fa 0xee42a5818d023e 0x6340408c3c8113) (w 0x15940d5854b0e06 0x47c57780d306b6 0x2442040c3b90e3a 0x34c08f83b908b2)) (q (w 0x2704259829a818b 0x9741ef84310606 0x63406280950136 0x47c1dc805f029e) (w 0x34c040896b0042 0x98404880888103 0xd9c5f1812904ba 0x2bbc06980811106))) (q (q (w 0x2061dc871d023e 0x20406980e71221 0x3cc48840898046 0x34c04080891106) (w 0xee438e811f15de 0x3ec29a40818046 0xf4a044c023023e 0x35ec19281df073e)) (q (w 0x22438e811f0772 0x542062c023031a 0x2d8a06ac06103be 0x35404f81b50122) (w 0x41c5c4825d04c2 0x47c1dc818d018a 0x202062c0890046 0x35613080c501ea))))) (q (q (q (q (w 0x8c37983b91712 0x3ce1ad856481cf 0x15944918703016d 0x245c062835b0062) (w 0x242a018c023023e 0x3143bf80311776 0x297c1b540318102 0x2e2414d86f10c66)) (q (w 0xee412e83030622 0x1c7402f80890102 0x116401840f58046 0x8c08f83b901ea) (w 0x10e45dd80ea8063 0x7c43bf88610b3a 0xee45778031096a 0x15440da80c50102))) (q (q (w 0x8c08f871d01ce 0x2e744bf40318112 0xee406a8be28103 0xdd2018c0230062) (w 0x9845f1846307ee 0x1c7457780310122 0x8e1dc8023023e 0xc61d9835b0161)) (q (w 0x152a044c7050511 0x2c61d9835b031a 0x1af435f865f00b9 0x114a02ec65102ce) (w 0xc144b240c58196 0x39e5dd894881ab 0x18cc31d80130979 0x19a4030872301ca)))) (q (q (q (w 0x8c382835b12ca 0x2e744a7877b002e 0x2b9a075c955129e 0x7e413283850122) (w 0x63407c80e9107a 0xecc1ad80b11712 0x3a4044895c81d3 0x24a464e892912aa)) (q (w 0x5c4a7895501d6 0xc48440179292 0x2acc032400392ca 0xec42fa838901fa) (w 0x142437286fb06b6 0xc4a440658a0a 0x253c5ce801712b6 0x328c4aa40039776))) (q (q (w 0x253c3bd8002802f 0x1d9c54b80e08007 0x1c5c21080210e7a 0x84c4aa40898006) (w 0x1de4074c24712ba 0x3ae0618635073a 0x2582074c0e90185 0x108436c86f701d6)) (q (w 0x1cec6b240eb8006 0x52c1e3892881eb 0xc32485110dd2 0x1ba459180b281f3) (w 0x18ec4aa41038042 0x258408180c30e4a 0x3ac210802101f2 0x30e00180f5162e))))))) (q (q (q (q (q (q (w 0x3a200bc021002d 0x1aea074c0030842 0x3ae3ac81130992 0x3e60c080cb03cd) (w 0x3ac342801712c1 0x3a406c80db01f2 0x3d458b80c30ef2 0x5e001895b0112)) (q (w 0x8400b8b9112c9 0x25242358908802f 0x5e001895b002e 0x226001876f01a9) (w 0x20ec13283511251 0x22448480ff107a 0x1b6437c83a512c2 0xd6c66783830dae))) (q (q (w 0x2245dd40c38006 0x74c26440d59292 0x3ae0d2844c81d3 0xe9400180f5874e) (w 0x30c06a86ed0dc2 0x3e614489548187 0x3542f186e1014d 0x113c06183671212)) (q (w 0x222053c003089a 0xc0538ccf0db2 0xe0c36b8d8c8113 0x2240738367199e) (w 0x1152044c0030186 0x29e3b980cb0992 0x30e00186290111 0xc16781db1211)))) (q (q (q (w 0x2592044c0890186 0x108420e841f014e 0x1132053c003089e 0xc061c44f01d2) (w 0x5c071810a81ab 0x24a200bc0890416 0x34c00140138026 0x3a400b88e881d3)) (q (w 0x6840758b36802f 0x1c5c00b894906b6 0xc3f289650842 0xc21080c2802f) (w 0x5c06a40e9802e 0x3a466e896481ab 0x191c320801281d3 0x39c4aa808901d2))) (q (q (w 0x35420e80cb014e 0x24a2009c003002e 0x252401083b501f2 0xe0018013075e) (w 0x253a009c4c90579 0x1c1c07c40179512 0x226001894b1252 0x80c4da82b9162d)) (q (w 0x1c1c3948bc90c66 0x2241a080031296 0x1c1c00b827912aa 0x5a053c0031296) (w 0x5e001894b0e0e 0x2f2431984b100f5 0x1c1c4aa848d0e52 0xd0405380031296))))) (q (q (q (q (w 0x11200bc089002e 0x5c5d04005800a 0xc4a58707152e 0x5e09c808a8007) (w 0x2aa203dc6df1a31 0x64c0ec859f0f8e 0x17cc1c540898a0e 0x116a045c52f139a)) (q (w 0x64c29540a78c82 0x328c4de40d58a0a 0x9941e7836c81cf 0x64c54940e9886a) (w 0x15633c805481d7 0x142a07cc33b0005 0xa081c1e904c2 0x19044b741079966))) (q (q (w 0x4544b5410b92f6 0x4861198002823f 0x4a647e8001140d 0x118a09ac0011201) (w 0x50e00d80110032 0xc320a2c22b0005 0x130c2248401091a 0x24ac09c814a829f)) (q (w 0x25bc320864712f6 0x2a24381870712ce 0x1c82040cd590102 0x1a1c001414b8e06) (w 0x240405a88e682a3 0x80c47a86410c8e 0x54e38089050e06 0x1cb20acc23d0005)))) (q (q (q (w 0x6820a9c77b02a6 0x10841d780f581ea 0xd6c37f815311e2 0x1c04482802111d6) (w 0x146342805082a7 0x23c20b0c1530e4d 0x30448d416b973a 0x305c01c852c82db)) (q (w 0xe637b83bd01fa 0xa0b8c01512e9 0x66c1de8173990a 0xe423e846082ef) (w 0xef40258ac915a6 0x1dbc123897e8073 0x2ec1c883fd0ef2 0x1e603c8c288097))) (q (q (w 0x5e64c180231261 0xa0bec4610a59 0x73c08e41818556 0xac204dc3c10136) (w 0xf3c08141838bde 0x14e0298cda830b 0xa0cbc22f0005 0x8ec0014199866e)) (q (w 0x6863448002833b 0xa0d1c6810005 0xb9c00141a585da 0x6be16282be8357) (w 0xa03ec2c500f9 0xabc00141bb8666 0x1d603a8002838b 0xa0e7c2c50d19)))))) (q (q (q (q (q (w 0x15dc001406f80de 0x74e162880883a3 0xa0f7cc9b0005 0xb0c00141f19a82) (w 0x7ee563800283f3 0xa0ffc2110005 0xa340014201841a 0x83618a8002840f)) (q (w 0xa0d4c2c50351 0x115c00141838306 0x86e29b80028423 0xa10fc4d90005) (w 0x11c00142218f82 0x88e3128002808f 0x35fa017c02f0005 0x7c0014229858a))) (q (q (w 0x7e09a89bc8007 0x2d7209ac19d00d1 0xdec21e422b81fa 0x221a0cec361033a) (w 0x64008822f801a 0x83409a838a8467 0x8ee464852f026b 0x23b200fc01f1415)) (q (w 0x8f64c1898f0002 0x179a121c635005d 0x6c11942478ca2 0x936230860e8467) (w 0x93e47a800113c5 0x10a12cc163030d 0x1dec4e0404381c6 0x9be060818e84bb)))) (q (q (q (w 0xb3c04f80470785 0x9bc0c4806f035a 0x30407c845503de 0x5145e384c0808f) (w 0x84402380ef10ae 0xdbc09680cf0182 0x11e0a886f70042 0x1b451089ed124e)) (q (w 0xfa0a2c021015a 0x35c06a892713a2 0x22401d8a16835b 0x312044c12d1332) (w 0xd0432883b5065a 0x7bc15b894683df 0xb740d68089082a 0x4b4342867f043a))) (q (q (w 0x1b451086f713da 0x22612a89c1028a 0x36642df85bd07d1 0x11245b581d305f2) (w 0x2f1c09c847f0a32 0x2aec35f816707b6 0xadc4a383410ca2 0x288437b89ed0042)) (q (w 0x9544e0814500da 0x105400940898112 0x3540c4803f02ba 0x35c49380cf0182) (w 0x1b451086f70112 0x2aea009c2551382 0x79c33f81670c9a 0x22632885b71b32))))) (q (q (q (q (w 0x89c04f806315e1 0x58c154885702ce 0x85429780890aea 0x19445eb80c10682) (w 0x6b637b80cf01aa 0x215c2f4822704ad 0x2f5c0d6815f02b6 0x36c08441ad8ca2)) (q (w 0x14ec24887288213 0x20143e187cf0266 0x266412581110176 0x25c3038517052e) (w 0x6fc0fa867f0a5e 0x79c35f86bd0b36 0x25404981670156 0x285c0d6818700fa))) (q (q (w 0x33c0608bd701aa 0x8409680d7124e 0xd0432881090dee 0x25e4f68411128e) (w 0x123401d85491331 0x97c261403b942e 0x4fc0ec809f05ba 0x1004148859f02ce)) (q (w 0xf401d81930a0a 0x1f0c0978bc7021a 0x42404b83730ff6 0xd344a383410ca2) (w 0x270400989ad0822 0x1b4510814504aa 0x150a009c02113da 0x15e204bc47104be)))) (q (q (q (w 0xb7445e81630db2 0xa5c26186ab09f6 0x100409c86510ae6 0xff40af81b68157) (w 0x266433f88c305ba 0x92c23a82610d6e 0x4fc0f385510156 0x30620086510212)) (q (w 0x59c024803503cd 0x25c060809f006b 0x100427e857b124e 0xf401d8bcb0a36) (w 0x4244f68bc9092a 0x44e083410ca2 0x295c1a68c1f009e 0x8439487990fe6))) (q (q (w 0x1fec3e1812f021a 0x4c50780e319a6 0xaf401a83da809f 0xec28d857b124e) (w 0x1ca45e48495007a 0x1fec3e187990a62 0x194408480e30042 0x283c00089c10682)) (q (w 0x27b402789ad0026 0x2cfc00e8998806b 0x283c00089c1006a 0x1b451040138026) (w 0x26b2009c013003b 0x251a001c2170006 0x4e00980358386 0xe1bc8a6d0005))))))))) (q (q (q (q (q (q (q (q (w 0x4e03c81bd0025 0x25fc01dc00f0069 0x7aa009c013007b 0x7aa027c43b000e) (w 0x13c01e406d8002 0x27a01ec06d1382 0x59c2008947012e 0x57c15480450386)) (q (w 0xdc01981870aea 0x6e40968b13002e 0x144c09c803d0026 0xb7400089c1009a) (w 0x157200bc6850cfe 0xce0f081e703b2 0xcc0b3807d0315 0x89c11c885702c6))) (q (q (w 0xb7400b81c3128e 0x6e409686850cfe 0x7c4493803d0026 0x270402685130272) (w 0x4fc2ae40178002 0x4240f081e70992 0x4e400b88bd01b6 0x4c0dc812d009a)) (q (w 0x44e08513007a 0x251c20a81ee802f 0x29b40018999135a 0x1c2001c0791496) (w 0x1f2a01bc341076a 0xff465388c300c6 0xae04e84530056 0x2ac086824b0095)))) (q (q (q (w 0x4fc0f3897f0182 0x184c3558572808b 0x18c147828b005a 0x27c09f81e7008a) (w 0xcc16e402d8212 0x1450b40338092 0xac0198167005a 0x125c08480371332)) (q (w 0x5c1a086d90dba 0x1c9c5e38947009a 0x295c5d787c30386 0x38c00187f30ff6) (w 0x4b401d897f0042 0x144c01e80130372 0x27b449380011382 0x1607782588007))) (q (q (w 0x5e113825b052d 0x14bc0c3815b0111 0x149c07780050326 0x1f400b885700d2) (w 0xd0408486f700c6 0x71a002c65117ae 0xd3c3e682310322 0x28dc3e88a4b01be)) (q (w 0x140412580bb1002 0x2fc0778abf0dce 0x140200bc7370696 0x89c12d813d0dce) (w 0x26b40d7801710ae 0xfc09585750222 0x64c18b85b7142e 0x59c0f081e70092))))) (q (q (q (q (w 0x1405080950126 0x6e44ed88e1025a 0x10ec1c7803d0026 0x11c3288bd700f2) (w 0xc50789ed124e 0x27b45e3800f12fe 0x1c1c05680350e0e 0xd400780a8800b)) (q (w 0xb3c02e81848027 0x251c1a083b503de 0x266400989c10386 0xc50786f7000a) (w 0x3c4bf801d025a 0x3c19e4003806a 0x1de4002c1c3128e 0xecc13940038006))) (q (q (w 0x4140068b5c801f 0x152009c0fd01e2 0xc48240178ef6 0x9744cc80d30007) (w 0x9442954005800a 0x28845e4808c803b 0x144f68bbb0816 0xc01a803b12fe)) (q (w 0x24b2002c0250007 0x2cd44964025822a 0x97c1fb82fa8057 0x3342016c6e70de2) (w 0x47c4b340338042 0xb6238802c806b 0x1ca201bcbf312d5 0x1ac4db403b863e)))) (q (q (q (w 0x18dc2368b76807b 0x84c153403f8bbe 0x24c4000893c808b 0x18d431e8942808f) (w 0x12e3218cac8093 0x26f2027ccd51285 0x2c44dc4055973a 0x1ae0e6891a80bb)) (q (w 0x25aa036c0c91235 0x43c54d407184f6 0x1aec1ec847080f3 0x75c48d407d8d7e) (w 0x2362c4891a8113 0x30a049c17b03cd 0x25e1d785c302d2 0x14aa04ec18f1235))) (q (q (w 0x28628380c70366 0x1bec295807b0269 0x1bec379813480f7 0x1c1c66a8a388153) (w 0x2b620889e88157 0x246a058c0dd0005 0x80c00140bf83f6 0x32607f891a8183)) (q (w 0x202067c3ff0725 0x12bc05940dd85ee 0xd6c07a40b38dee 0x38400140df875e) (w 0x1524299848c81c3 0x1d1469540e38046 0xfc24c80e5105e 0x13fc33a846d090e)))))) (q (q (q (q (q (w 0xfe4dc89bd1362 0x192077c35b0a9d 0x41408040658dd6 0x34e069832c81e3) (w 0x88a034c0690be1 0xefc13140f586d2 0x28e1fd80a281ff 0x8ea01cc6f90071)) (q (w 0xd4c06741018df6 0x1de3018076819f 0x10a071c0e30205 0x1bec04540438002) (w 0x40e39f80028117 0xa082c7170005 0x1cec001410d8e2a 0x47e39e8002821f))) (q (q (w 0xa095c40f0005 0x1d84001412f8856 0x4d634b80028267 0xa09ec69f0005) (w 0x106c001413f8842 0x58e2378002828b 0xa0b4c5b10005 0x10cc00141858b5e)) (q (w 0x62e2188002830f 0xa0c7c4230005 0x10bc0014191884a 0x6b621680028327) (w 0xa089c1130005 0x1d9400141af8ed2 0x6e63b38002836f 0x246a001c7630005)))) (q (q (q (w 0x57448d415b82b6 0x57e0af891a82bb 0x246a0b2c1651235 0x75448d40ed81da) (w 0x70e0ed891a837f 0x246a03ac0751235 0x72c48d406f80de 0x7260e4891a838f)) (q (w 0x246a068c0d11235 0x30435a41898312 0x7361ec80c08397 0x1bdc4de86fb00e1) (w 0x7360e686be83a7 0x304150804d01cd 0x26e438286d70db6 0x1dbc058848d1362))) (q (q (w 0x26e44d882130ef2 0x39e3bc876f0162 0x27a049c06d0125 0x157400481a700da) (w 0x6e40e987790a66 0x1b640738003027a 0x69e096876f0dae 0x24c0f380d11691)) (q (w 0x15440d8809f00da 0x1de436e81a71372 0x24409a813d0372 0x1b6407380030182) (w 0x21b2049c76f0dae 0x121c4de814b08da 0xdc4dc86f909fe 0x240f3818d0af6))))) (q (q (q (q (w 0x1de404988f100e6 0xc060813d0d1e 0x1dbc36b86d901ce 0x24e0e9803d1362) (w 0x154401b86f9007d 0x2d2404f81b100f2 0x24c27680db02ce 0x4d406087030122)) (q (w 0x39c00181b9027a 0x1dbc3bc81d3007a 0xde36e86d90dae 0x79413f806b013d) (w 0x15f40c5809e807f 0x220a03cc6d70dbe 0xf9a049c0c901da 0x3260e280f502ca))) (q (q (w 0x39e07b82510a51 0xcfa07ac1b30f71 0x3dc00e414b81ee 0x1bc04e401d818e) (w 0x30432741658126 0x71621a8c5a834f 0x1bec0e2851f0715 0x29439441c586be)) (q (w 0x9a400d81c503fa 0xc0c78569181a 0x18cc060812b036e 0x2dc0aa8450814b) (w 0x9a40ba818f035e 0x6c5df8b7d0e0e 0x29408f810f0fe2 0x31aa052c04d0182)))) (q (q (q (w 0x13240c881af02d2 0x30431980a51986 0xa840b4848c814b 0x5d40c88435035e) (w 0x2de060812b0992 0x43c0aac1430541 0x5a609586e9023e 0x303413481c503f9)) (q (w 0xc0c785690282 0x330c35e8169036e 0x4ac06080a5016e 0x81409b8008814b) (w 0x67c355807309d6 0x1bd4001818b03da 0xdc08280050372 0x1fc205bc35b0ede))) (q (q (w 0x2d2209bc11f021e 0x4ac0aa419f8466 0x5fa0aac169000a 0xc0db8141036a) (w 0x27a0a0c3f70256 0x11520bfc191031e 0x73c0cb418f82da 0x1fc0434197846e)) (q (w 0x31c07e85cc810f 0x32e0658172836b 0x227402f81b5010d 0xe0a043c6f9053a) (w 0x197c26a81970f2e 0x6d65c980c082e7 0x1ca20b9c17304da 0x32345c980c10926))))))) (q (q (q (q (q (q (w 0x2ac5a441c5831a 0x242b48bbf18c6 0x1aac32f84d5038a 0xa52004c17702a2) (w 0x5cc0048177832e 0x197c35484d500e6 0x12421340098d5a 0x11c409e817700e7)) (q (w 0x1aa426a8009061e 0x260a886ad0cbe 0x1ce23880730279 0x2e7447384e50181) (w 0x6d20b9c0010ef6 0x8f40b9893104d6 0x32c0cf81b3002a 0x54432f84d500e6))) (q (q (w 0x5ec0cf40158012 0x5dc18780cb00e7 0x1aa426a8009002a 0x1ca004c6ad0cbe) (w 0x30200ac65f09aa 0x15ac05b8b930c36 0x2d244de85690ada 0x2400a865f09aa)) (q (w 0x2a2c060407382a2 0x2404b8073173a 0x1aa40cb80868013 0x652039c6ad0cbe) (w 0x30410588990c7a 0x2e4c307874f155e 0x11841fc877b0636 0x645a48c6300fe)))) (q (q (q (w 0x15ec0bd80110036 0x4b437c86a90ce6 0x197c00481cf00e6 0x26356818f09aa) (w 0x240bd818f033d 0x2626a865f0d5a 0x5ec5df826b18c5 0x1ce32f84d5036a)) (q (w 0x2400a83bf0766 0x64232817c802b 0x3f437d80110036 0x1ca008c1b3018e) (w 0x2400a83bb075e 0x5fc26480408013 0x43407540158322 0x43400140418162))) (q (q (w 0x11b442540738162 0x1b0c362802102e2 0x19cc2bd872900ff 0x43c5be408784a2) (w 0x5ec5be40b7823e 0x32e04384d50cbe 0x32c0398bef13c9 0x21e26a8087016e)) (q (w 0x1e4b78a89000d 0x3040b48141126d 0x18cc33a864119aa 0x250a043c4d5010e) (w 0x19d466a81690282 0x32e04384d50c66 0x32c0398bef1425 0x32e26a8087026e))))) (q (q (q (q (w 0x32c32f817b0fe1 0x1a043c4d5010e 0x30438180091792 0x229c0208044800f) (w 0x2633f84d502f6 0x244f181b316f9 0x13540608091000e 0x552003c0870cfe)) (q (w 0x84c5be4009809a 0x21c33f84d502f6 0x67c09f81268083 0x15440c681af0362) (w 0x50c058810d0a8e 0x10400440458032 0x119c2328045054e 0x5ec141801b0032))) (q (q (w 0x1354043867f000e 0x265405589bc800f 0x6608984c88013 0x1adc020cb93000d) (w 0x21e311809c808b 0x2461af82250715 0xf82055c6fb0a45 0x3040db40cb8302)) (q (w 0xa84039848c81d7 0x4de12a8080824f 0x5064cf8cb91351 0x26220a1c1151329) (w 0x190444c88c50016 0x1cb433a8143002e 0xd740d481410e6e 0x4b411784bf06b6)))) (q (q (q (w 0x10ec000803d0026 0x50609b836106be 0x7e4016867514b9 0x1b7c1ae8c950332) (w 0x4b411784bf0c46 0xf400988c90c2a 0xd841af843b0002 0x4e3bd81370282)) (q (w 0x10ec00082510079 0x1c9c38387ae805b 0x245404682828283 0x8bc12086f108fa) (w 0xf4009835f06c2 0x4dc096843b0002 0xb43bf8140811b 0x4dc1ad8013011a))) (q (q (w 0xb605881b88027 0x23609d81bf07a5 0x5fc09dc16901d5 0x6da0a0c12b0182) (w 0xea0b8c13f020a 0xf8a01dc1af0162 0x9dc00f415d82ba 0x6b406541738f2e)) (q (w 0x64c0ae40cb8206 0x74403e415d8206 0x2d544f4407d813e 0xe0a0bbc9430ef6) (w 0xd7c1b0885b046a 0x5cc0098901077e 0x244a1417d8876 0x2621d835b02fa)))))) (q (q (q (q (q (w 0x10ec0b986d7070d 0x5f60bb83bf0012 0xc4142808d001d 0x89442d8117004e) (w 0x3e1df83891762 0x61c046848900f1 0x9e1df83a70062 0xc611a822510b5)) (q (w 0x27a2046c3a10909 0xc4046854d17ba 0x46c08b807900c2 0x2654011800f004e) (w 0x1540be877b022a 0x5cc0048177077e 0xfdc0e540098876 0x3540988a12801f))) (q (q (w 0x5cc00f86fb04a2 0x284a013c43b0012 0x1c0c382826117c6 0xc41d88027152e) (w 0x7c0b98143011e 0x260bb843b0012 0x7e082812f074d 0x9e00480971379)) (q (w 0x5401383071329 0x26f40618009137a 0x9e3f280158012 0xc609f810501bd) (w 0x26f40188b351329 0x9c00a87790012 0x2400c89bc802b 0xae40b381408033)))) (q (q (q (w 0x402013c0c10d7a 0x15613b8251010e 0x302030c35d0195 0x64228407984d6) (w 0x109c03c816d035e 0x26541dd89431892 0x244de8015075e 0x541d78c708033)) (q (w 0x1aea043c009137a 0x59c046c1e70082 0x206c50980b100f2 0x250c1d7899502fe) (w 0x6422384450776 0x21c00a8009137a 0x541dd804f084e 0x79a004c009137a))) (q (q (w 0x64426440158266 0xef4044844f08aa 0x13e0a281b68033 0x250a03cc3690191) (w 0x19d40134087815a 0x24043897a812f 0x5b40a28098810f 0x25e31980968133)) (q (w 0x2b61a083f7004d 0x21c1a080970e51 0x25ec12a89bd0042 0x4fc62c40218012) (w 0x6f4010408782da 0x265c9800912f6 0x27a010c2b90281 0x17204bc3110326))))) (q (q (q (q (w 0x260c4b587050f2e 0x26c420581f71946 0x27a02ec9310012 0x172030c06102ba) (w 0x91402e40c39b1e 0x22c03e405d8186 0x1e40b2806080fb 0x186033835d0206)) (q (w 0x43c09a807304e9 0x1e60bd80d1033e 0x27c0c582670759 0xd840ad80cd040e) (w 0x1bc03a820d1106 0x18404e8189006e 0x2c40c581ae80eb 0x1c1438389b91306))) (q (q (w 0x1b404f808b8e52 0x30406b807500d6 0x144c2368bc917ce 0x1d64d8864300f2) (w 0x79c08f80db0035 0x99405880730306 0xf145e480c101d2 0x3254049835f0442)) (q (w 0x1e42898061006e 0x6e03a820b0c86 0x1b404f813d0115 0x26c4321801b00d6) (w 0x1b40ce807c8037 0x83464a816f00d6 0x1bec03d80550152 0x6c01e825104ee)))) (q (q (q (w 0x17400482ad12d6 0x210c278401b9b1e 0x122c029849f104e 0x126c2c187e30f62) (w 0x1c1403f886910ce 0x11b465186010d86 0x18e4321821900ae 0xde01e89b10cf2)) (q (w 0x1bec06a82871371 0x26c413d896b04ee 0x6c478803704a2 0x2458a805d0012) (w 0x1c1402587288037 0x9dc37d80d5127e 0x954023892b04a2 0x17400d893111ce))) (q (q (w 0x4d4039401b8012 0x3640084037821e 0x47c08782328023 0x1c1c0178982808f) (w 0x26c432087291792 0xbe00d800900e2 0x69a025c0c10435 0x1c1c0bc405384c2)) (q (w 0xa8c00440558e0a 0x1cc04b81b880af 0x176058810d0206 0x244c187070545) (w 0x26e4382805680c3 0x15040c5803e80af 0x3bc060857b0c9e 0x1fc4b5826101e6)))))))) (q (q (q (q (q (q (w 0x19046518c650e06 0x15c4d880b10cf2 0x184017801b0012 0xec4617801e805f) (w 0x7e1b1812f0206 0x296c06d84d1001d 0x3c4032852f0906 0x9ec4b586fb04ee)) (q (w 0xbc12880610036 0x3234392400f8012 0x145be402f8ef6 0x12c0d181a1016e) (w 0x1601786350c82 0x14017c1310045 0x43fe8a88800b 0x2eec475403f807a))) (q (q (w 0x1c8a025c77b0002 0x1c143bd804b0486 0xf40028129007e 0x8c08a8988800b) (w 0x77c164403f8a66 0x1dec65c803e8097 0x2400d800f000a 0x408a88ec800b)) (q (w 0x394127403f807a 0x143bd803f02a6 0x3c01e80010012 0x6c0178472800b) (w 0x3ec029402f801e 0x2194550403f891a 0x190423682530d86 0x15e3bd83f90cf2)))) (q (q (q (w 0x1cdc44c86350015 0x23144cf801708b6 0x2e3bd83f91312 0x2402b804b00ba) (w 0x8c0c680b1001e 0xf400d802f0a66 0x2cd44764017800a 0x12e02b824e805f)) (q (w 0xf40048005002e 0x9dc1034005801e 0x5e37d82010df6 0x323202ec137001d) (w 0x1234544870300a6 0x17437d827701aa 0x14007801b04a2 0xc8c1fe80ee800b))) (q (q (w 0x5b4228400f991a 0x1040e6401b827e 0x7740b381e7011a 0x377a020c00502fe) (w 0x17609f80538162 0x59c06084c90119 0x5fc0ee805d0c72 0x14c004405d8322)) (q (w 0x6bc31c80c080a7 0x1402e805300c3 0xebc01d40538012 0x12341b58267018a) (w 0x18e406080eb0dd2 0x190c08980b10992 0x414004800500ba 0x1402e806100a6))))) (q (q (q (q (w 0x18d4013403b8012 0x44c26487290c66 0x132402040538e0e 0x1ca2020c0050322) (w 0x1040d780c10092 0x24002870700a6 0x24ac63289368083 0xec020892d0062)) (q (w 0x2b201dc0050012 0x1401d800914b6 0xb6086802c800b 0x1201dc0850009) (w 0x1a2a020c03b1906 0x1400480410efa 0xcc392403b8076 0x244177838a8083))) (q (q (w 0x2db41218ca08093 0xec0de896b0ef2 0x23b2029c0050012 0x2fc017405d82a6) (w 0x31b412180dd0efa 0xec002800901ba 0x5c040402f80a6 0x4c12a812d0076)) (q (w 0x14c0178001007a 0x6fc0e4809e802f 0x14e0af8578805f 0x241388055047d) (w 0x15600287790076 0x20ec23c80930705 0xec400f812f028e 0x6a46248983020a)))) (q (q (q (w 0x26c200fc1bd12d6 0xf42c0872307a2 0x224c5a68b190ef2 0xf42c0801f0e9e) (w 0x69a00fc7790cf2 0x11e430d826103c6 0x2cd44c183b1011e 0x6f44b5801f04ee)) (q (w 0x14004877900aa 0x8a00fc03b002e 0x8e4c4803f0a66 0xfe3bf8057166a) (w 0xf405580a70015 0x3743cb83bf007e 0x240028017003e 0x8a005c38f0076))) (q (q (w 0x1400f877f1972 0x2e005803b0012 0x3ca011c04b0079 0x7cc16f800d0246) (w 0x3c40478077044a 0x23d44c480130762 0x360118277041e 0x3a011c16111d9)) (q (w 0x8c0e08a970d82 0x32007c3f90efe 0x7c0058137022a 0x5c01d80050012) (w 0x361af84608017 0x28a00bca5b0011 0x70c0bf401f8ef2 0x12011c44d08aa)))))) (q (q (q (q (q (w 0x1324010403b837a 0x8606081c70386 0x3040b88c491311 0xae41a08936807f) (w 0x18cc320803f02d2 0x2c0028bc10182 0x13a01fc009002e 0x190c00f404b8206)) (q (w 0x40c0a280ea803f 0x1400f803e809f 0x5c4020401f8012 0xd0415c810b02d2) (w 0x5c00580c107ee 0x24ac002801f0ef2 0x1cdc124403f803e 0x10632187790452))) (q (q (w 0xfc020804f12d1 0x4ac00580050012 0x115200fc01f002e 0xae435e81410172) (w 0x5c06083f70682 0x5e00f800b0776 0xae3bc80310055 0x7c0058005002e)) (q (w 0xfe3bc832a802f 0x10621d80310955 0x5c00f800b007e 0x8a00bc0050012) (w 0xcc54b401f81f2 0x7c49583b50047 0x5c0058779196e 0x26002803b0012)))) (q (q (q (w 0x1200bc70700b9 0x2c00480411892 0x2a5c01340059726 0x1c1c1838141068a) (w 0x4e402680b3015e 0x61412b4009800a 0xc04a8c0d091a 0x5040b482fb0542)) (q (w 0x134059812b0182 0x12001c0050272 0x2044b5400b843e 0x1bdc13b8c94804f) (w 0xe2a019c00502b2 0x2dac11b80490026 0x1409c86f707da 0x4e13b812d0066))) (q (q (w 0x2ea400780470c3d 0x19cc23b8c491306 0x2dac11b837d0c1e 0x4b409c86f707da) (w 0x94498400f800a 0xa82007c00f004b 0x4e41f680338182 0x123401280050256)) (q (w 0x1bdc007825101aa 0x3e002801304ee 0x4e3bc8b5505a1 0x2cc060856702a9) (w 0x140958139009a 0x94406a848d004b 0x1bdc13b800f0026 0x240138b93000a))))) (q (q (q (q (w 0xa8430f848c8013 0x13406080b302d2 0x1409581390dee 0x46412f838c801f) (w 0x26c0a6811d0b8a 0x15541e080f70112 0x159a009c0050802 0x11dc4b9848d009a)) (q (w 0x39c07a814b0dca 0x1bdc07b8251003a 0x259c05e8005018e 0x4c2468032803b) (w 0x141f6812b0272 0x23ac01a801d0006 0xd841c440138012 0x36e412d822b110e))) (q (q (w 0xfb45b582370776 0x7600281390dee 0x7447386471619 0xce476876f11ea) (w 0x8dc04181250499 0x4e437b83ed16d6 0x2ba01ac00501fa 0x31c01c403b817a)) (q (w 0x2428980330076 0xa019c0050026 0xd4001401d803a 0x4c0048033003a) (w 0xffc02c80ce8007 0xd241ae824b11de 0x134060800f05f6 0x5c095877b0016)))) (q (q (q (w 0x4e40b588f111da 0x341c4400b800a 0xefc11b80830c1e 0x4e437b83ed16d6) (w 0x260a006c00501fa 0x11200bc0bd173a 0x440a7844902ea 0x95c120822d00d2)) (q (w 0x31c0068139009a 0x1407e86f70142 0x24001800b002e 0xa4231400d8026) (w 0x1bcc1b0835f091a 0x134060800f0542 0x34002812b0272 0x2400980030016))) (w 0x7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,5704785945),(1,117110203007028),(2,228),(3,130306959982688),(7,117109934768230),(10,72241435226220261983371360),(12,106115020038270),(13,869295345208639584),(15,106115221143596),(16,1044941227227594854),(17,12215287905),(18,959375580737618016),(19,12886376500),(21,7121258456351874228264),(22,1126018117094326368),(23,11678261401),(24,106115154485374),(27,129207045701728),(30,14228652116),(33,215427258723198010165697912838),(37,1108016363170390142),(38,15638241382),(40,9003083092240293970125),(41,9224371956933029675167),(45,567041827809198087583638265958),(49,83572548509828),(51,66498742336049359281455145),(55,9731940396),(65,1031423831812808851),(66,105564391350336),(67,869295344738877536),(76,869297543762133088),(79,11678236816),(82,547227834750364574096108273766),(89,1044961022799683789),(90,1071982617677865062),(91,138002400526408),(93,1396146124611698710),(96,16040050790),(105,1044941228704391337),(110,12080390209),(112,122610244370528),(113,74357940948833146525524070),(118,12147925139),(124,12953460780),(127,69218825407669225529745510),(131,1044961020786016300),(132,1044961021390094432),(144,125905424130092),(147,619044377362291575596373557344),(149,16576921702),(154,16040943742),(156,15369789542),(157,74357719601426056478703718),(158,16040452222),(159,106115691372670),(168,15906676780),(169,100615515463704),(170,589330189420595642534363709536),(171,1491071),(177,131403384602726),(179,14026940512),(180,9261337509270549151846),(182,12953329760),(191,106115691053182),(205,106113677860960),(210,1062946280089681964),(213,1062946280492531756),(215,130856783429758),(220,1126035161672564862),(221,106114751733804),(222,794677),(243,999920077515260000),(244,8449437548707067355238),(255,125907236102188),(260,119311374647393),(286,954868686333870134),(291,1099007517063979172),(296,14832803936),(301,92919941062758),(303,96218610196582),(304,100616656707686),(318,1062975420101042345),(336,9076870068534930620518),(381,9076870068534930358374),(428,70126146975193350909665413),(446,9003074083387744747622),(484,100067035111527),(487,16577388646),(507,15637749862),(560,108312768168068),(582,1753287),(585,11275149415),(617,14228693133),(631,815240602996326472),(637,74357387276285060783947878),(673,9076870066881837711462),(676,1031433178601300070),(758,64986884076261718724296848),(881,1112518865903722660),(949,12885745728),(971,12147957909),(1006,1098978926540300436),(1010,1040481),(1145,100066833465398),(1190,6510092343),(1252,6510157865),(1323,3383607),(1324,852071),(1348,966721),(1355,966753),(1385,125906430894243),(1387,1098979476296245411),(1470,128657491853384),(1481,127),(1495,3383639),(1508,843849),(1514,604184865318240770800217137285),(1526,1031430429688086697),(1544,1387138925357015076),(1546,70376663867465),(1572,794679),(1579,869299194036560032),(1587,7919689769),(1675,1031430429688012948),(1722,8560118005452542083217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456476 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x141e783b501c5 0x30409f813a8013 0x4e402680b31726 0x9c0018005079e) (w 0x3637b80048017 0x12008c6f90009 0x19440024013846e 0x760a88004802f)) (q (w 0x12013c47d0009 0x2fb400240298c1e 0xd608380048067 0x1201ccd170009) (w 0x13ec002403b97aa 0x1065698004807f 0x12022c6e30009 0x134002404783fe))) (q (q (w 0x13609c80048093 0x12027c37d0009 0x150c00240558a92 0x1660f4800480af) (w 0x1202ec3590009 0x20c002406181fe 0x1a605a800480cb 0x12028c0510009)) (q (w 0x38c002405b80b6 0x1b6090800480d7 0x12038c1090009 0x9f40024073848e) (w 0x16059800480eb 0x1ae1e783b100d5 0x2c1ad8b93001d 0xdc24640038006)))) (q (q (q (w 0x14060802502aa 0x3040344005809a 0x1240de80048017 0x15a001c0031726) (w 0x134c0d2400584be 0x4c027400f806a 0x58c00240258022 0xec23040058256)) (q (w 0xcc01c804106c2 0x4c01483bb0022 0x8c008804d07ee 0x294033802a8067) (w 0x843bc82fb0096 0x13406080490032 0x8c3f2812b0006 0x312411e40198066))) (q (q (w 0x150415040218006 0x1e5c01781490d5a 0x17c02e8209009a 0x19412d846100b6) (w 0x9400183bf00c2 0xfdc02680130052 0x4ac00280210022 0x1601180190fca)) (q (w 0x1400c894d0109 0x64042877f11e6 0x3040934005800a 0x5a2009c12b009a) (w 0x1b6402680c100a2 0x3a009c0490026 0x55c009400f803a 0xfc6ba4005800a))))) (q (q (q (q (w 0x123436f85ed00b2 0x15400480d3076a 0x261e7826107ee 0x25bc49589c90025) (w 0x2e4c00981bd0012 0x2c0424009800a 0x245c9800501ba 0x1aa004cb930026)) (q (w 0x54c54b400b8022 0xc01e80850002 0x240058b930062 0x65c98013000a) (w 0x1400087970fb9 0xe1a000c0090022 0xa5a001c36101da 0x6ac03783c900c6))) (q (q (w 0x11c03681a5004e 0x160008341003a 0x6ec0368017001d 0x7c1e18017000a) (w 0x25bc3bc8c14800b 0x260de80010e06 0x2e2498a590001 0x3e0008bc912dd)) (q (w 0x3e400d8b930009 0x112002c0091726 0x6bc0dc81e70d56 0x4e0398b7d01c2) (w 0x59c5be8053013d 0x6bc0f38135027a 0x14e429d84fd0b36 0x295c5d780bb0c2e)))) (q (q (q (w 0x405b802d13ca 0x304410580128033 0x3412880190fe6 0x2794088804313c6) (w 0x23141fd8703005a 0x52006c001016e 0x59c03a86bd000e 0x1ca4006800782fe)) (q (w 0x1c0c0b68099133e 0x2624000834100e2 0x360048b9311ea 0x2003c341000d) (w 0x14007800d1792 0x2e4c0048087002e 0x315a002c0010016 0x66c00b83c1000e))) (q (w 0x145c980010016 0xc27740058012 0x441dd803915ae 0x45e48937000a) (w 0xe000870318ce 0x2a24001876b0001 0x10e06 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h14 h28 h44 h56 h58 h60 h62 h94 h100 h120 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2456476 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z849 65),Z4123,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1555,(R Z2567 u58 58)⟩,⟨⟨(R u7 Z304 7),Z3830,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z994 u28 28),(R Z1760 u100 100),(R u120 Z2783 120)⟩,⟨⟨Z484,Z3954,Z484,Z484⟩,(R u71 Z1161 71),(R u57 Z2070 57),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z693,Z4034,Z693,Z693⟩,Z1334,(R u62 Z2341 62),Z3318⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z887,Z4157,Z887,Z887⟩,Z1586,Z2630⟩,⟨⟨Z334,Z3885,Z334,Z334⟩,Z1025,(R u37 Z1873 37),Z2843⟩,⟨⟨Z531,(R Z3973 u14 14),Z531,Z531⟩,Z1199,Z2159,(R u60 Z3057 60)⟩,⟨⟨(R u7 Z725 7),Z4055,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1384,Z2406,Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3689,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z910,(R Z1629 u28 28),(R u60 Z2661 60)⟩,⟨⟨(R u1 Z389 1),Z3913,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1074 u69 69),(R u37 Z1911 37),(R u57 Z2919 57)⟩,⟨⟨Z586,Z3992,Z586,Z586⟩,(R u120 Z1226 120),Z2205,(R u121 Z3149 121)⟩,⟨⟨Z777,Z4078,Z777,Z777⟩,Z1437,(R Z2460 u44 44),Z3436⟩⟩,⟨⟨⟨Z184,Z3763,Z184,Z184⟩,Z952,(R u101 (R u65 Z1692 65) 101),(R u101 Z2732 101)⟩,⟨⟨Z455,Z3937,Z455,Z455⟩,Z1114,(R u37 (R u7 Z1973 7) 37),(R u121 Z2935 121)⟩,⟨⟨Z631,Z4011,Z631,Z631⟩,(R u121 Z1271 121),(R u37 Z2278 37),Z3257⟩,⟨⟨Z801,(R Z4104 u100 100),Z801,Z801⟩,(R Z1495 u94 94),(R u57 Z2493 57),Z3512⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3589,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z859,Z4133,Z859,Z859⟩,Z1559,Z2588⟩,⟨⟨(R u7 Z312 7),Z3866,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1002,Z1787,(R u120 Z2795 120)⟩,⟨⟨Z488,(R Z3961 u14 14),Z488,Z488⟩,(R u71 Z1169 71),(R u121 Z2100 121),(R u57 Z3010 57)⟩,⟨⟨(R Z701 u94 94),(R Z4038 u100 100),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1338,Z2362,Z3324⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R u65 Z63 65),(R u65 Z63 65)⟩,Z895,Z1591,Z2642⟩,⟨⟨(R u7 Z344 7),Z3899,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1050,(R u101 Z1889 101),(R u120 Z2886 120)⟩,⟨⟨Z541,Z3980,Z541,Z541⟩,Z1210,Z2165,(R (R u60 (R (R (R Z3076 u28 28) u44 44) u58 58) 60) u188 188)⟩,⟨⟨(R u71 Z740 71),Z4059,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1391,Z2414,Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3710,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z915,Z1649,(R Z2670 u56 56)⟩,⟨⟨(R u65 Z415 65),Z3919,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1083,(R u101 Z1933 101),(R u57 Z2923 57)⟩,⟨⟨Z593,Z3999,Z593,Z593⟩,Z1235,Z2218,(R u62 (R Z3180 u58 58) 62)⟩,⟨⟨Z785,Z4086,Z785,Z785⟩,Z1447,Z2465,Z3446⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3783,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z964,Z1712,(R u101 Z2740 101)⟩,⟨⟨Z469,Z3941,Z469,Z469⟩,(R Z1126 u94 94),(R u101 (R u71 Z1999 71) 101),(R u121 Z2939 121)⟩,⟨⟨(R Z646 u69 69),Z4018,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u121 Z1279 121),(R u101 Z2304 101),(R Z3261 u128 128)⟩,⟨⟨Z805,(R Z4108 u100 100),Z805,Z805⟩,Z1499,(R u121 Z2523 121),Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3608,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z868,Z4140,Z868,Z868⟩,Z1566,Z2592⟩,⟨⟨(R u71 Z319 71),Z3875,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1011,Z1828,(R Z2829 u56 56)⟩,⟨⟨Z503,(R Z3965 u14 14),Z503,Z503⟩,(R u71 Z1175 71),Z2112,(R u57 Z3015 57)⟩,⟨⟨(R u7 Z707 7),Z4042,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1362 u28 28),Z2373,Z3328⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,(R u65 Z67 65),(R u65 Z67 65)⟩,Z902,Z1597,Z2646⟩,⟨⟨(R u71 Z365 71),Z3903,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1056,(R u101 Z1895 101),(R u120 Z2892 120)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z3984,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u120 Z1217 120),Z2169,(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R u71 Z748 71),(R Z4067 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1422,Z2427,Z3403⟩⟩,⟨⟨⟨Z155,Z3718,Z155,Z155⟩,Z935,(R (R Z1656 u94 94) u128 128),(R u120 Z2686 120)⟩,⟨⟨(R u65 Z430 65),Z3923,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1100,(R u101 Z1937 101),(R u57 Z2927 57)⟩,⟨⟨Z597,Z4003,Z597,Z597⟩,(R u57 Z1245 57),Z2222,Z3211⟩,⟨⟨Z791,Z4090,Z791,Z791⟩,Z1472,Z2479,Z3481⟩⟩,⟨⟨⟨Z288,Z3795,Z288,Z288⟩,Z970,Z1728,Z2748⟩,⟨⟨Z476,Z3945,Z476,Z476⟩,(R u7 Z1135 7),(R Z2035 u56 56),(R u121 Z2943 121)⟩,⟨⟨Z679,Z4023,Z679,Z679⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2313 101),(R u62 Z3268 62)⟩,⟨⟨(R u1 Z817 1),Z4115,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1505,Z2537,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3612,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z877,Z4147,Z877,Z877⟩,Z1582,Z2615⟩,⟨⟨(R u71 Z328 71),Z3879,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1020,(R Z1839 u44 44),(R u120 Z2836 120)⟩,⟨⟨Z523,(R Z3969 u14 14),Z523,Z523⟩,Z1187,(R (R Z2141 u44 44) u58 58),(R u121 Z3039 121)⟩,⟨⟨(R u7 Z716 7),Z4049,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1366 u28 28),(R Z2381 u126 126),Z3337⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3665,(R u65 Z71 65),(R u65 Z71 65)⟩,Z906,Z1605,Z2651⟩,⟨⟨(R u71 Z369 71),Z3908,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1067,(R u101 (R Z1904 u69 69) 101),(R u120 Z2908 120)⟩,⟨⟨Z578,Z3988,Z578,Z578⟩,Z1222,(R Z2194 u44 44),(R u57 Z3118 57)⟩,⟨⟨Z758,Z4071,Z758,Z758⟩,Z1428,Z2435,Z3428⟩⟩,⟨⟨⟨Z164,Z3752,Z164,Z164⟩,Z945,(R u37 (R u1 Z1666 1) 37),(R u37 Z2716 37)⟩,⟨⟨Z443,Z3927,Z443,Z443⟩,Z1105,(R u101 Z1941 101),(R u121 Z2931 121)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4007,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R u57 Z1253 57),Z2262,Z3251⟩,⟨⟨Z797,Z4094,Z797,Z797⟩,Z1489,(R Z2486 u128 128),Z3506⟩⟩,⟨⟨⟨Z293,Z3820,Z293,Z293⟩,Z986,Z1756,(R u62 Z2771 62)⟩,⟨⟨Z480,Z3950,Z480,Z480⟩,(R u7 Z1145 7),(R u120 Z2057 120),(R u121 Z2981 121)⟩,⟨⟨Z685,Z4027,Z685,Z685⟩,(R (R Z1314 u28 28) u58 58),Z2325,(R u62 (R u60 Z3276 60) 62)⟩,⟨⟨(R u65 Z840 65),Z4119,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u62 Z1515 62),Z2557,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z851 65),Z4130,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1556,Z2577⟩,⟨⟨(R u7 Z305 7),Z3841,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z996 u28 28),(R Z1761 u100 100),Z2786⟩,⟨⟨Z485,Z3955,Z485,Z485⟩,(R u71 Z1163 71),(R u57 Z2074 57),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z696,Z4035,Z696,Z696⟩,(R Z1335 u94 94),(R u62 Z2346 62),Z3319⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z891,Z4161,Z891,Z891⟩,Z1588,Z2636⟩,⟨⟨(R u7 Z339 7),Z3896,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1028,(R u37 Z1879 37),Z2847⟩,⟨⟨Z535,(R Z3974 u14 14),Z535,Z535⟩,(R Z1205 u56 56),Z2161,(R (R u60 (R (R Z3073 u44 44) u58 58) 60) u188 188)⟩,⟨⟨(R u71 Z733 71),Z4056,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1388,Z2409,Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3691,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z911,(R Z1632 u28 28),(R u60 Z2662 60)⟩,⟨⟨(R u1 Z392 1),Z3914,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1075 u69 69),(R u37 Z1912 37),(R u57 Z2920 57)⟩,⟨⟨Z587,Z3993,Z587,Z587⟩,(R u120 Z1227 120),Z2211,(R u121 Z3150 121)⟩,⟨⟨Z778,(R Z4079 u100 100),Z778,Z778⟩,(R Z1444 u124 124),(R Z2461 u44 44),Z3437⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3776,(R Z189 u100 100),(R Z189 u100 100)⟩,Z954,(R u101 (R u65 Z1698 65) 101),(R u101 Z2734 101)⟩,⟨⟨Z456,Z3938,Z456,Z456⟩,Z1121,(R u37 (R u7 Z1974 7) 37),(R u121 Z2936 121)⟩,⟨⟨Z632,Z4012,Z632,Z632⟩,(R u121 Z1274 121),(R u37 Z2285 37),(R Z3258 u128 128)⟩,⟨⟨Z802,(R Z4105 u100 100),Z802,Z802⟩,(R Z1496 u94 94),(R u57 Z2497 57),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,Z4134,Z864,Z864⟩,Z1560,Z2589⟩,⟨⟨(R u7 Z315 7),Z3868,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1004,Z1791,Z2798⟩,⟨⟨Z490,(R Z3962 u14 14),Z490,Z490⟩,(R u71 Z1171 71),(R u121 Z2102 121),(R u57 Z3012 57)⟩,⟨⟨(R Z702 u94 94),Z4039,(R Z702 u94 94),(R Z702 u94 94)⟩,(R Z1339 u94 94),Z2366,Z3325⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3645,(R u65 Z64 65),(R u65 Z64 65)⟩,Z897,Z1592,Z2643⟩,⟨⟨(R u71 Z361 71),Z3900,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1051,(R u101 Z1890 101),(R u120 Z2888 120)⟩,⟨⟨Z544,Z3981,Z544,Z544⟩,(R u120 Z1212 120),Z2166,(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u188 188)⟩,⟨⟨(R u71 Z742 71),Z4060,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1392,Z2415,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3712,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z917,(R Z1653 u94 94),(R u120 Z2674 120)⟩,⟨⟨(R u65 Z418 65),Z3920,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1089,(R u101 Z1934 101),(R u57 Z2924 57)⟩,⟨⟨Z594,Z4000,Z594,Z594⟩,(R u57 Z1239 57),Z2219,(R u62 (R Z3181 u58 58) 62)⟩,⟨⟨Z787,Z4087,Z787,Z787⟩,Z1469,Z2470,Z3469⟩⟩,⟨⟨⟨Z284,Z3784,Z284,Z284⟩,Z966,Z1724,(R u101 Z2742 101)⟩,⟨⟨Z470,Z3942,Z470,Z470⟩,(R Z1127 u94 94),(R u101 (R u71 Z2000 71) 101),(R u121 Z2940 121)⟩,⟨⟨(R Z647 u69 69),Z4019,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u121 Z1280 121),(R u101 Z2307 101),(R Z3262 u128 128)⟩,⟨⟨Z809,(R Z4109 u100 100),Z809,Z809⟩,Z1501,(R u121 Z2525 121),Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3609,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z869,Z4141,Z869,Z869⟩,Z1579,Z2593⟩,⟨⟨(R u71 Z320 71),Z3876,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1017,Z1830,(R Z2831 u56 56)⟩,⟨⟨Z519,(R Z3966 u14 14),Z519,Z519⟩,Z1177,Z2117,(R u121 Z3036 121)⟩,⟨⟨(R u7 Z710 7),Z4043,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1363 u28 28),(R Z2376 u126 126),Z3331⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3658,(R u65 Z68 65),(R u65 Z68 65)⟩,Z903,Z1598,Z2647⟩,⟨⟨(R u71 Z366 71),Z3904,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1058,(R u101 Z1896 101),(R u120 Z2895 120)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z3985,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1219,Z2170,(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨(R u71 Z749 71),Z4068,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1423,Z2430,Z3424⟩⟩,⟨⟨⟨Z158,Z3722,Z158,Z158⟩,Z940,(R Z1657 u128 128),(R (R Z2697 u100 100) u124 124)⟩,⟨⟨(R u65 Z431 65),Z3924,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1101,(R u101 Z1938 101),(R u57 Z2928 57)⟩,⟨⟨Z598,Z4004,Z598,Z598⟩,(R u57 Z1248 57),Z2250,Z3232⟩,⟨⟨Z794,Z4091,Z794,Z794⟩,Z1473,(R Z2482 u128 128),Z3495⟩⟩,⟨⟨⟨Z289,Z3799,Z289,Z289⟩,Z977,Z1732,Z2753⟩,⟨⟨Z477,Z3947,Z477,Z477⟩,(R u7 Z1137 7),(R u120 Z2051 120),(R u121 Z2944 121)⟩,⟨⟨Z680,Z4024,Z680,Z680⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2316 101),(R u60 Z3270 60)⟩,⟨⟨(R u1 Z823 1),Z4116,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u62 Z1507 62),Z2541,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3613,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z879,Z4148,Z879,Z879⟩,Z1583,Z2618⟩,⟨⟨(R u71 Z330 71),Z3880,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1021,(R Z1842 u44 44),(R u120 Z2837 120)⟩,⟨⟨Z525,(R Z3970 u14 14),Z525,Z525⟩,Z1193,(R (R Z2143 u44 44) u58 58),(R u121 Z3040 121)⟩,⟨⟨(R u7 Z719 7),Z4050,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1369,Z2382,Z3339⟩⟩,⟨⟨⟨Z87,Z3666,Z87,Z87⟩,Z907,Z1606,(R u60 Z2655 60)⟩,⟨⟨(R u71 Z370 71),Z3910,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1070 u69 69),Z1905,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z579,Z3989,Z579,Z579⟩,(R u120 Z1223 120),(R Z2195 u44 44),(R u121 Z3142 121)⟩,⟨⟨Z764,Z4072,Z764,Z764⟩,Z1431,Z2439,Z3432⟩⟩,⟨⟨⟨Z178,Z3756,Z178,Z178⟩,Z947,(R u37 (R u1 Z1672 1) 37),(R u37 Z2719 37)⟩,⟨⟨Z444,Z3928,Z444,Z444⟩,Z1108,Z1957,(R u121 Z2932 121)⟩,⟨⟨Z626,Z4008,Z626,Z626⟩,(R u121 Z1265 121),(R (R Z2270 u100 100) u124 124),Z3252⟩,⟨⟨Z798,Z4101,Z798,Z798⟩,Z1490,(R Z2487 u128 128),Z3508⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3821,(R Z295 u69 69),(R Z295 u69 69)⟩,Z989,Z1757,(R u62 Z2773 62)⟩,⟨⟨Z481,Z3951,Z481,Z481⟩,(R u7 Z1146 7),(R Z2059 u100 100),(R u121 Z2982 121)⟩,⟨⟨Z687,Z4028,Z687,Z687⟩,Z1322,Z2329,(R u62 (R u60 Z3277 60) 62)⟩,⟨⟨(R u65 Z843 65),Z4120,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u62 Z1518 62),(R Z2562 u58 58),Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3578,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z853 65),Z4131,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1557,Z2583⟩,⟨⟨(R u7 Z306 7),Z3854,(R u7 Z306 7),(R u7 Z306 7)⟩,Z999,Z1765,(R u120 Z2791 120)⟩,⟨⟨Z486,Z3959,Z486,Z486⟩,(R u71 Z1165 71),(R u121 Z2093 121),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R Z699 u94 94),Z4036,(R Z699 u94 94),(R Z699 u94 94)⟩,(R Z1336 u94 94),Z2356,Z3321⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R u1 Z43 1),(R u1 Z43 1)⟩,Z892,Z1589,Z2639⟩,⟨⟨(R u7 Z340 7),(R Z3897 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1032,(R u37 Z1880 37),Z2850⟩,⟨⟨Z538,(R Z3975 u14 14),Z538,Z538⟩,(R Z1206 u56 56),Z2162,(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u188 188)⟩,⟨⟨(R u71 Z736 71),Z4057,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1389,Z2411,Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3707,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z913,Z1637,Z2663⟩,⟨⟨(R u1 Z398 1),(R Z3915 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1076,(R u37 Z1913 37),(R u57 Z2921 57)⟩,⟨⟨Z588,Z3994,Z588,Z588⟩,(R u120 Z1228 120),Z2214,(R u62 Z3172 62)⟩,⟨⟨(R Z780 u14 14),(R Z4080 u100 100),(R Z780 u14 14),(R Z780 u14 14)⟩,(R Z1445 u124 124),Z2462,Z3439⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3780,(R Z190 u100 100),(R Z190 u100 100)⟩,Z958,(R u101 (R u65 Z1703 65) 101),(R u101 Z2736 101)⟩,⟨⟨Z460,(R Z3939 u14 14),Z460,Z460⟩,(R Z1123 u94 94),(R u101 (R u71 Z1988 71) 101),(R u121 Z2937 121)⟩,⟨⟨Z635,Z4016,Z635,Z635⟩,(R u121 Z1276 121),(R u37 Z2291 37),(R Z3259 u128 128)⟩,⟨⟨Z803,(R Z4106 u100 100),Z803,Z803⟩,(R Z1497 u94 94),(R u121 Z2516 121),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z865,Z4135,Z865,Z865⟩,Z1564,Z2590⟩,⟨⟨(R u7 Z316 7),Z3873,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1005,(R Z1813 u100 100),(R Z2804 u126 126)⟩,⟨⟨Z493,(R Z3963 u14 14),Z493,Z493⟩,(R u71 Z1172 71),(R u121 Z2106 121),(R u57 Z3013 57)⟩,⟨⟨(R Z703 u94 94),Z4040,(R Z703 u94 94),(R Z703 u94 94)⟩,(R Z1340 u94 94),Z2368,Z3326⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3652,(R u65 Z65 65),(R u65 Z65 65)⟩,Z899,Z1594,Z2644⟩,⟨⟨(R u71 Z362 71),Z3901,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1053,(R u101 Z1891 101),(R u120 Z2889 120)⟩,⟨⟨Z546,Z3982,Z546,Z546⟩,Z1213,Z2167,(R (R u60 (R (R (R Z3078 u28 28) u44 44) u58 58) 60) u188 188)⟩,⟨⟨(R u71 Z745 71),Z4064,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1393,Z2418,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3713,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z922,(R (R Z1654 u94 94) u128 128),Z2677⟩,⟨⟨(R u65 Z424 65),Z3921,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1097,(R u101 Z1935 101),(R u57 Z2925 57)⟩,⟨⟨Z595,Z4001,Z595,Z595⟩,(R u57 Z1242 57),Z2220,(R u62 (R Z3183 u58 58) 62)⟩,⟨⟨Z788,Z4088,Z788,Z788⟩,Z1470,Z2472,Z3471⟩⟩,⟨⟨⟨Z285,Z3786,Z285,Z285⟩,Z968,Z1726,(R u101 Z2745 101)⟩,⟨⟨Z472,Z3943,Z472,Z472⟩,(R Z1128 u94 94),Z2011,(R u121 Z2941 121)⟩,⟨⟨(R Z649 u69 69),Z4021,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1282,(R u101 Z2310 101),Z3263⟩,⟨⟨Z811,(R Z4113 u100 100),Z811,Z811⟩,Z1502,(R u121 Z2529 121),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3610,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z871,Z4142,Z871,Z871⟩,Z1580,Z2594⟩,⟨⟨(R u71 Z321 71),Z3877,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1018,Z1834,(R u120 Z2833 120)⟩,⟨⟨Z520,(R Z3967 u14 14),Z520,Z520⟩,Z1182,(R (R Z2138 u44 44) u58 58),(R u121 Z3037 121)⟩,⟨⟨(R u7 Z713 7),Z4044,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1364 u28 28),(R Z2378 u126 126),Z3333⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,(R u65 Z69 65),(R u65 Z69 65)⟩,Z904,Z1603,(R u60 Z2649 60)⟩,⟨⟨(R u71 Z367 71),Z3905,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1060,(R u101 Z1898 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z3986,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1220,(R Z2191 u44 44),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R u71 Z751 71),Z4069,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1425,Z2432,Z3425⟩⟩,⟨⟨⟨Z159,Z3724,Z159,Z159⟩,Z942,(R (R Z1658 u94 94) u128 128),Z2700⟩,⟨⟨Z436,Z3925,Z436,Z436⟩,Z1102,(R u101 Z1939 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z599,(R Z4005 u100 100),Z599,Z599⟩,(R u57 Z1250 57),Z2253,Z3233⟩,⟨⟨Z795,Z4092,Z795,Z795⟩,Z1485,(R Z2484 u128 128),Z3501⟩⟩,⟨⟨⟨Z290,Z3801,Z290,Z290⟩,Z980,Z1735,(R u62 Z2758 62)⟩,⟨⟨Z478,(R Z3948 u100 100),Z478,Z478⟩,(R u7 Z1139 7),Z2052,(R u121 Z2945 121)⟩,⟨⟨Z682,Z4025,Z682,Z682⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2317 101),(R u60 Z3271 60)⟩,⟨⟨(R u1 Z830 1),Z4117,(R u1 Z830 1),(R u1 Z830 1)⟩,(R u62 Z1509 62),Z2553,Z3564⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3614,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z881,Z4152,Z881,Z881⟩,Z1584,Z2619⟩,⟨⟨(R u71 Z332 71),Z3881,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1022,(R Z1843 u44 44),(R u120 Z2839 120)⟩,⟨⟨Z526,(R Z3971 u14 14),Z526,Z526⟩,Z1194,Z2145,(R u121 Z3041 121)⟩,⟨⟨(R u7 Z720 7),Z4052,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1372,Z2385,Z3351⟩⟩,⟨⟨⟨Z88,Z3668,Z88,Z88⟩,Z908,Z1614,(R u60 Z2656 60)⟩,⟨⟨Z386,Z3911,Z386,Z386⟩,(R Z1072 u69 69),(R u37 Z1906 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z581,Z3990,Z581,Z581⟩,(R u120 Z1224 120),Z2201,(R u121 Z3143 121)⟩,⟨⟨Z768,Z4073,Z768,Z768⟩,Z1432,(R Z2456 u44 44),Z3433⟩⟩,⟨⟨⟨Z179,Z3759,Z179,Z179⟩,Z948,(R u37 (R u1 Z1677 1) 37),Z2722⟩,⟨⟨Z450,Z3929,Z450,Z450⟩,Z1109,(R u37 (R u7 Z1962 7) 37),(R u121 Z2933 121)⟩,⟨⟨Z628,Z4009,Z628,Z628⟩,(R u121 Z1268 121),(R (R Z2273 u100 100) u124 124),Z3253⟩,⟨⟨Z799,Z4102,Z799,Z799⟩,Z1493,Z2488,Z3509⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3823,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z991 u28 28),Z1758,(R Z2776 u56 56)⟩,⟨⟨Z482,Z3952,Z482,Z482⟩,(R u7 Z1148 7),Z2064,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z689,Z4029,Z689,Z689⟩,Z1328,(R u62 Z2332 62),(R u62 Z3280 62)⟩,⟨⟨(R u65 Z845 65),Z4121,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1553,(R Z2563 u58 58),Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3579,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),Z4132,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1558,Z2586⟩,⟨⟨(R u7 Z311 7),Z3861,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1001,Z1773,(R u120 Z2792 120)⟩,⟨⟨Z487,(R Z3960 u14 14),Z487,Z487⟩,(R u71 Z1167 71),(R u121 Z2096 121),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z700,Z4037,Z700,Z700⟩,(R Z1337 u94 94),Z2359,Z3322⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R u1 Z45 1),(R u1 Z45 1)⟩,Z894,Z1590,Z2641⟩,⟨⟨(R u7 Z342 7),(R Z3898 u14 14),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1046 u5 5),(R u37 (R Z1888 u5 5) 37),Z2858⟩,⟨⟨Z540,(R Z3979 u14 14),Z540,Z540⟩,Z1209,Z2164,(R (R u60 (R (R (R Z3075 u28 28) u44 44) u58 58) 60) u188 188)⟩,⟨⟨(R u71 Z739 71),Z4058,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1390,Z2412,Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3708,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z914,Z1638,(R u60 Z2667 60)⟩,⟨⟨Z410,(R Z3916 u100 100),Z410,Z410⟩,Z1080,(R u101 Z1932 101),(R u57 Z2922 57)⟩,⟨⟨Z592,Z3998,Z592,Z592⟩,Z1229,Z2217,(R u62 (R Z3179 u58 58) 62)⟩,⟨⟨(R Z782 u14 14),Z4083,(R Z782 u14 14),(R Z782 u14 14)⟩,(R Z1446 u124 124),Z2463,Z3443⟩⟩,⟨⟨⟨Z247,Z3782,Z247,Z247⟩,Z961,(R u101 (R u65 Z1704 65) 101),(R u101 Z2738 101)⟩,⟨⟨Z467,Z3940,Z467,Z467⟩,(R Z1124 u94 94),(R u101 (R u71 Z1997 71) 101),(R u121 Z2938 121)⟩,⟨⟨Z644,Z4017,Z644,Z644⟩,(R u121 Z1277 121),Z2299,(R Z3260 u128 128)⟩,⟨⟨Z804,(R Z4107 u100 100),Z804,Z804⟩,(R Z1498 u94 94),(R u121 Z2519 121),Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z866,Z4139,Z866,Z866⟩,Z1565,Z2591⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3874,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1010,(R Z1814 u100 100),Z2806⟩,⟨⟨Z499,(R Z3964 u14 14),Z499,Z499⟩,(R u71 Z1174 71),(R u121 Z2109 121),(R u57 Z3014 57)⟩,⟨⟨(R Z704 u94 94),Z4041,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1341,Z2370,Z3327⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3653,(R u65 Z66 65),(R u65 Z66 65)⟩,Z901,Z1595,Z2645⟩,⟨⟨(R u71 Z364 71),Z3902,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1054,(R u101 Z1892 101),(R u120 Z2891 120)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z3983,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u120 Z1215 120),Z2168,Z3105⟩,⟨⟨(R u71 Z746 71),Z4066,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1421,Z2420,Z3388⟩⟩,⟨⟨⟨Z141,Z3716,Z141,Z141⟩,Z926,(R (R Z1655 u94 94) u128 128),(R u120 Z2680 120)⟩,⟨⟨(R u65 Z427 65),Z3922,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1098,(R u101 Z1936 101),(R u57 Z2926 57)⟩,⟨⟨Z596,Z4002,Z596,Z596⟩,(R u57 Z1244 57),Z2221,(R u62 (R Z3184 u58 58) 62)⟩,⟨⟨Z790,Z4089,Z790,Z790⟩,Z1471,Z2476,Z3477⟩⟩,⟨⟨⟨Z287,Z3787,Z287,Z287⟩,Z969,Z1727,(R u101 Z2746 101)⟩,⟨⟨Z473,Z3944,Z473,Z473⟩,(R u7 Z1132 7),(R Z2034 u56 56),(R u121 Z2942 121)⟩,⟨⟨(R Z651 u69 69),(R Z4022 u100 100),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1288,(R u101 Z2311 101),(R u62 (R u60 Z3265 60) 62)⟩,⟨⟨(R u1 Z814 1),Z4114,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u62 Z1504 62),(R u121 Z2532 121),Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3611,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,Z4146,Z875,Z875⟩,Z1581,Z2604⟩,⟨⟨(R u71 Z327 71),Z3878,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1019,Z1837,(R u120 Z2834 120)⟩,⟨⟨Z522,(R (R Z3968 u14 14) u100 100),Z522,Z522⟩,Z1183,(R (R Z2140 u44 44) u58 58),(R u121 Z3038 121)⟩,⟨⟨(R u7 Z714 7),Z4045,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1365 u28 28),(R Z2380 u126 126),Z3335⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,(R u65 Z70 65),(R u65 Z70 65)⟩,Z905,Z1604,Z2650⟩,⟨⟨(R u71 Z368 71),Z3906,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1064,(R u101 Z1901 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z576,(R Z3987 u100 100),Z576,Z576⟩,(R u120 Z1221 120),(R Z2193 u44 44),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z754,Z4070,Z754,Z754⟩,Z1426,Z2434,Z3427⟩⟩,⟨⟨⟨Z161,Z3739,Z161,Z161⟩,Z944,Z1659,(R u37 Z2710 37)⟩,⟨⟨Z440,Z3926,Z440,Z440⟩,Z1103,(R u101 Z1940 101),(R u121 Z2930 121)⟩,⟨⟨Z611,Z4006,Z611,Z611⟩,(R u57 Z1251 57),Z2256,Z3234⟩,⟨⟨Z796,Z4093,Z796,Z796⟩,Z1487,(R Z2485 u128 128),Z3505⟩⟩,⟨⟨⟨Z291,Z3810,Z291,Z291⟩,Z983,Z1755,(R u62 Z2762 62)⟩,⟨⟨Z479,Z3949,Z479,Z479⟩,(R u7 Z1143 7),(R u120 Z2053 120),(R u121 Z2980 121)⟩,⟨⟨Z683,Z4026,Z683,Z683⟩,(R Z1313 u58 58),(R u101 Z2320 101),Z3274⟩,⟨⟨Z833,Z4118,Z833,Z833⟩,(R u62 Z1513 62),Z2554,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3615,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z882,Z4153,Z882,Z882⟩,Z1585,Z2627⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3883,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1023,(R Z1844 u44 44),(R u120 Z2841 120)⟩,⟨⟨Z529,(R Z3972 u14 14),Z529,Z529⟩,Z1196,Z2150,(R Z3050 u124 124)⟩,⟨⟨(R u7 Z722 7),(R Z4053 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1378,Z2388,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3670,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z909,(R Z1628 u28 28),Z2657⟩,⟨⟨Z387,Z3912,Z387,Z387⟩,(R Z1073 u69 69),(R u37 Z1910 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z583,Z3991,Z583,Z583⟩,Z1225,Z2203,(R u121 Z3144 121)⟩,⟨⟨Z775,Z4074,Z775,Z775⟩,Z1434,(R Z2458 u44 44),Z3434⟩⟩,⟨⟨⟨Z181,Z3762,Z181,Z181⟩,Z950,(R u37 (R u1 Z1678 1) 37),(R u101 Z2729 101)⟩,⟨⟨Z454,Z3930,Z454,Z454⟩,Z1112,(R u37 (R u7 Z1971 7) 37),(R u121 Z2934 121)⟩,⟨⟨Z629,Z4010,Z629,Z629⟩,(R u121 Z1270 121),(R (R Z2274 u100 100) u124 124),Z3256⟩,⟨⟨Z800,(R Z4103 u100 100),Z800,Z800⟩,(R Z1494 u94 94),(R u57 Z2490 57),Z3510⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3825,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z992 u28 28),(R Z1759 u100 100),(R u120 Z2780 120)⟩,⟨⟨Z483,Z3953,Z483,Z483⟩,(R u71 Z1158 71),(R u57 Z2067 57),Z2999⟩,⟨⟨Z691,Z4033,Z691,Z691⟩,Z1330,(R u62 Z2335 62),(R u60 Z3283 60)⟩,⟨⟨(R u65 Z847 65),Z4122,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1554,(R Z2565 u58 58),Z3572⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
