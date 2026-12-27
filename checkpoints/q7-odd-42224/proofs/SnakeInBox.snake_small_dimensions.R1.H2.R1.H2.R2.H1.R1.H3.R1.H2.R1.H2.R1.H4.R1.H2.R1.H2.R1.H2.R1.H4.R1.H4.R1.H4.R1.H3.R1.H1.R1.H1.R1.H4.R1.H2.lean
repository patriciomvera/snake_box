import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2486812 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244321) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 1695811) (lf 2886000675) (lf 2886000675)) (lf 35738356162593) (lf 108203214755541699262988326)) (node (node (lf 95118293082253) (lf 3342673) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055082509) (lf 131956697071716) (lf 26941055082509) (lf 26941055082509)) (lf 1794243) (lf 139104396091627)) (node (node (lf 117108525670533) (lf 3359103) (lf 117108525670533) (lf 117108525670533)) (lf 3959857203) (lf 6376054807) (lf 811091)) (node (node (lf 8117288054694580748428) (lf 102266124582956) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723570860085) (lf 9298167940976811278492) (lf 141304358969537))) (node (node (node (lf 2483101701) (lf 3457325) (lf 2483101701) (lf 2483101701)) (node (lf 15369281699) (lf 17047249022) (lf 15369281699) (lf 15369281699)) (lf 1614019) (lf 132506789404901)) (node (node (lf 5435957261) (lf 3277151) (lf 5435957261) (lf 5435957261)) (lf 8707709976289488486540) (lf 14832738501) (lf 69826572574827)) (node (node (lf 118207768879251) (lf 14228185172) (lf 118207768879251) (lf 118207768879251)) (lf 34638307680279) (lf 6510256201) (lf 8523800663)) (node (node (lf 10805829787) (lf 116560312827956) (lf 10805829787) (lf 10805829787)) (lf 103916399665309) (lf 140202699612375) (lf 3187075))) (node (node (node (lf 73735) (lf 3522871) (lf 73735) (lf 73735)) (node (lf 15503646887) (lf 15301640271) (lf 15503646887) (lf 15503646887)) (lf 125907571875973) (lf 16712081641)) (node (node (lf 1812111379) (lf 3457383) (lf 1812111379) (lf 1812111379)) (lf 12819226795) (lf 62127843418129) (lf 140203773485287)) (node (node (lf 1269787) (lf 94568200896536) (lf 1269787) (lf 1269787)) (lf 16711688375) (lf 14832853147) (lf 68727732019293)) (node (node (lf 35736342732825) (lf 117659958689846) (lf 35736342732825) (lf 35736342732825)) (lf 69823350956091) (lf 1013431976714698912) (lf 3227913))) (node (node (node (lf 13490004101) (lf 3547567) (lf 13490004101) (lf 13490004101)) (node (lf 32438613270563) (lf 138552693194836) (lf 32438613270563) (lf 32438613270563)) (lf 114912455614661) (lf 1941613)) (node (node (lf 46731190542357) (lf 3359091) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783085) (lf 8855446076609906966672) (lf 141303419347177)) (node (node (lf 981886983952629915) (lf 16644243480) (lf 981886983952629915) (lf 981886983952629915)) (lf 94905178115550791936065562) (lf 105180088500219139439820828) (lf 14093884496544365527102)) (node (node (lf 106113677893777) (lf 138550948364346) (lf 106113677893777) (lf 106113677893777)) (lf 140200686117047) (lf 59930162274341) (lf 3227927)))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 14362894422) (lf 11476983971) (lf 11476983971)) (lf 1441187619047702560) (lf 130857454854342)) (node (node (lf 253969) (lf 3375445) (lf 253969) (lf 253969)) (node (lf 90673421238059478307651596) (lf 16644882534) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1679437) (lf 139104396091621)) (node (node (lf 1237015) (lf 3473791) (lf 1237015) (lf 1237015)) (lf 3691405347) (lf 122609976533143) (lf 2072825)) (node (node (lf 8117414157133615890572) (lf 117659287601196) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738221977629) (lf 69825498701911) (lf 141304224751857))) (node (node (node (lf 2483200005) (lf 3309873) (lf 2483200005) (lf 2483200005)) (node (lf 15369347237) (lf 123158724870216) (lf 15369347237) (lf 15369347237)) (lf 55531042054213) (lf 136905372803303)) (node (node (lf 5436219409) (lf 3408225) (lf 5436219409) (lf 5436219409)) (lf 3288719403) (lf 8707854109071898083468) (lf 69826438324327)) (node (node (lf 6715326495144419672198) (lf 15033491552) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11437512784544503578662) (lf 1549291054145634376) (lf 7986667575)) (node (node (lf 10671579287) (lf 126455917625396) (lf 10671579287) (lf 10671579287)) (lf 139101174472885) (lf 9371954918371161129118) (lf 3260675))) (node (node (node (lf 1122439) (lf 3522875) (lf 1122439) (lf 1122439)) (node (lf 15637733541) (lf 2031695) (lf 15637733541) (lf 15637733541)) (lf 8412634141899923931268) (lf 1925227)) (node (node (lf 82814444134824463330082835) (lf 3457387) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040583343) (lf 101553310987325458780586000) (lf 9372026984762365821102)) (node (node (lf 10404368998033204142098) (lf 105563317338136) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1482905) (lf 68725987057755) (lf 14020088513050138345532)) (node (node (lf 35736342700049) (lf 131953610063926) (lf 35736342700049) (lf 35736342700049)) (lf 69823350956079) (lf 1153045214430625952) (lf 3244301))) (node (node (node (lf 7379382255801213173892) (lf 3227975) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994736881380318601250) (lf 126458199326806) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 1044945627757707400) (lf 59930565189677)) (node (node (lf 29139004465157) (lf 3252619) (lf 29139004465157) (lf 29139004465157)) (lf 132504104607919) (lf 6107619411) (lf 9445818464107210014896)) (node (node (lf 85835946946058649289785356) (lf 98966515908636) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 104466222637226) (lf 123709890977949) (lf 141304358756543)) (node (node (lf 123708011454617) (lf 109964048269376) (lf 123708011454617) (lf 123708011454617)) (lf 105015911309471) (lf 13134568224772871192612) (lf 3490073)))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 1204359) (lf 1204359)) (node (lf 55528357404707) (lf 15435874371) (lf 55528357404707) (lf 55528357404707)) (lf 12953575585) (lf 1071984270166769830)) (node (node (lf 1302673) (lf 3359063) (lf 1302673) (lf 1302673)) (node (lf 103915460059301) (lf 138554572243056) (lf 103915460059301) (lf 103915460059301)) (lf 5167947789) (lf 139104396091565)) (node (node (lf 47830836387863) (lf 12080701492) (lf 47830836387863) (lf 47830836387863)) (lf 33538661720085) (lf 14430027926) (lf 2072805)) (node (node (lf 4228128799) (lf 138550008840236) (lf 4228128799) (lf 4228128799)) (lf 68723839311901) (lf 105785658228184424395685918) (lf 141304224686273))) (node (node (node (lf 11074084997) (lf 3424565) (lf 11074084997) (lf 11074084997)) (node (lf 56628540137507) (lf 138551887888456) (lf 56628540137507) (lf 56628540137507)) (lf 55531042021381) (lf 16712016103)) (node (node (lf 14026940557) (lf 3375461) (lf 14026940557) (lf 14026940557)) (lf 3154468903) (lf 778319) (lf 110621361578709332299202606)) (node (node (lf 18143619768341) (lf 16107233392) (lf 18143619768341) (lf 18143619768341)) (lf 12819292327) (lf 6241869907) (lf 8523849851)) (node (node (lf 14966579351) (lf 139650057355316) (lf 14966579351) (lf 14966579351)) (lf 103915996946589) (lf 53332690051105) (lf 3350935))) (node (node (node (lf 1122313) (lf 3326271) (lf 1122313) (lf 1122313)) (node (lf 1908903) (lf 17046683727) (lf 1908903) (lf 1908903)) (lf 98530627489893313900199942) (lf 7449960547)) (node (node (lf 84672462880915) (lf 3285391) (lf 84672462880915) (lf 84672462880915)) (lf 62125695688749) (lf 132506252353741) (lf 62129856946225)) (node (node (lf 102815008792731) (lf 10201194520) (lf 102815008792731) (lf 102815008792731)) (lf 2040001) (lf 68725987057749) (lf 17249050845)) (node (node (lf 87046200935750735069642768) (lf 105565599039546) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69823216705591) (lf 7181492323) (lf 3244303))) (node (node (node (lf 42334217707533) (lf 3195211) (lf 42334217707533) (lf 42334217707533)) (node (lf 102815948431523) (lf 139652339056726) (lf 102815948431523) (lf 102815948431523)) (lf 876635) (lf 62129722662957)) (node (node (lf 86321931657363) (lf 3219847) (lf 86321931657363) (lf 86321931657363)) (lf 106114751766673) (lf 6241820755) (lf 9445818463007429755056)) (node (node (lf 85837127663781805736230924) (lf 117658213859356) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 104466155389082) (lf 123709890928797) (lf 140754602934462)) (node (node (lf 8265006124671624773776) (lf 117660629778496) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200551833775) (lf 1062977070777794724) (lf 3277083)))) (node (node (node (node (lf 1597603) (lf 3309867) (lf 1597603) (lf 1597603)) (node (lf 55528357404677) (lf 2031811) (lf 55528357404677) (lf 55528357404677)) (lf 565315) (lf 57731273498697)) (node (node (lf 1187857) (lf 3490139) (lf 1187857) (lf 1187857)) (node (lf 130303739076749) (lf 139654889193596) (lf 130303739076749) (lf 130303739076749)) (lf 100344827939109294114897932) (lf 9298240007368016167116)) (node (node (lf 47832447049751) (lf 12885426183) (lf 47832447049751) (lf 47832447049751)) (lf 11363464594523139899412) (lf 5839167513) (lf 1876149)) (node (node (lf 6375596059) (lf 105565196386356) (lf 6375596059) (lf 6375596059)) (lf 106115557187757) (lf 123710025195679) (lf 141303956119745))) (node (node (node (lf 11074183301) (lf 3359031) (lf 11074183301) (lf 11074183301)) (node (lf 11745419427) (lf 14362001487) (lf 11745419427) (lf 11745419427)) (lf 125907840344261) (lf 16175145189)) (node (node (lf 14027202705) (lf 3539301) (lf 14027202705) (lf 14027202705)) (lf 7449600047) (lf 1827023) (lf 132507192090799)) (node (node (lf 1677893641) (lf 16912539772) (lf 1677893641) (lf 1677893641)) (lf 1499317) (lf 6107586587) (lf 8523833451)) (node (node (lf 18144022470681) (lf 13087719478) (lf 18144022470681) (lf 18144022470681)) (lf 1564735) (lf 12986944728738600452128) (lf 3514795))) (node (node (node (lf 84122371432581) (lf 3440961) (lf 84122371432581) (lf 84122371432581)) (node (lf 1908873) (lf 125358553464916) (lf 1908873) (lf 1908873)) (lf 8486466157489704943750) (lf 16040960235)) (node (node (lf 46730922074131) (lf 3408241) (lf 46730922074131) (lf 46730922074131)) (lf 62126769446929) (lf 123709085524113) (lf 13577312605488510992432)) (node (node (lf 102815008776339) (lf 123155503644696) (lf 102815008776339) (lf 102815008776339)) (lf 94902964506261946789871642) (lf 68725718556749) (lf 2089087)) (node (node (lf 123705863954585) (lf 123157785346106) (lf 123705863954585) (lf 123705863954585)) (lf 106115691405495) (lf 1876069) (lf 3457297))) (node (node (node (lf 9887797112474236461060) (lf 3342667) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 129205167022243) (lf 16644833376) (lf 129205167022243) (lf 129205167022243)) (lf 1794253) (lf 68726792429613)) (node (node (lf 86321931657349) (lf 3441021) (lf 86321931657349) (lf 86321931657349)) (lf 16174817457) (lf 6241820693) (lf 974899)) (node (node (lf 121506572230797) (lf 138548935098396) (lf 121506572230797) (lf 121506572230797)) (lf 35738222026781) (lf 121510330736797) (lf 141304359002353)) (node (node (lf 2617548835) (lf 131954281152576) (lf 2617548835) (lf 2617548835)) (lf 9371810785588483047582) (lf 61029808136231) (lf 3440925))))) (node (node (node (node (node (lf 286725) (lf 3277089) (lf 286725) (lf 286725)) (node (lf 6644097059) (lf 14227767363) (lf 6644097059) (lf 6644097059)) (lf 35738221944865) (lf 108203214782563847118569510)) (node (node (lf 112711552868493) (lf 3227987) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926672416781) (lf 16644866148) (lf 59926672416781) (lf 59926672416781)) (lf 1925315) (lf 132507057873069)) (node (node (lf 7822230220957885309074) (lf 3383707) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 3557187619) (lf 52232641470487) (lf 811059)) (node (node (lf 8117414157133615939732) (lf 105564659515436) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860077) (lf 9298154428528259072156) (lf 141304358904033))) (node (node (node (lf 4630585349) (lf 3522861) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565667) (lf 13893173320) (lf 125905692565667) (lf 125905692565667)) (lf 1630403) (lf 136904835916005)) (node (node (lf 3288473609) (lf 3293535) (lf 3288473609) (lf 3288473609)) (lf 8707709974640019669132) (lf 15906480325) (lf 69826572574823)) (node (node (lf 118208171548823) (lf 14362001415) (lf 118208171548823) (lf 118208171548823)) (lf 34638307581975) (lf 6510256153) (lf 8523800631)) (node (node (lf 10805829783) (lf 117659824472116) (lf 10805829783) (lf 10805829783)) (lf 103916399599773) (lf 140202699612319) (lf 3195139))) (node (node (node (lf 188423) (lf 3359035) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 15302516836) (lf 127005875298467) (lf 127005875298467)) (lf 117111747289221) (lf 16175145161)) (node (node (lf 5570207763) (lf 3539303) (lf 5570207763) (lf 5570207763)) (lf 16040452267) (lf 62128917192777) (lf 140203773485231)) (node (node (lf 32437673631771) (lf 98966247473176) (lf 32437673631771) (lf 32437673631771)) (lf 1499289) (lf 14967070875) (lf 1711436586065690716)) (node (node (lf 53328528777241) (lf 123157516910646) (lf 53328528777241) (lf 53328528777241)) (lf 35738356211759) (lf 1153045214564941984) (lf 3326217))) (node (node (node (lf 10268844169) (lf 3178821) (lf 10268844169) (lf 10268844169)) (node (lf 58827831861283) (lf 139652204838996) (lf 58827831861283) (lf 58827831861283)) (lf 128107132035271) (lf 62129722712165)) (node (node (lf 29138736029701) (lf 3391859) (lf 29138736029701) (lf 29138736029701)) (lf 132503030849709) (lf 5839167571) (lf 132507057856721)) (node (node (lf 981886983952621714) (lf 138548666662936) (lf 981886983952621714) (lf 981886983952621714)) (lf 94905178124557991190806554) (lf 105181121531399715726917660) (lf 14093884494345342271550)) (node (node (lf 123705863938193) (lf 139650460008506) (lf 123705863938193) (lf 123705863938193)) (lf 140200686117039) (lf 13134568226422340206660) (lf 3277079)))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 1204357) (lf 1204357)) (node (lf 93469629776035) (lf 15033172035) (lf 93469629776035) (lf 93469629776035)) (lf 1441187619047604256) (lf 130857454854310)) (node (node (lf 385041) (lf 3391829) (lf 385041) (lf 385041)) (node (lf 90673421238057828838834188) (lf 138553901154406) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 5436448837) (lf 132507057823949)) (node (node (lf 30238247673875) (lf 3539327) (lf 30238247673875) (lf 30238247673875)) (lf 3691405331) (lf 14899929286) (lf 2040037)) (node (node (lf 1302559) (lf 123156845821996) (lf 1302559) (lf 1302559)) (lf 68723839311925) (lf 69825498701855) (lf 141304224751841))) (node (node (node (lf 4630814725) (lf 3326257) (lf 4630814725) (lf 4630814725)) (node (lf 15369281669) (lf 126457259802696) (lf 15369281669) (lf 15369281669)) (lf 55530236715013) (lf 132506789404873)) (node (node (lf 82209907429036952849055752) (lf 3490145) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3288719399) (lf 1695823) (lf 69826438291503)) (node (node (lf 7895918115861830975622) (lf 15301640199) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11437512784544503578646) (lf 1549285556453179416) (lf 13798732086115580952630)) (node (node (lf 12819095707) (lf 131953475846196) (lf 12819095707) (lf 12819095707)) (lf 106115557073053) (lf 9371950412022486253726) (lf 3285391))) (node (node (node (lf 1237127) (lf 3244351) (lf 1237127) (lf 1237127)) (node (lf 1450151) (lf 2031823) (lf 1450151) (lf 1450151)) (lf 8412670172895966150788) (lf 7449976939)) (node (node (lf 10134659219) (lf 3539307) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715651750) (lf 101553901350691461298454544) (lf 9372026984762097385646)) (node (node (lf 10404369013426501156891) (lf 10201096216) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 2039989) (lf 68725718605909) (lf 14020088513050138345532)) (node (node (lf 53328528744465) (lf 16644489270) (lf 53328528744465) (lf 53328528744465)) (lf 69823350956063) (lf 6913040483) (lf 3326221))) (node (node (node (lf 1155085) (lf 3260743) (lf 1155085) (lf 1155085)) (node (lf 96218878664867) (lf 131955757547606) (lf 96218878664867) (lf 96218878664867)) (lf 1044949476249747592) (lf 68726792478765)) (node (node (lf 46732801187861) (lf 3342711) (lf 46732801187861) (lf 46732801187861)) (lf 12953460909) (lf 5839151123) (lf 8892402629997261095088)) (node (node (lf 85837127663781805736280084) (lf 100066027552796) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 104466222637210) (lf 121510733455517) (lf 140203773386943)) (node (node (lf 123708011454609) (lf 12885549120) (lf 123708011454609) (lf 123708011454609)) (lf 140200551866551) (lf 13134568226422339960868) (lf 3522841)))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 16107044931) (lf 55528894275619) (lf 55528894275619)) (lf 17248559295) (lf 130857387475110)) (node (node (lf 1433745) (lf 3227993) (lf 1433745) (lf 1433745)) (node (lf 130303739125925) (lf 139654083887216) (lf 130303739125925) (lf 130303739125925)) (lf 7315628109) (lf 132507057627309)) (node (node (lf 47832447000599) (lf 12214255623) (lf 47832447000599) (lf 47832447000599)) (lf 1387141674136125476) (lf 122060220711062) (lf 2072789)) (node (node (lf 6375612447) (lf 139649520484396) (lf 6375612447) (lf 6375612447)) (lf 33538661785629) (lf 105785658223678075989245982) (lf 141304224555201))) (node (node (node (lf 13221568645) (lf 3473717) (lf 13221568645) (lf 13221568645)) (node (lf 56628540203047) (lf 139651399532616) (lf 56628540203047) (lf 56628540203047)) (lf 97926090784102505085681668) (lf 15638257865)) (node (node (lf 10805715081) (lf 3391845) (lf 10805715081) (lf 10805715081)) (lf 4228243499) (lf 909391) (lf 110621361574202983892762670)) (node (node (lf 13745439023113) (lf 2031623) (lf 13745439023113) (lf 13745439023113)) (lf 12819292311) (lf 6241869851) (lf 8389615723)) (node (node (lf 14966841503) (lf 102266795671606) (lf 14966841503) (lf 14966841503)) (lf 139100905971885) (lf 6510338081) (lf 3416479))) (node (node (node (lf 40133852209157) (lf 3350935) (lf 40133852209157) (lf 40133852209157)) (node (lf 11879620745) (lf 17047347326) (lf 11879620745) (lf 11879620745)) (lf 127008023060679) (lf 8255299691)) (node (node (lf 1220629) (lf 3309935) (lf 1220629) (lf 1220629)) (lf 62126769446959) (lf 123709085556881) (lf 62129856913457)) (node (node (lf 120407194837147) (lf 13892780056) (lf 120407194837147) (lf 120407194837147)) (lf 2039961) (lf 53332555767837) (lf 17249050813)) (node (node (lf 88521357631641) (lf 13893058618) (lf 88521357631641) (lf 88521357631641)) (lf 69823216705583) (lf 6913024035) (lf 3260687))) (node (node (node (lf 24740957888517) (lf 3244363) (lf 24740957888517) (lf 24740957888517)) (node (lf 129204227498147) (lf 125359358771296) (lf 129204227498147) (lf 129204227498147)) (lf 12175328519692063703106) (lf 68727060930637)) (node (node (lf 117108257235091) (lf 3375485) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607917) (lf 5704933445) (lf 1007735)) (node (node (lf 88521223397517) (lf 123155772080156) (lf 88521223397517) (lf 88521223397517)) (lf 1548349) (lf 139103322218701) (lf 1153061708313116862)) (node (node (lf 8265006124671624741008) (lf 123158187999296) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200551833759) (lf 1892455) (lf 3326235)))) (node (node (node (node (lf 873787397950718084) (lf 3326251) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894275589) (lf 16912449603) (lf 55528894275589) (lf 55528894275589)) (lf 581699) (lf 62129454243913)) (node (node (lf 1140957193) (lf 3178845) (lf 1140957193) (lf 1140957193)) (lf 6936768500368374268044) (lf 14027432133) (lf 8855504637150434525356)) (node (node (lf 84023517438318590189256710) (lf 12886007872) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1387141674136010772) (lf 6510272585) (lf 1745077)) (node (node (lf 4228112407) (lf 13087703092) (lf 4228112407) (lf 4228112407)) (lf 106115557187741) (lf 140202833862871) (lf 141303419248833))) (node (node (node (lf 13221666949) (lf 3408183) (lf 13221666949) (lf 13221666949)) (node (lf 15503515811) (lf 14362992726) (lf 15503515811) (lf 15503515811)) (lf 112713432342661) (lf 16712016101)) (node (node (lf 7674638256168252833928) (lf 3359079) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819243183) (lf 1958095) (lf 140203907735783)) (node (node (lf 10330320810210796666888) (lf 17046683655) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12282405017) (lf 8255135771) (lf 8523833435)) (node (node (lf 35736342749213) (lf 109963377180726) (lf 35736342749213) (lf 35736342749213)) (lf 35738356244535) (lf 123710025212113) (lf 3547567))) (node (node (node (lf 9731907717) (lf 3473729) (lf 9731907717) (lf 9731907717)) (node (lf 1044931881714614408) (lf 126458065109076) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 1646665) (lf 15906726059)) (node (node (lf 29139004465171) (lf 3457393) (lf 29139004465171) (lf 29139004465171)) (lf 11215908654132681342992) (lf 132505178546321) (lf 13577312605488510795824)) (node (node (lf 120409073901723) (lf 125354526933016) (lf 120409073901723) (lf 120409073901723)) (lf 94905178124558541550665770) (lf 51132995575837) (lf 14093884496544902529118)) (node (node (lf 123708011454623) (lf 125356808634426) (lf 123708011454623) (lf 123708011454623)) (lf 106115691405487) (lf 59930162520101) (lf 3358995))) (node (node (node (lf 9887797121270329483268) (lf 3490125) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1053937981860438178) (lf 138553498501216) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1925325) (lf 68726792233005)) (node (node (lf 117108525703317) (lf 3473789) (lf 117108525703317) (lf 117108525703317)) (lf 16174686353) (lf 12544200348022960848916) (lf 1007715)) (node (node (lf 121508719730843) (lf 139648446742556) (lf 121508719730843) (lf 121508719730843)) (lf 68723839311931) (lf 139103053652125) (lf 141304359002337)) (node (node (lf 2885984291) (lf 16644571200) (lf 2885984291) (lf 2885984291)) (lf 9371806279240076607646) (lf 108203214782563847118798918) (lf 3490077))))) (node (node (node (node (node (lf 286739) (lf 3359011) (lf 286739) (lf 286739)) (node (lf 6644129827) (lf 14228676692) (lf 6644129827) (lf 6644129827)) (lf 11806208975238779502624) (lf 108203214782563297027211302)) (node (node (lf 95118293049477) (lf 3277139) (lf 95118293049477) (lf 95118293049477)) (node (lf 90671650296583557193433100) (lf 138553766936676) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 1925339) (lf 130307900350637)) (node (node (lf 7822230218758660702340) (lf 3408255) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3557187603) (lf 52232641372183) (lf 679987)) (node (node (lf 8117414157133615939724) (lf 13892943916) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723570860061) (lf 1826911) (lf 141304358904001))) (node (node (node (lf 2483134469) (lf 3178801) (lf 2483134469) (lf 2483134469)) (node (lf 12148121765) (lf 116561655005256) (lf 12148121765) (lf 12148121765)) (lf 1613893) (lf 128108608659657)) (node (node (lf 3288604689) (lf 3318163) (lf 3288604689) (lf 3288604689)) (lf 8707709976289488437388) (lf 13758931085) (lf 62129856897071)) (node (node (lf 118209782145171) (lf 14362402902) (lf 118209782145171) (lf 118209782145171)) (lf 65425170161687) (lf 5704851481) (lf 7986798679)) (node (node (lf 12819112095) (lf 123157382692916) (lf 12819112095) (lf 12819112095)) (lf 139100906021037) (lf 140202699579551) (lf 3227907))) (node (node (node (lf 319495) (lf 3391803) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 15436734566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 125908377182341) (lf 16712016073)) (node (node (lf 1812127763) (lf 3228009) (lf 1812127763) (lf 1812127763)) (lf 12819226791) (lf 53331750363153) (lf 140203773452463)) (node (node (lf 32437539397651) (lf 100065759117336) (lf 32437539397651) (lf 32437539397651)) (lf 2039991) (lf 122060556427418) (lf 1711436586065690684)) (node (node (lf 35736342732817) (lf 125356540198966) (lf 35736342732817) (lf 35736342732817)) (lf 35738356211743) (lf 9445746397716005126304) (lf 3178765))) (node (node (node (lf 13490069641) (lf 3227973) (lf 13490069641) (lf 13490069641)) (node (lf 10994520702001000833058) (lf 123159664394326) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 114912455614601) (lf 68727060930667)) (node (node (lf 46730922074117) (lf 3424627) (lf 46730922074117) (lf 46730922074117)) (lf 12953460911) (lf 6107603027) (lf 141303419347153)) (node (node (lf 1286173) (lf 139648178307096) (lf 1286173) (lf 1286173)) (lf 103916399583387) (lf 123709890978005) (lf 115457101795695841518534718)) (node (node (lf 123708011454621) (lf 12885450816) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117023) (lf 13134568226422340206628) (lf 3408153)))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 15033983072) (lf 1351717) (lf 1351717)) (lf 1441187618913386528) (lf 1071984270166769830)) (node (node (lf 385055) (lf 3424597) (lf 385055) (lf 385055)) (node (lf 90673421238059478307602444) (lf 139653412798566) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 6241787981) (lf 132507057823917)) (node (node (lf 47830433718291) (lf 10200743943) (lf 47830433718291) (lf 47830433718291)) (lf 3959840787) (lf 122060220711062) (lf 2040021)) (node (node (lf 2214846491) (lf 131952938975276) (lf 2214846491) (lf 2214846491)) (lf 35738221912093) (lf 105784551419033653416149022) (lf 141304224751809))) (node (node (node (lf 9463472261) (lf 3375413) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565637) (lf 131954818023496) (lf 125905692565637) (lf 125905692565637)) (lf 55531042086981) (lf 16175145191)) (node (node (lf 9731940489) (lf 3514795) (lf 9731940489) (lf 9731940489)) (lf 4228259887) (lf 663631) (lf 110620845065368920025317422)) (node (node (lf 7896026205551422750854) (lf 15435874311) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11437512780695877238806) (lf 1794139) (lf 2105593)) (node (node (lf 14966579355) (lf 16644472884) (lf 14966579355) (lf 14966579355)) (lf 139101174472877) (lf 1843297) (lf 3293443))) (node (node (node (lf 1368199) (lf 3277119) (lf 1368199) (lf 1368199)) (node (lf 15637815463) (lf 16912449615) (lf 15637815463) (lf 15637815463)) (lf 1630279) (lf 7315742819)) (node (node (lf 10403094675) (lf 3309933) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 123709085556937) (lf 9372022478413690945710)) (node (node (lf 10404369013426501148690) (lf 13087473688) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 16711590041) (lf 51133398294557) (lf 1711436585126035516)) (node (node (lf 53330676293657) (lf 138550679928886) (lf 53330676293657) (lf 53330676293657)) (lf 34638576148527) (lf 7181475939) (lf 3162383))) (node (node (node (lf 24740152582149) (lf 3342663) (lf 24740152582149) (lf 24740152582149)) (node (lf 102816082665643) (lf 16644751446) (lf 102816082665643) (lf 102816082665643)) (lf 1044949476249731208) (lf 68727060930661)) (node (node (lf 46732801122309) (lf 3449251) (lf 46732801122309) (lf 46732801122309)) (lf 11879686289) (lf 102157552558725185994768402) (lf 9445818464107209818288)) (node (node (lf 85837127663781805736280076) (lf 105563585773596) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 855787295844155546) (lf 139103053766813) (lf 140754603065566)) (node (node (lf 7084274890716363292816) (lf 13893107776) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200551866543) (lf 15906676933) (lf 3195163)))) (node (node (node (node (lf 1335443) (lf 3195179) (lf 1335443) (lf 1335443)) (node (lf 29140078338053) (lf 16107724912) (lf 29140078338053) (lf 29140078338053)) (lf 17248559265) (lf 1908841)) (node (node (lf 1433759) (lf 3342681) (lf 1433759) (lf 1433759)) (node (lf 130304812884139) (lf 16913465468) (lf 130304812884139) (lf 130304812884139)) (lf 6241755149) (lf 130307497500845)) (node (node (lf 30238650327059) (lf 12214919222) (lf 30238650327059) (lf 30238650327059)) (lf 1387141674136125460) (lf 6510272597) (lf 2072757)) (node (node (lf 2080595991) (lf 100067638165556) (lf 2080595991) (lf 2080595991)) (lf 68723570810925) (lf 123710025195735) (lf 141303956250849))) (node (node (node (lf 10000375941) (lf 3506485) (lf 10000375941) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 14227767375) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 97926681079912863791333380) (lf 136905372803301)) (node (node (lf 11879587985) (lf 3424613) (lf 11879587985) (lf 11879587985)) (lf 7449468971) (lf 1712335) (lf 132507192090855)) (node (node (lf 18143619768329) (lf 2031751) (lf 18143619768329) (lf 18143619768329)) (lf 12282290327) (lf 8255168603) (lf 8389615707)) (node (node (lf 8191210140627843104918) (lf 105565330604086) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905906333) (lf 6510321745) (lf 3449251))) (node (node (node (lf 40133852274697) (lf 3375425) (lf 40133852274697) (lf 40133852274697)) (node (lf 1908901) (lf 117661971955796) (lf 1908901) (lf 1908901)) (lf 7896134315035445444742) (lf 7449960491)) (node (node (lf 15944596496403) (lf 3342703) (lf 15944596496403) (lf 15944596496403)) (lf 35737416605713) (lf 132505178579089) (lf 62129722499121)) (node (node (lf 102814874558611) (lf 116558433779736) (lf 102814874558611) (lf 102814874558611)) (lf 1116998272919437464) (lf 68725987057741) (lf 16980484317)) (node (node (lf 106113677910173) (lf 116560715481146) (lf 106113677910173) (lf 106113677910173)) (lf 69823216705567) (lf 7181459491) (lf 3293455))) (node (node (node (lf 42334217674757) (lf 3260747) (lf 42334217674757) (lf 42334217674757)) (node (lf 129205167038635) (lf 126458870415456) (lf 129205167038635) (lf 129205167038635)) (lf 1695949) (lf 68727060930605)) (node (node (lf 99516339626131) (lf 3391869) (lf 99516339626131) (lf 99516339626131)) (lf 132503030833297) (lf 51132995624981) (lf 974947)) (node (node (lf 103914654638235) (lf 131951865233436) (lf 103914654638235) (lf 103914654638235)) (lf 35738222026805) (lf 123709890863261) (lf 140203706269886)) (node (node (lf 8265006124671490523280) (lf 125357211287616) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 7084410014100092207262) (lf 61029942616103) (lf 3375389)))) (node (node (node (node (lf 1089541) (lf 3391789) (lf 1089541) (lf 1089541)) (node (lf 10773348923200854310916) (lf 16913031292) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 680003) (lf 62129454227529)) (node (node (lf 2214731789) (lf 3277149) (lf 2214731789) (lf 2214731789)) (lf 8707709976289488486564) (lf 14832771277) (lf 9298226494919463764140)) (node (node (lf 84023517546408279781031942) (lf 1695751) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1482917) (lf 6510272537) (lf 1135043460841767092)) (node (node (lf 6375596055) (lf 109963242962996) (lf 6375596055) (lf 6375596055)) (lf 139101174472891) (lf 123710025162911) (lf 9482761497348356702400))) (node (node (node (lf 13221798021) (lf 3424567) (lf 13221798021) (lf 13221798021)) (node (lf 12282355879) (lf 15033172047) (lf 12282355879) (lf 12282355879)) (lf 125908377215173) (lf 15638241481)) (node (node (lf 1204243) (lf 3408231) (lf 1204243) (lf 1204243)) (lf 16040468655) (lf 1712209) (lf 132507192058031)) (node (node (lf 10805780631) (lf 17046757502) (lf 10805780631) (lf 10805780631)) (lf 16711606453) (lf 104576584825608357357961242) (lf 8523833403)) (node (node (lf 35736342749209) (lf 13893025846) (lf 35736342749209) (lf 35736342749209)) (lf 35738356244527) (lf 141302345490653) (lf 3383707))) (node (node (node (lf 10268778629) (lf 3506497) (lf 10268778629) (lf 10268778629)) (node (lf 1400875) (lf 131955623329876) (lf 1400875) (lf 1400875)) (lf 57729796874309) (lf 16040943787)) (node (node (lf 46732801122323) (lf 3482023) (lf 46732801122323) (lf 46732801122323)) (lf 11216124826914795126800) (lf 132506252353681) (lf 13577312604388730732592)) (node (node (lf 120409073868947) (lf 126454038577176) (lf 120409073868947) (lf 120409073868947)) (lf 94905178124558541550665754) (lf 68725718556701) (lf 14093884496544902529086)) (node (node (lf 88521223381137) (lf 131953878499386) (lf 88521223381137) (lf 88521223381137)) (lf 106115691405471) (lf 59930430971973) (lf 3178773))) (node (node (node (lf 86321394720901) (lf 3178833) (lf 86321394720901) (lf 86321394720901)) (node (lf 1417261) (lf 139653010145376) (lf 1417261) (lf 1417261)) (lf 1794255) (lf 110016382146554406048989228)) (node (node (lf 117108257235077) (lf 3506557) (lf 117108257235077) (lf 117108257235077)) (lf 132504104607889) (lf 120960574849172) (lf 1007699)) (node (node (lf 121506840682637) (lf 98967589650476) (lf 121506840682637) (lf 121506840682637)) (lf 33539064504365) (lf 9298167940976811344076) (lf 141304358969585)) (node (node (lf 3422855203) (lf 138551351017536) (lf 3422855203) (lf 3422855203)) (lf 1581121) (lf 108203214782563847118798886) (lf 3522845))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178789) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 87650737709102135901454371) (lf 14362001475) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1441187619047702576) (lf 131407143297191)) (node (node (lf 112711552966797) (lf 3342675) (lf 112711552966797) (lf 112711552966797)) (node (lf 90673421238059478307651620) (lf 139653278580836) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1053962173398220994) (lf 139104127639725)) (node (node (lf 7822230220957885309060) (lf 3441023) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3959873587) (lf 103367511432038389123694614) (lf 13651140118577370775602)) (node (node (lf 8117414155484147122316) (lf 116559775957036) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35738221977645) (lf 69825498701915) (lf 141304358772929))) (node (node (node (lf 4630618117) (lf 3244337) (lf 4630618117) (lf 4630618117)) (node (lf 11611185285) (lf 117661166649416) (lf 11611185285) (lf 11611185285)) (lf 55530505183301) (lf 15638257893)) (node (node (lf 5436088337) (lf 3342687) (lf 5436088337) (lf 5436088337)) (lf 1433647) (lf 15906611405) (lf 69826572574767)) (node (node (lf 118209782210711) (lf 15033171975) (lf 118209782210711) (lf 118209782210711)) (lf 11437260579116744491030) (lf 6510157849) (lf 7986798647)) (node (node (lf 14966595743) (lf 125356405981236) (lf 14966595743) (lf 14966595743)) (lf 139100906021021) (lf 8265145767599913156766) (lf 3252619))) (node (node (node (lf 581639) (lf 3440955) (lf 581639) (lf 581639)) (node (lf 1368229) (lf 16107823216) (lf 1368229) (lf 1368229)) (lf 7822338331541218279556) (lf 9150666052579048063176)) (node (node (lf 5570224147) (lf 3359083) (lf 5570224147) (lf 5570224147)) (lf 16040452263) (lf 62128917192721) (lf 8855513644349823500462)) (node (node (lf 50031738724379) (lf 102264782405656) (lf 50031738724379) (lf 50031738724379)) (lf 1581237) (lf 1810525) (lf 1711436586065559612)) (node (node (lf 53330676293661) (lf 126456051843126) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956087) (lf 1153045214564843680) (lf 3195149))) (node (node (node (lf 13490135177) (lf 3342661) (lf 13490135177) (lf 13490135177)) (node (lf 10994736874783114616866) (lf 125358687682646) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1044949476249747652) (lf 68726792478821)) (node (node (lf 46732801155093) (lf 3539315) (lf 46732801155093) (lf 46732801155093)) (lf 16174686383) (lf 5704933395) (lf 9445818464107210014928)) (node (node (lf 51129505521685) (lf 94568469331996) (lf 51129505521685) (lf 51129505521685)) (lf 105015911211163) (lf 139103322218715) (lf 141304358887647)) (node (node (lf 123705863905425) (lf 13087801408) (lf 123705863905425) (lf 123705863905425)) (lf 105015911309487) (lf 13134550210374361710628) (lf 3424537)))) (node (node (node (node (lf 1597573) (lf 3260711) (lf 1597573) (lf 1597573)) (node (lf 29140078338083) (lf 15301640259) (lf 29140078338083) (lf 29140078338083)) (lf 12953575613) (lf 127558852591782)) (node (node (lf 9961593105864873607174) (lf 3490133) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 97318390292645) (lf 16644964464) (lf 97318390292645) (lf 97318390292645)) (lf 6241755205) (lf 139104396091597)) (node (node (lf 30238650343447) (lf 10201653272) (lf 30238650343447) (lf 30238650343447)) (lf 1482805) (lf 14899929238) (lf 2039989)) (node (node (lf 2214846487) (lf 16644407340) (lf 2214846487) (lf 2214846487)) (lf 68723839311917) (lf 105785658228184424664121374) (lf 141304224686305))) (node (node (node (lf 10000343173) (lf 3391797) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 16644636744) (lf 1368103) (lf 1368103)) (lf 46734412128261) (lf 136904835915977)) (node (node (lf 10805715085) (lf 3342691) (lf 10805715085) (lf 10805715085)) (lf 7449485359) (lf 647239) (lf 110621361578709332567638062)) (node (node (lf 1253401) (lf 16107044871) (lf 1253401) (lf 1253401)) (lf 11437512784544503480342) (lf 6376104027) (lf 17249018089)) (node (node (lf 12819095703) (lf 138550545711156) (lf 12819095703) (lf 12819095703)) (lf 139101174472861) (lf 6510338141) (lf 3326211))) (node (node (node (lf 1630343) (lf 3309887) (lf 1630343) (lf 1630343)) (node (lf 1368201) (lf 16913129596) (lf 1368201) (lf 1368201)) (lf 56630687899719) (lf 7315742763)) (node (node (lf 10403111059) (lf 3211631) (lf 10403111059) (lf 10403111059)) (lf 35737416622125) (lf 132505178579145) (lf 1974385)) (node (node (lf 87421711769747) (lf 109961363914776) (lf 87421711769747) (lf 87421711769747)) (lf 1581209) (lf 68725718605853) (lf 17249050861)) (node (node (lf 53330676293649) (lf 139650191573046) (lf 53330676293649) (lf 53330676293649)) (lf 34638576148511) (lf 6778806307) (lf 3211535))) (node (node (node (lf 24740957921293) (lf 3162443) (lf 24740957921293) (lf 24740957921293)) (node (lf 129204361732267) (lf 138552827412566) (lf 129204361732267) (lf 129204361732267)) (lf 745549) (lf 62129722662989)) (node (node (lf 83418980732527781374738436) (lf 3187075) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16174686381) (lf 1744981) (lf 9445818464106941382832)) (node (node (lf 85837127663780156267462668) (lf 116558702215196) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 103366643761306) (lf 123709890928845) (lf 140754603065534)) (node (node (lf 8265006124671624773784) (lf 116561118134336) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 140200551866527) (lf 15369543845) (lf 3244315)))) (node (node (node (node (lf 1597587) (lf 3244331) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 2031683) (lf 55528894341157) (lf 55528894341157)) (lf 9445602264933595480224) (lf 62129454243941)) (node (node (lf 927837191354318982) (lf 3359067) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 130303739125901) (lf 17047683198) (lf 130303739125901) (lf 130303739125901)) (lf 7315496973) (lf 139104127393965)) (node (node (lf 47832446984211) (lf 12483354682) (lf 47832446984211) (lf 47832446984211)) (lf 1387137825643986964) (lf 5839167561) (lf 1876181)) (node (node (lf 4228112411) (lf 102266661453876) (lf 4228112411) (lf 4228112411)) (lf 68723570810909) (lf 140202833862875) (lf 141303956250817))) (node (node (node (lf 13221601413) (lf 3522869) (lf 13221601413) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 14228774996) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 117111747322053) (lf 132506789388489)) (node (node (lf 14027071633) (lf 3457381) (lf 14027071633) (lf 14027071633)) (lf 7449468967) (lf 1695943) (lf 140203907735787)) (node (node (lf 2214797333) (lf 16912449543) (lf 2214797333) (lf 2214797333)) (lf 104465886920854) (lf 6376087579) (lf 8389615675)) (node (node (lf 1318945) (lf 12214362166) (lf 1318945) (lf 1318945)) (lf 9298023808193998979228) (lf 6510321697) (lf 3482023))) (node (node (node (lf 9740205138888510980100) (lf 3408193) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1450121) (lf 123159530176596) (lf 1450121) (lf 1450121)) (lf 8486430125394151096454) (lf 109412288176133265261609002)) (node (node (lf 29138736029715) (lf 3375473) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446957) (lf 132506252353737) (lf 13577312605488510992464)) (node (node (lf 120409073885339) (lf 117657945423896) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 68725987057693) (lf 1153060608667254972)) (node (node (lf 123705863954589) (lf 117660227125306) (lf 123705863954589) (lf 123705863954589)) (lf 96114251522628260181950494) (lf 106993846205060452603936802) (lf 3326223))) (node (node (node (lf 42334217805837) (lf 3293515) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816082649251) (lf 131956428636256) (lf 102816082649251) (lf 102816082649251)) (lf 1679555) (lf 68726792429645)) (node (node (lf 117108525670547) (lf 3416479) (lf 117108525670547) (lf 117108525670547)) (lf 12953460881) (lf 6241820741) (lf 974931)) (node (node (lf 121506840682651) (lf 16644276252) (lf 121506840682651) (lf 121506840682651)) (lf 35738222026797) (lf 139103322218653) (lf 141304359002361)) (node (node (lf 1335331) (lf 126456722931776) (lf 1335331) (lf 1335331)) (lf 9371810785588751483038) (lf 61029808365607) (lf 3391773)))) (node (node (node (node (lf 872488965) (lf 3440941) (lf 872488965) (lf 872488965)) (node (lf 11611185315) (lf 17046683715) (lf 11611185315) (lf 11611185315)) (lf 811075) (lf 1621357445551800392)) (node (node (lf 3288473613) (lf 3244383) (lf 3288473613) (lf 3288473613)) (lf 8707655931444491223180) (lf 15906513101) (lf 1957999)) (node (node (lf 87421443301523) (lf 14227767303) (lf 87421443301523) (lf 87421443301523)) (lf 1499191) (lf 5839069209) (lf 8523800679)) (node (node (lf 6375858207) (lf 13893009460) (lf 6375858207) (lf 6375858207)) (lf 103916399665325) (lf 140202833862815) (lf 3162371))) (node (node (node (lf 7231862348606289805445) (lf 3473719) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503581351) (lf 15034081376) (lf 15503581351) (lf 15503581351)) (lf 117111478853765) (lf 136905372803273)) (node (node (lf 1543675923) (lf 3424615) (lf 1543675923) (lf 1543675923)) (lf 11745452199) (lf 62128917192781) (lf 140203907735727)) (node (node (lf 720660063086346376) (lf 85772107743256) (lf 720660063086346376) (lf 720660063086346376)) (lf 1581239) (lf 14967087323) (lf 2072701)) (node (node (lf 53330676293663) (lf 116560447045686) (lf 53330676293663) (lf 53330676293663)) (lf 35738356244511) (lf 1153045214564942032) (lf 3178761))) (node (node (node (lf 110511187370117) (lf 3522881) (lf 110511187370117) (lf 110511187370117)) (node (lf 32438747504683) (lf 16644735060) (lf 32438747504683) (lf 32438747504683)) (lf 5436416009) (lf 130857723322538)) (node (node (lf 29139004497941) (lf 3539313) (lf 29139004497941) (lf 29139004497941)) (lf 11879702701) (lf 8265082710607389065360) (lf 132507192107217)) (node (node (lf 981871590655615122) (lf 131951596797976) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178124558541550600218) (lf 68725718491165) (lf 14093884496544902398014)) (node (node (lf 123705863938201) (lf 16644522042) (lf 123705863938201) (lf 123705863938201)) (lf 140200686117051) (lf 59930430971941) (lf 3211543))) (node (node (node (lf 95117487743109) (lf 3244369) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055131661) (lf 126459138850916) (lf 26941055131661) (lf 26941055131661)) (lf 1925327) (lf 132507057873125)) (node (node (lf 99516339626117) (lf 3539325) (lf 99516339626117) (lf 99516339626117)) (lf 3691421747) (lf 1761367) (lf 1007667)) (node (node (lf 6936696433977169445004) (lf 100067101294636) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 33539064504349) (lf 8265136760400524181660) (lf 141304358969569)) (node (node (lf 6644080675) (lf 139650862661696) (lf 6644080675) (lf 6644080675)) (lf 35738356260913) (lf 108202919607636519910162470) (lf 3178785))))))
set_option maxRecDepth 524288 in
private def p2486812 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bb2614c4530a15309e090850e984b08a42f84c118e623042611c6ef0de2129c32c848698431a7c3ae4bdf8942127423347b597be1ed418942f78842108c23342e585ee0b921f9c3f107e6025a60fc0d30629160e23d8582981f303c2f44c1d897612d43774c1b87360daa60cc23f0d8a182a60bc6f30e8d30566088314982704242874c11906207bc3a34c0f884a11b2606c1090b0a143a605c65d04f5302610f82710535301e10f823b04e2082a602c1550305300e11f86bd0c15300635d862b0c152ffe398875e97fb23bc3cf800690cb23a443247c191d21f025fdc64500ce11b25fcc6bb0c112fde17f80df17dd2fd65388729139d2fce2ab874697e30e2c4ff487990f211ca5f7c31515d32ba409d4bed84f60dc25f5c30106ea0c525f4c2ff06592f9e127833697cb15c427e4be387022d225f0c37b155d2f7e37f87030e962f7641c85e497b7019c2344bd98ba2174c55a4bd785fe2eaa5eac10f02162afa5dcc37b17712b3e1c08ace978b10a45e24bd38e8a2f4657d86dc968b044c394832a95470bc4170809685b70b6c551808e916f178c41ccb45116d1fae33687448fcf23b43f347bb8f761faa3e7c7cf011d1ef641c87bd10aa10225e7c5cb0bf52f361a98a9697972af418c4bc986962a5a5e3c12101a10de61bc8bc690e721cc2394bc7838210225e2c5cb0bc52f0e214861d0bd51fa606787e897830d144e7489d86a22a5a43ac89d0f5711cc3d58874977f021c15247e98352058a3dbc8ad0fd11ed641888330f6a1edc47c88b70e961bec2f24bbd874a09d41514ae383b22b8a312c4530c4a183a5ddc2d70cea2ee25b1cb630e892ee639b83bb0e8a2ede5638406976b010c022832c976717945d8c6fb0e892be637f86f915f12ebe0e68aff0e892eb6073831a9123240c4484bab872a0c4a3eec08f07ae1f4c468884c81df001c077879f11de1f725d4c5950a152e9e0db8408974b0f1c2034ae795ce210a480c901120620b25d1c5950a1d2e861738096973f0904307405f80be10fc2344b9d8c861bc217ec2fd05d2025a5cdc4db012d2e6605a82bd012d21be21a886f11de218a3d0c7a110de11ca5cbc30106ea0c4a5cac5cb0bc92e4e16c84c70db92e4622c863308a91d8e398874483eb2b4c3a241ef91da23e2056c1ef012207d2016c25b068600b405680688ec31d8c3798760971f1cf41ad4b8d81022e025c5c6fb0dfe179c5c4cabd06252d1e35f82e70ddd223e2a887b906321bfc382874709f623e4446c8ed11191ee641888350f6a1ee447c888f168d2e1e39183d106552e1637f87469707167404b4b8196ea025c5bfc15107d20daa5bac26d16e92df6272854b09f5144e229851296f721c42394b79860e0eec1ae4b77873e0daa5bac3e706d11fee3dc87fa86ef0ddc4f04b4d86ea2d325b9c3ed07de025a5b8c77b16df166c3b84b6d84e20dba59cc3db16712dae2c4875e96af0dac1b781a516ad2da616f809696cf1c5454a4b658a6e14cc2dc4b638ebe2bdc4794b6187c60f9404b4b5f962a25245aec35112c12d6e1c5896296b30e1c1c5899096af0b0404b47f791ee1fda5aacb1f06352d4e33086ea96a30bbc34886f0969f16fc2e481a703d920be18d87b38f6620ba435c8d110d52d361dd840495fb114c28847b38f662bf25a5c7310cf21d125a4c7370e8d2d1e27d86fd0e8d2d1646e88fa9687087c16f8b418472096a59fc2ff062d2cf6599801a96772af42f34b3987ba025a59bc2bb034a025a3fec7bb0ff9208646e882085cb0b9404b4b3591b222ce47b88b2966710842118468966311ac234849b08952cbe1cb855702e12cb62cd850e96570e5c2ae874a965308a412d4b278fbe2c9647887ec903b23dc40e481f906223b440f4b2396460bac17789f89647260c17c898c964308a431e825a963f2aa442b4b1d91e2205258dc5990a892816502801a9633135c2354b1786a60d244d64b1586a60d3c4fd4b13924228dc04b4b1189ae1722587c34b128522d647688b4961b17d43ae4b0b94ae298c3bf8a5e96130be437745f78bee1d72407c8d1101d2be657c8406960f06b40af4b0587a21d7a581c08f08e61f3c4788870960304240684aff958e1032455c8ad11552bf642b840c95f723d446c4af98eba2bae5758900917f23b445f48418f76210257bc90312012bd6313860a95e706a4067812895e30d4c4a74aef920e20f6476883c95db06ac2a24aeb9206215241bc7bb106d2ba641788f70fc92386383874711c22b9e48188f295cb15743a34ae383ce025a570c8e10e0d2b7e04780570f9a23bc3df47d781020a923d8c08f0f621f5a56ec39515b7085c1894ad98412091256bc1cd08112b56180874b062a2b4e55888f895a31ee44474acf86020c52566c6410de12b260e68ac895972b1c2044ac988121d1c563c85711eb23dc47a4ac589ba171245dc90311752b0e42a8ac1920620e255fc007011e1e8c47887ce8f4f001c3d2c7a70f492af64198abb91ba22da55cc2ff0629217e3dd885e911723dc4454ab78122024c1fa4ab5800e11cc3d288e910e5160e24285829567216417f831315631ed44184aaf8e6e1d12556c4dd05f61bba555c0070f621eba554c8f7105d2a9e17786e8954b023c16e8aa38f9a23bc4124aa187460d9c1504a9f83c6075c04b44838906006a54ec2330d4a17f254dc2d7080d) (ReplayFast.packedGroup 6 0x1cf41e986a70eb917ae64885eb085a218264ec69f0c15203e39e872307760c1c20488551582210c57b8b8706522e3c1ae8c990ebe1d74085810f056e080429b8149046e203c3f84c9b81ce32261ba8c8899330f0463d4c9795d6102264ac6a30e3e1d6a649c0cd0209324633185cd0bc90f561ea875e991f2c7c189437987820de2646c69f0edd322e2918a74983727b460d4c8997d60f046414c878a4a14645134c8597d60dd43d94c83963e1022640c85515ee1d8263fc3c907961eb2451c99f114531f6065812a915b26f400c800f002e22b263dc73d18ed31e621485e696d71c845b54c778e3e1a8c3ae4c7582120c9a639c1ab03661512638c3ad0d221d5a510c00f14410d8e04787d310321fc4133814906c531be273810b0191228e00c8017001e228a60dc019002e003c4524bd995de1d7207ac0ff01ea23025e3c0e706292e4632a8b81800e20641334b7b8c52182a58dc149164e046a56cc8a10b1928de29b87a49443006400b88c0943b1c2438789ae94331c8c1944a158d821822506c557038e05aa504c3a301020a6a502ca0b147a249c55f49e785a6199458149b989ba1e0c378499b845e0cb4084894d849e04fa3ebc3a30fad24c63d888a692431b0432f4445888a00f434c82a4920720c400b48f785fe238c18a88f1955220ea477c3eb06e123b60798bc691d710dc266856f095123a614b8293007d0f660ab83d891cf0c0c18287a685e3016c05d415b82b6159458d42e187320b8417888e682b3161c2c488790f561f4455585cf0f5d047e08f815901a1239e59c809702a20db2472c74d0e8a153c2af873310e5238e17f832a89030bfc194415d82ba120246eca3704e209d400780171131236e5fe87a7100e21cc33b821c91a327b413a800f13da09c413a80171149232e1d18b80803724c400d48c992522322463c939118d231648788c4918324d446048ad922a22b2452c91b1149228e48888a2913324845024853924a2262257c93d10a5121e25b8b908847013c2114459809a2b6222bc4b708b1115625b845488a312dc22b441b895e106c22840198032121a007c00f090d005e00b84868037285400d48c9941a006a463ca1d003523164a6801a9183286400d48ad9372006a452c9e70035228e4cd801a9133282400d48539442006a240c4810035108e211801a88ef11dc00d44218842006a428c85310a120ae429882a9037214c40d481390a6204a3f9c8530fe51f2e42987ca8f87214c3e14473914a11ca047c8a5011d001e4528006912f229445147a991a21ea2276c8e909d9224e47488c4910f23a4449480d91d220323f0c8e90fc121a6474886890c323c45bd47a391e21e8a3e3c8f10f8d1f3647787cc90472184411487b91da21ea43bc8f710ed211647b88448fb322b43ec4499915a12623edc8dd0fb502ae46e80aa910b237446d488391ba230232bc9030cad14f6481853c840f240c10340c992060322395c8eb0e551c1e473870690f72394383487791c61c1a32bc8c70cad201646586568fb7232432b453d912e14f23ecc8990a7913b644184ec8fab221c27647d1910a13b224cc87b093111ce43b8472840f201410340c98fb60322055c7d90155023e3ea808e8f9b1f3404747ad8fa2023a003c7ad000d1ea63d4800685ef307417b4bd580862f52438c4b310e12eee20f8bd8971b0e8c5c64b33871e2eea598cb3316612b7e0208ade953b1c9c54e43d987b2306a612c62718492ef63438bbc9723108c5c84b87860e2e1a358c4b30d6108d60228234846f011411b44ed883a13b2357c4b30d5d10d620c84348d5b12cc35646b389661aca2c9c4b10b251636258858c8b1f12c42c74433883210ca02bc04100ad11460238450899312b426444cb895a132a2c8c4b10b210476021811c8237010c08d4c038c5a300a5ccc3eb0ee9111e25d8b9880d310842234049809201a226fc4b509bd138625a84e08257012c095412d809604b2094c04b02512b6615f8ad88d8f12ec3634245809a09122d4c4b90b51112621084488d9312ec36446cb89761b2a2d5c4b90b55169e25c85a688b3108c22c445588461152366c4bb0d99115e211845698170b0c6054af380962bca62dc4b9096a316a636c4d9012d31ae35185cb0bf931a63c38c678b36170a632c4530c112f6e2298bda98c71f8c3e9c7d3011d30562ae8c1498c308fc16547a38f46001a62fc901159d317642288f71209316e2e08a3e98b316143ba484990c221225b4c82d1087240c4214b37816a2cda570c2ed16d11e7e003821d0f3e23bc40348af8b36135c2df47af92062b82171c2f505c6025a2ebc0070bae1ebc42988ae98af09c41b44c5584e6082a629c0ed0f4b052400387a50fdd233e26c85c090e311cc356887111e2233a628c2c9012d20561b3829a8fdb23c43f68815029200141334c4f8a7e1dc2626c74715a60c6a625c04b009a0cda624c59b0ee9311e35f86ec988b0e8c418c27506d107be0f7883098871adc3b74c418d1a17c261fc7850d761ba23ffc08f0f9a23bc3ff4c3d8d1a309261dc6c10edd30561cb80eb182930e6091859d0a1930de25c84b50b8d30d63988746901323c4404486f90de11ca3e9c8d10fa507be0f78be2986715041b54c31810205fa611c6930dd90bde17b8c22889710842254c2f8c561aec3774c2d80ca02ea615c6b70d06)) (q (ReplayFast.packedGroup 6 0x36e633086f09b6f27cc3cb8a769b6b14644d14db3897612e43b64db18cb21b322fec5cb0c2e17f26d7c51913e136ae6d58dad14ae147452a4dad8a4614645324dab92aa256428a89569b53148c4d24da78e1a369638789a09b47334c3b14da1839e10041ad81fb05522afa6cfc1a9025536762cb87709b3700cc2254cff86ea33fa2d5c5ab0b81366629189ee9b2f14944ce4d9581d6037c4aa4d93872e0e244fe4d918e622fca6c7caa911ea0c4c37f874a9b1b1e44584468f94961a3c3408a208c2318cc22986109b170b04162820a9b1303342a24d878e66199c3a24d858e02178a661c5cd1985360e21284fc9b032f745a54d7f894e17226a8c54f1aa135f610b8679175635e637f874490c72ff443184329ad70abc15585fc93bf04cc4ef4d698426086c47387a301b60c526b3c3130e06179a6b2c2130f4d358e10b82dc93c307844f04ce18d6a3192641c6b50c1531461778bbe93c3075404b49d589ae1bba4cbcc2f045a2e6a48bc59b0f061db2116c6bb0eda06cc3b741358c861bba099c22d068a26cc38489e113aa245c3918351069627444cb8d01078e0bfc0998d111ac904ce099813519060c5260bc2ff0625245e4f189171ac5279e41b8d4493b720ec56088f510aa1024412c3c3078a1ec43e6882513b615242aa8d4110f20b744eec7330cd61d124edc7cd104a1d1c3a687330e6a279c581867b05b9245e1168d6b122e35924ecc1cd0819245e1fe877f045a0d144e989170a3227744eb49d5845a0d144d9870913c2274c48b89d906a2274469589db1ace275c38689d50696265c17f8bc7156221645d289e30efe27762cd87710eda143c55b81af18a1276e6b5822c93b31c244f089d91a56358a4ecc9d90e16276a4eccd6713ae35e44ec8d65045a0d2c4cb834513660bfc5e38ab111f220b4560870913c20d444e889dd19c2143c0848d69036e10042e1832b0a8e305a4eec70913c21e543bf89dd13c635ee33687629af33594291822c907320e43b14d7785fe1c8c3988113168a23dc41d883d01be23d448387630e8e2ffc3ae852f0926192c2b04d75878e2bae5ff8aeb15ad35ce3e788ff0f4635c641b8d6f84260c4a6b6c2d913cf19cc4f34d6b93b2148c6b24d69845a0d144d9870913c20d441a589d1132e340417f8bef01ce35926b3c22d0a32359638689d49ac70d444e84d618212357e22685109abb20fc3004d5b8eba2bbc1974d59920a22cc2f14d5781b203943d14d558a962c0a5ecc7230c1e1824117869f17b212026a9c5491aa31cd43a34d4f8aaa3536339874c9a971d1c3a284930a9221ca5e9c731107620f447a89070e8e16c45ff4bd18dba2f445e988df0a921554399885f1a93101c2068d050786073c5814ae995d20c6a6a3c31b0626038c4734d458f9e1eb43d188e701ae0c525e8cbd10e99350e1e483cb160534fe3328d3e9a830b4c4f38b031a7f1ccc3a24d3d85b20b4c08887dc9a771a9c3508b029a7318c43084d378cda18745e94bcf8c2e1c7c3518bce98d7185c6354d3595520c6a699c763078e2b2a698c5510e9934be1c784069a5b090c19b4d2b86963402694c5110a1606c4065812898432bdc6104107820e2b5a693cc770df617ea692c7cd0f8a01e268fc7391a3d348e1e482d30815348621588e69a3f1cec5814d1d8212143268dc7010bd1346615987dc9a2f1bc437382bd0d9934560e385b89a27071c075840d020f2c7c18a41038206002c0834d1181ce23da687c217063534363d7882c95f712842f8422d86a6251a111c223045a120a3a4c74915f61b6a685c37106d20e6c0af4d0990f623e2683cac3090134161e28d03837e1022680c38b06f6265a67fc409163e32c215fc2c5058e1dba104c2bf041133f610d831699f733dc62b88c699ef05541b5427b8e4603ac67b4209841209ea5d0c2fb174133e62928a3099ef0e241e388f699eb0bfc1e3832a99e70f143e747c782d605c40cb807b0f8e1f3a678c52314f533be26b846c907f220c41f4ced8ade13442e44c6d8b8617242cf8c6c99d715942cb85c284f309e41054ce986120c2c3d14c2385ea13546114ce78b36142a672c78307d6310a57fcaff0e99338e3b18afb0db133862c28af70a32275c2cd89e30e620f1c391875e99bf1a7c2fd4cdd957623ec3a24cdb8e8a2bec36b4cd995a60c4a66bc795162133561ae80c519a70d6c1ae864f029233463f98878999f1dfc6334ac9824a2bf2328c6510f5d06e60a181b902d50f3e2a88ac8879b0f3c1e687ac997b28f465e448b891621ca666c58517fd33261df8cc908110c3618684e710ed332e39b838515c933260c6835c998f17342f1489b860e043c44d4cc58d6e1db2661c8730b9e1e9a660cb1d0f9d32fe1bd8381133123361e8875c8cfb19f423988cc997b249c5058b02950307242064875950229cc3c18a868ac321d42b04195832a0d7265dc5590ce61d0a43ecbb512250b2e43e84c884d709ac1654cb99482283c4958b02996f07243d64cb5837a1022648c65504cd226e1e7832a8bd732442f5866f10c1158e44d85629967293c00c800f002e231a00dc6910d2e291c00c800f002e006a658c301178d32be1dc876e995b239c4394cab838e1022654c7a31015329e0de83bf081132960738bea994706440c9875e994312cc258875a883b107420f87ae87ab1cf42c583d4993f) (ReplayFast.packedGroup 6 0xd4c4a94b899712179273ece7d137939fe3848a4a9cfb0d145254e7b8eb20fe240fc81f050d39e63858a4a9cef0d2c4cf4e75930a27b41c78c1d059a0d144de8e6b1ce72e9456387629ce339c431c82f9183939c63cb8a4a9cdf0c5406984fc9cdb0d144de4e6b9b66294a734c3511495399e1a283530f2a1df44de8953147e294c0e68d329ccb12c43148a4a9cc70d444f64e61870e0bfc72fcdf3042e2e2272ec38f0aa22bfa72dc38f1a5e2b1c5a54e5994ba257c2918a769caf2c7c55c432f865e1be41934bb390662ac455d88f9176534b62a58cb882570054696813d02553956482875c9ca71c844d14ae191f21c0c45a85e485330e8c138829915c205441b74e518e061bd41944e4f95822bdc67a8e4d981a1d7a725c2bd0d91315e073896085971e84165429987460a6462b4ae180262b846044e4985420a6c330820d0bc9391e5418a8f0cda2a525b6c5710b812dae3988b6a88172db42054d8b85fe2d125b6c1cd080e2d6c4a1429984e2004c5b683a3010e020400c8b3916e60dbc0d588cb07f2362c16482990cbd0b8615d82e107f135e66bc83149c8b037c0e0882e9c87263c3bf89929c8324ec3bf89269c7f27fc3bf89f29c7b2a5c53c8783151d38ee1e88a189c732aa447a8e37970a0c5271ac0e911cd2db61d1815716d938ce24d84fc9c631bbc24f86e89c5f08544734e2d842e0c6c6e1cab11b8538ae0ab81849c530be420b4e2785860db2712c0850549388e29189c29c4309543744e1f86a2272a70ec26d0535386e0ab836a8cb7196c1b44e198b36309a70bc7e30239385654383c71389351e1c58d469c2719dc708c5550e9933fe3988d870ec61d1c33b8c6f8a922c0a3ffc7ff03a12e6e1dc8770835319040d44293801604a20d4c34506a206a43868a61143a33fc4fe89cd021224e4527835312c62bcc5cd83731b260dd41c3897913be26441b5836f05de06bc16086f10dde384c094809705260a5c35d80cb02fe1164059825a9737039c637882d158233d42918a9914f62dbc48b83b90d7634443938a8a83531c345308a1d19fe042449c8a4f035226441a98351068a258c4fe89cd01ce0e1c637882d158233d42918a9914f6166c5cd8ce683530bbc3868a61143a33fc0848939149e38442858b9b1532384c0d481af024e048c4e689630e46039c1a889fd04f6380c4bc89df07460daa67ac72319e92e6e3b8876d035e1aec35f8b9b08a138463868a1d19fe38542d08e111c1e135437486b7196538560d88a611c272a64084835306a20d144b18af313fa273407383c70e46380c68889df06e638261b58e0906dd33fe70a870d14c20d4c4b18cff09ae33c2708c939149e16942d080971c1e1afc3744cff9c2a18fc57e835113fa1c345308a1d06a6258c2878939149e33fc4c883871c222e842ce85a51c2629ea708ce150e1a29843858a850c7e2874288844d15fa2a2c1a9896301ce0d144e682ff0a1e33fc4c88217062e2ac442c8833157620d43db882d11760d444fe83870e4e172c5268a1b0de21bbc33086590d3a1a7c2f484a709461814218846d046208cc028852314f6166c66b8a99036e0f1c09d840505aa2f5267fc345139a0d444fe82ef0de21bbc3418e0f0a8616542d08a7b15321b340e683c71c220b2467f837306d6277a70aca310e1a29841a9852512c532761178c9c9c272a64708c35306a20d144b189fd139a039c17f83c7020d383e3498683196537a60ab81869a8309d434186b50cbd31be55c8345139918360ab854482b310740ac429181260a42147c783051d1116221844481b30364637404d809a013c30644b1896e12ec306415989620562412c2d91a810ffe1ff88248523013c148428f809e0a3a689c3891a25111601b84449a7710646f444b3896634ea636cc3718d9218e20c886299f70e8c67d4c518d263142637c30b18dd28361c88a0c978b18645e24dc18f0a37026dbc62917f133866e28db698e318ac670401b8d0e006a510c79118e119365258a20823f03cc08f4487809e121a22bc04f08ad114602784508baf19342eb4e0d880e10341de81cf0f5912a6529800f0951382e5a288410e0d382616083f89c0f09b41b44e0584ea0dba701c375077623da3dec7bd09013806569874c8bcf15942b780188b1f10ac10d85e68b07229c2c744a994a6006400b84ae85231b1c22884d90b8e16fc0f18582851f1aec26e84510b8e16fc05a82f682ef172c30c85e4807b0ed43438756806301fc005803d00620a44147829306d602ec254817702bd342e1b881a91a1537fe05380a50db537f62938a2e9bf704044604df98a3a29b26fbc1250a1d115602784549beb0ebc2bd87569be7085c3388dba9be319b438589c49bdf08ec3054de59bca289263cc6190b9631e26f6c3a302aa061a6f5cd871a9537a6213842b15692f2e3388217179636ea6f3ca310a4a29826f2c52714ad378e37987449bc314844aa4ddf8a4a295a6eecd9f11dd33763368cdd1b79376e17687d69bb30e041c1897c9baf083c3d34dd58cea1d8a6cfc0cf1b3d1aae38f83c90d561d726e9c44b09461bc26e7c6171b9d374628c8a6e9b9f19b46714dcd871e2d2a6e5c4a3089537264f782d7130d371e29189f2907319b441c8dbc9b8b1e543cc89f898f70f4463d4dc391f22d2a6e0c3e31b7f1afc3b74dbd8cda36ee2e586170bc9))) (q (q (ReplayFast.packedGroup 6 0x240e00d89029547006c55140198036006259bc01b166d0fce00d83f296e7006c5b94b6180362d82171c01b05c50bf600d82fc971b006c5c64ae380362b8a5abc01b16ad232e00d88ca9673006c59c40978036025a54fc01b153d32fe4ef8375197e27f2640cc5b071632026c1c9b50e4e27da640c9b50e5227c262dc9cd0e5229ba61bcb5913fa0e544c14bf18202110c27e4b2797e22a621fbcd830bd1012610988da805b2c9c38f8a890e4229b439189cb170628bc292801b164e1c8c4e5833f13f636cc54a838b186e1c7c544872114da2e0c51782410eb204bc37c8a5f0e2e2a0c64089df1c6a0c545cb8add01a6037c106898f12ee15c427e842518b62a3c3168c0305de2e7c019825b009e1124024802d153e11e4048818107ee1fa419b4e35964e1c8c4e5833f13f6297c64089df07821c5c5418db3152a0e2c61b85ad142e292437986f9105a2ac4421885911f20d741bc8475186a361c2998df18cee1582640c01b164e1c5c5418c370e46272c19f89fb1b662a541c5871f15121be4640831515ba034c06f898f12ee301c2b883a31d0a2dd44608009010a2a7c0c44c818e2e2a0c54a838b0e46272c38f8a8904821c84536882d15622bdc47c8475186a2d2c7238547131e18b41778c070c161a7c01988c1024a3202019c22704b600cc01784fc9b672c9c39189cb0e3e2a243908a6d1aeb2e0c69cca2f0e2632662928a5e991f149c53c4c818a1e0cdc2c283b90ec130de593872313961c84536871f186e2a2262dca83152a1bd43678e470c3a22dc23a4c3794f230462938b83145d2fee5118b83848218cc229860e966b148c53c4b2780361c84391871f0de61be43868345122a271c4e089bf164e0d444da8709139a0e2c60a8bc712d62ac447c8c3508ea151c6f889c90f2a300c54f85c90b8613745c14b278e461c341a28e23137d2a6e2928a2c94a72b4c23a4a4f98220c4a525c5690c1929160628149164e0472521c8f908e928fe220842083531e540d44a3b83522a42511c525145d280637c89d3991e10324deca8914da28bc3128a82933f29844bc85790ad632ca4a9c70d14c116c61e085b0923b148c52f46358716188e3898a948b630dd4204401b9496006c3848a4e89772f1459a86d68973203463f44b5870e2a6a258c1cf09570b64206401b9496006c731447f8226344200dca4b08fe0d2c00d447f871639da00dc4b5148a006c25889bc8037267c00d847f13a61cdc25c8a430cda1d1447f883710be23cc42183011402247425583bb17722ae460b8cc906ba0b6416980290426030455f44b9896a29143118a4a896b12d473c8a42896f14cc6b644b59496006c23f89d30e6e19b43a288ff10be16c425c84bb096a28fc3bf8773186e0ee45d344b5933e006c23f89d30e6e19b43a288f310860c0447f885f199223ec442883719ba084c10d8617140224742558b93096a254c4ec82d31a8912d600d861708fe274c39b866d0e8a172c47c88b50bc6109425b84b509722fec511850b0a3628ea2d8c47f13a6267c00d8a53078232642d88c9688ff267c23f8a530c6a0f1c73e4b998a9235b231ac99f08fe294c398801b0c6a325c63b8a45096226f43918d330f7a19b41178c5b148512c62588a4a8c6b267c23f85b08963090431884b08b6318d44de8a530e62006c5cc866d0b62290c61a88f315ee31dc522824118b7189c2584b998e62006c25b84bb08ea23cc57b8c77148a090469c8a4a8b63151c0db8a530036280448e84ab0ce6316c0df81cf0b6215246b684b31902101a31ac1b714a61cc431a8b990e8e151c62d4b998e461cc400d88f311fe2b0457b885f106e12043ae8ba5182e2ae415b82d91ae918d60e6895306a6292a23fc4bb09722e6431a847f149535d60148a01123a12ac20488e3090202fc0c78a4783f22afa23fc7591cd611fc3bf8409147e07347404635937a006c42a885715822aa447a8c17157236cc52387271bc6292c522866d0c69291e23f8029003634fc500891d0956238c24080bf03f21e9c525877f147e352c39a8d4f10e503fe07f89ed810a061a4c2c26706c11e5e339855f0e991e2633a87448e5f38d418d46358c46290a2e7c5cf040d188e3118e6680371e5c00d8a47096a12ec525872f0dd60b343be8a530f12293c73489ed0c6a290c1a282ef137a26141e38e5a8f2f292c00d8a47096a12ec32086e68c6b291c52584bb096a006c31a86e70f2e27b43c48a4f0dd60bbc4c2838f1cce29143be8a530e3e1e5451f84b70972142c51d8589068a0d4c4de8d7512a511fe25c84bb08fd3a1e2bb83a70ead32ae1c48caa84a3094419b4e8582aa33dc19980d09cff16343ad4e6d839e1ec2732c2271c4938ee1138035054930761838e3a88fb0fd43ba447587161d8a00dc661148e11f423a868d0036383c5218a4b1cee292c1778641183a1e5c4f6877d14a60e2c3b188f3158239941178a191cd939961778641183a1df4529879713da1e5451f8e65148a0d144de873107161d8c4798af70d561c7c2e588ff106e217c56088f9140224742558e7305fe28646998c171a0a33d443d8231014a086c0638abe9ceb02fc1964e7185aa2c0a733c4b70976182250cc2ff078e286223aca471cfe11d223fc3b90ee911d6527898508fe11d434e8e7113da0e3c3308a4b1cce18e473a4e8390c20b3c16a87ce9d03) (ReplayFast.packedGroup 6 0x32fe5368713191b146452f4c758a3e28ba4f1c0f71bf52786343864c807b00144f189e11b060e2c01e8e7693c300b402689e1152d278e02689e313f60e2c54a49e393c6001401ec02d009a2a5c3bd89fb13960e241c383750e5225dc4c789df14da15dc01e8e870b361a5c306864c93c7013401689e313c22c9a61fc30f197d27864fd838b13c1278e002804d005a1cfc4f189e193c227ea4f1c3730b5a24f44ff8389070e0dd44bd8e3f1326278c60388cb03c60bb4040818502ae0554257822705e22ef426984a8982327bc1c58a60800b00140268a45923a29e24f0ca95126a0dcc1c4838706ea25dc4c789df07d620c414c88cb19ee0dac17688c102ae089c32686970fad26161dc8c74905715b42bd864c90531a5c326426195ba19e40fa4005809a001413082dd95121c9c16e472594da1c945444261905200146f2804d0dea1bcc37c8a49126629e43898a951056272c4368717150626143c282f90c5a1aec61f8e310ede1db4632860b0cc20ee41ef85a1145e08bc4ef864d0c921a0c4c7821715ba20b44198ab11582210c55d88f9064e0d6c2f4874b021609842a48d3a930b013438b8a830e262a54436882b139624d437c8e471bc623fc41b8ab915ba037c4c7897705d60eac6fe84530c6631942858c190ece1dac4f0841690db24d41b9839707020e544bb89df131e0f7c6038cf705d623040808227010a0a6c13a826d13c236cc0c4482b809a3042414c0050bff013419aca6d0e520b7619f89ca84d7152446d411d87d60cda002cde5009a27ec53c8e631cde2a2439385ff1bfa1b3c02689cb1cce13fc1c581cd126a24cc50b8a490de61be438b86431506001406980e301be035c4bb811d15620c4c56e820d0426263c00387a705de20a46f588ff10be276420483b9055a0b7404c833517ce0494093809700c2230411e86bf04d50cd612d823d066a025c0a7c5a50a1d04760e686f310b223e44ec84090e8a1d1c6f58d8707720ab424986790a8e15243d3887909fa07dc415843f08420b7409280d101320cdc0a7823d012d00161c581cd005a1bcc37c8315105a20d455888430f6e216447c89d908121d143a382e51bd6361c15684930cf215243f08879103620ac42882dd0112028c1eb813b023a291400289848bff01347378a891bca27ec53c8e6307161cfc3ce8e8101c6035c6fe804d151e1c9c73384ff07161cfc0e68933142e1bd4379845b0e2e2a0c723861719ba3a241098baf11e623fc0038aab05a622ec42f881110da102411a841b077232342ff4e81809a1cfc37986f9062a2ac447c8e7d8e8a1c5c7234e6f9bca013453c8e671cde18b435d852718ca28ba6b8cd7111fd39be6f2804d13f629e47318e67151e37f4735c38b0df21c5c22986330a162a0c50a85a11d12193447f843717be20dc7374e67809a37e2731c04d0c4538d610b82d71401379e1d3836a9bcb01340168a969bbf15bc2f3800f002e108c2854dc788a6339a6dcc00f002e006442948c9802e003c00c88c89b6715ac2bc864c990323045f8c57917e1316e35d891697e72ecc1894bc189a2193253aca8908a21c94515cce714d9265e2b985670c991cb635d862b0dcd01361a8804c888f1494519404d809a111c228870d17821cb46738a2b0a4a39f2396cddf088f013438686f30df219145f98c5b17823204396877d068a39ac6c1852307162f1c55888f914ea135c48b8b6f0b3616fc2e38547034a111c6dc874a8e5b2fcc5e08c5b009a1c3438489970efe339c5b7859b0e59265e640870d132e34b66e389ee932f0134386870b025e1be41c58e59068a39ac4cb8e349903013438483451ced2f06026802d151a1c9c5e04bf3809a0d145f94c5b8096013c2884a9b87e61dc43b785a514531afc04b472d8a1e1db40d782c90522025a026c3510c620134386870b025e0d1462d824f0e5a1aec48b8a290a463a02396c12f0e161c340268631068a093c62d8c190e5a32046ef8b6f19ce166c1dc804f0a1e1db40d7869f012e02646d98de70e1a1c2c37c8de5178e2ac442c88f915361bcc7448409080e32ec3a38d3f037a0b4c6964de58de6296452e8a250cda3a2430e8cdb11fe12f442f8ba70b8d377e51485231bc928a63868ddf145137963868de49bcf1c343848de6990304bc385870d009a18c41a2824f19020e2c6d9c9ef0a4a27a2640c70b0e1204bc386804d0c620d146f3824f88a62bf4307850b036204a4127800b1661316e318804d0e1a1c2c384802d0df22a645438a63164e148c5e38a7d156223e42928e8914662a4c22984d70c1e3006127846a932f2f1c5698e88809b18c4396870d0e161c2401686f9068a0d446408c5b1cc62fd460c8e85178e2ac447c85251cce3a246d986bb1802013412589969d131bcc3f54c6d953e31b2742ca550e5226fa71fca7d0aee25ea3c0c7811c7d3a062938a248f031e643c08a7c98b30ee462c4a7594ea1c9c4e14e7d94b61c9452a4e798d76182a73bca8b0e4e2732735c9bf0e4e296a734c76d05220fca71aca7f0e4e27125f9cbf31c6928ae5158725144d399e4dd8729144d398e4e2872914cd2fce3938bf29c6b271c3948a689b6727243948a6a97e71c944e042e58de62fca00dc01b05c90b8600d82e08bcf006c2f3429980360a624cbc01b132d278600d89e09743006c5d0400f8036003a00bc01b002d)) (q (ReplayFast.packedGroup 6 0x1a4c34187450c9a23cc2d08ac10a1e26143ba424d87720c9a124c2dd00fa2a0c02689cb13f624cc52482530ef22a3c124898f070e21b2124c2dd0e26297c1298779151e1d3c3a9804d13961ca45368727151227ec00289611266292413e8c6f0dee25dc31285110a1629d409087670c2608ec12682491c4a2302637c2dd0e26297c129874f0ea601344e5872914da1c9c54489fb000a25841c4837512ee277c14c8bf50c4a14442858a75024216843b388c10c9a184c1268227177d189616e804d13961ca453687270c4a2a22130c261131d21b637a86f9042e19c471a82d7062606fc0e781c710662ac44108abb10b20a342f48dfd10d91bde37b86f9038e344c075855305b20b4c18a883515621fec568885902e213ec2048491004e1f1a403c6970d0e19342d0850b0c4b114c51f45ed97ea20aa03ec2dd009a272c3948a6d000a2584129862514f2386403e822b0442230203ec00505ba258449a804d13961c9c54482530c4e30643948a6d0c4a29e42cd850f0246025c03180990a1638643ac8e3d0de61c4454a86f913f61c5c52f8c1512ee0e2c4998a17149231bc60b83150052034c06e807d0bda11f44c78675041e1d143d188ff10be37f467984b488fb0bb412d87d70c0e11f203ec0990e4e2a2431385d91266285c5248d3b00fa23fc460885f03ee08ec6fe87a317fa096c3e78807059a0f14697821c98df026438b8a5f0e4e2a244998a1714921bcc37c882d1562210c42c88f91bfa34ec3a28747197634fc2f686750a96263c58182ed19921f5c4ef462585ba1c5c52f8935000a258402689cb0e4e2a243948a6d0c4a28fe2908a2e8c4b189c22980670c4a2bf4234823b024228fa634c6950d0a193216ec04d000a0b741a989450e4e257216ec00505ba2c544a442dd809a094c634870b06a637946d08c6f000a1bd44ad894f0e12258c38689550a4210a44ac859b0eda1aec4af8e890cda0b72731c017118937966d0877f06a637926fec3c305a6101a6f2c00512b2253c2908dc78e1a25526d0cc6f0c620d4c385870d049d31be0028353128a1ca44ab4c69800a0e2c6344a7594ea1822634c70917330d4c4b14a778efa1dfc53b4a018de61be41898a011562216447c8d050e8a2e643a34bf584ea2482500c6f30df20c4c5008ab1037e073c42c88f9080e1d143a38d3f078619cc6374b5b800e234a53ac7670a15275607c80f1118122de28a8a5e90db12440138d248e4b15442ffc71714bd10de2b7864c8487090c307407d845601f401f4335837e3682129c04d04a62a5c39189ca84a700141a9825285bb187445b428f97ea1c8c39089c084a725943918944809b00141a2803d86862582016cb5b1291001601e804d05ba00f4002802d009a2a5c1298a5f066a371c5114253807a0014016804d152e1e1c49a812f0df217fc389859b152a142c4368453145e1c5c19f828f12ee037c18a82530c5a1aec5568b610ee5094e5418a95151e391c30e8252851f07942b88c6884a7166c28786f50de620cc5588abb11f2178c3a584250a8e13f463480cb03b604a201ec005005a013421b8a970e4a166c01e85ad0de61be41298a831bfa2a541478a5f178e2ac447c85251d1228bc5478e3d0c86135c2df85470e96198433c86f105de263a147c9d51bfa094c026843715121c9c4e58935000a00b454b87250b3600f453a850b0a1e398c09387830d7e190c26b8097051e15942df49d5809a37f454a8253150610dc5448727139624d4002802d152e1c942cd803d0b5a1be44ea8a5f178e2ac447c85251d1228bc5478e3d0c8637924eacdfd04a6013421b8a890e4e272c49a8005005a2a5c392859b007a29d428781271cc61e0c5d0864313a9398e0268a951506001437a86f9151e391c30b8e8911fe23e441b88b5062a178c06980df084a2f944bb4dfd809a094c541843715121c9c4e589fb126a24cc50b8a49000a00b454b87250b3600f437b86f30df21dec3898b6f14be0ee41f583f107e6039c5e389df013220b441a8ab110861fec568885906ba0d6c2928a2f09b2171c2df81b7153e151c2b98567080a25dc27d864d055206e40a3842d0c922c0a129c04d086e00140168a970e4a166c01e85ad0df21c4454a871714be039c5e3883515622b4447c8dfd151e38f41298a229c7f367432642538c721bdc37984d70b7e151c27d874b084a19842f88cef04a61bc26fec6f9007a013421b89fb0e222a5438b8a5f178e2ac447c8859105a210c0738a890e4e272c49a8933142e29243798cbb182a378c3a389770cc219d42a5898f1bfa08a44ef8ddb119537f637986f91992378c69f8d6d190a101c0e483bd160537963b98aad07e534ee6f186610cea30944c74bfb8ef61db221bc04d086e0c3c0978354890f184c243860a886f379469d803d009a10dc52f804d17f60134395c51914d910de0268a951266285c18f85f3000a00b421b8a2f1bfa13fc3958717150638fc62d8a8e9c7f1bd437c861d1d1223fc47c8837116a0c54189858f01ae084c5554dfd809a2a5421b8dfb945e35d628f8a6c886f0014026802d0df210dc18a8ab111f235d47448db38e2e2a0a21bc633126a090406980df12ee2e7c5f28c190c1610dc2308a9f0d8219342cb8b6c9aeb18cc49a85ad151e38f435d84d7045a2ab45a380969a7701346ba8d3a9b07288c52f4d3b809a) (ReplayFast.packedGroup 6 0x33d41ae83d50ebe031429b8b1a8b1724cc50b8a49078e0e1c2c5882d10aa2ae468280dd157d162e1c385211266285c52483c7025e2b0457b8cf50b162a0c10b8c17106a2ac45688859080e102468289ed05aa0b3c2d980dd09ce1d7c27d842d1a3d162e5608a19045e33d40848af7070e28bc03389351266285c52483c7025e176431e89bd1cde08c460b8ab9041a085406980dd04b61e8c09f87df03a6046c5d0858b151e1a8c3b049ed880e341416a82cf18c6046a415c0ed19f90b961da8067053238644608227010a2ef441589ed02ae03e4172803e9bb7071c6ed4e77844e096a55fc387105a215455c8c17080e03b410782d5059e2afa737c933070e0f1c4168ab11582216467a8a191a0a101c1178233059a0b543d6825b0fc208ac110811b017a2302404c3a7101139b61a98e6b8686272a70ec2df1c39399e29f8c269c9b2b0457b8e4d11c5398e50d8731083938ce1b48e3306dd393e1e38e4e9caf071c1c88408981b2b0457b832b181a2ffa4c8c1c70aae33524c0c99106f6260272ac4410be1394e41d8c1311c538d627184e7023538ce0d5815e9c4b1cf460e8aef0ebd38661d380f102aa33dc1b7827504da30c40bf8183010e15b400b4de582aa381400b4ddf810a2ef268ec44d1a39376e52f89ad1b430e240758d3b9cae1022680caf71582114c2898109065e0cac11786ff0eba1a7c30949ed81f227b262cc0f118b133561c88cd499e703ac55c4ceb837e39b266acacb186933060218045065d31be01b844898b304842694c31834a0fe2404c1571011029e05387fe98330a6426988c097f70a64460421d810a06240bf803f0a8208725fcc02903f203ba4a6c73712992fd647a8be297bb1a7c2434b318c862cc207ec0fd11812536180894c97131bfc37d8b8896b338e44824b3189b611aa553c8b714d924860a8892094eb10fc01f4a3f8b66102250ac2ed012d28062048407014a0b3c3ff49858ba21aa443b8e54929b34345cb492183a605fa436c01102aa30c404b48098ada060a403c8430f5e0d741b085cd077a33041334753817e03ba0a5c227113103260a580c88e9f06ec0e287ac8e5f0f2c68147258e5e0c4a37ccb59135e0e3c4be46f79a0230fc4d74195832a33520d6c1ad034e05fa312c0051ca626c2269c15501a10b7600780191cc509861b4836b04da054404b425389b630ba05cc51514d901365ee8744800b02e40268005049325841fe8b14843b12842be40b986a2013203eca990e4229ba026c07d05ba01344e5872914da1c9c544800512c224d412986f30df202e453c859b043a2a543b6850f0d821b140918ae3012e171c63384d30c9a15a46758977182a297a10ec59b126a2fec36086c515c6265c63340b985ba01344e5872914da1c9c54482530de61be412480b9152a087454786f71506098416e8a830c4a094c02689cb0e4e2a2435d807d0de91bde35d86210e2e319451f8a5e8deb18b4553462584a60b7402689cb0e5229b403e872715121aec12686f30df219843a288ff106e2b7423ec98f0d261a0c32643278d1619fc326424d8b421db210ec2dd13f602e454a824900fa01344e5872914da1c9c5448933142e2924129830f0de61be43678a01043a2a0c723871d1d12086c1098e6b11e623fc5178ac110be20dc30e84c3096237f4682831519b61f3c3d6869f0f4620343b780bf046e093210ec2dd13f609244998a49142e02e454a804d13962804106807d0e5229b43938a89000a24d412986f30df21c9438b874714be23cc47f8c151582217c41b8977096237f468283150f9e1eb401480dd0fc21e8c08d820f03f2189c60c898f064e08745cd83bb0b4a277c6ed8096843b0b744fd80b9152a01344e582490de61ca453687250e8e23fc42f8dfd1266292468284b10f9e202450b8a010df220dc18a802911e62b042ec807d04a609f463485a11736143c084821d03f20c9a05cc07d05ba01344e5872914da1c9c544893504a611f454786bb045a1db42d0868f0c4a182c37386e9057e02e404b462585ba01344e587270c5a2a2223ec2dd0e26297c3888a83049201f402689cb0e5229b43938a8913f624cc524825310da263c37b847d100e25dc1da882b0ead17b6415897688fb1b04343892117ea1dbc3b6826f03660fd2124c07d05ba01344e5872914da1c9c54489fb04a60dcc1c58389070e0dd431a8a9512ee263c4ef8a5f100e17b43ab407d85ba01f4541804d13961ca45368727151227ec4998a1704a61d6418786f50df2092453c8e3d0b361dec3c18a951c8e0e2c74488f311fe23e4560885f106e22d46fe8c17062a086c10980d308fa28bc30e85e30e3a109428784fd021215c42b28ddf12ee1b0406d8775000e0ee44088237064d11f616e804d13961c9c544863305ba094c1248a790ef62a543ac8e3d00fa01344e5872914da1c9c54489fb000a258422980671cd62f6c5d48a1516620b9621d864c84930b7403e8a83009a272c3948a6d0e4e2a244fd800512c2094c18786f30df216b41248a950f3a1c741c586bb0c5a300c5fc8c650c1609844e58727151208bc31686bb0b5a1ca453689fb05de189437584bd05ca25dc123847c85cb071c172855711fe23f442f88ab081231642dc447d81f611f426f85791c6511f6048806303ba11f4284894c8c4b1c9c54486bb0e5229b437986f90cc2)))) (q (q (q (ReplayFast.packedGroup 6 0x351465b84aa8c6b217c41b840708120b6416986348973185c351866d0e621d8c41c8dcf19b623cc16c82d3095a22ec57b8c6b0eba01140fc83c7097108d640682349d5314645354ea78ae61a5c3ab41a9835229ba752c1c915493a8e726882c80b3016405d4bd9878e2f62197c113078e1cc472d8dcd1a4e0b5447987ad158220345a2832f061208da577c50b0a2216140848bff15de2e1a750c56905ed335e2048e9f036e15a466b4e9f89ae18fc3ca840708120b340db82f719ad385e1b3817e9a87064c3ff4cb7837a32da671c35b040208da626c419083e178a498ca9f03091d2639888f311fe2bdc42f875d17fe101c20486a703260b643ff44c182aa3a740c142659976152c16981bd04c9000639883c90796000416c8c7f0f62229c2378d6d08ea23cc57b85190b1a3252132cd6d05b21f3c58e82d7104a218447988ff0ba2195c41b826506062f1a237c0e70a963a7c626400187960f2407386a30e62000423785590ce638e43a48519120a13044988c9480030f2c1e48e2b01ce338c0e4840d10ae216447a8cad1c721f9c69f80010042152c3d585191c2e04ea671c3cb079238ac351873118fe1ec44408e9f1a86199469f8ce311f6186c44284c90db53a7e073854b0e8e23fc47c8837111a2f1c5be802b11cd35563988cbb078e2e946fe84090e8e34fc16c81bd1aa93a762b485751bc932b647a8d3f195933560e08cd4958f2b1c5724e9b8aea062225cc4b904693a6637786f10d021b3274bc09f15493a565c1872a9b0b361427d4e939b9a19e447c88b517893a465448e8f8c323a363888a829d17145c5364b198c862c62744c74511f222d45e28a829d070e3c6ea4ae587222b92740c55910c139c62a587469b9f1a8c6e7403b8a2e28ba017c02f007633ba737c53909ce053251fca3f14f21d641fe84ef005a28fc1a589a49c4b07243e74c9d95822bdc60e8c9d0eb90d8e32a853706c5356e18389de80d300dc0344d2d931e03d44bb4a3f8eb20ff42778a3e9a4f0aac1578d5a8c0f181c3754b538e62215442b8af711ea1d743a1869f16a503d614c80f4926324c42c64a3f8a4628fa587c01f1a49291620f84190bd2283a306c56d0c1928fe0168a3f01722c3a51fc0b912c100b605c802d1a5a25222c3c9dd1ce100b60168a4517ba02e44aa8a57182229847128731146a280c48f8ad715d6215442b858715ee2aa447a875d08ea30d4325849310f221cc6a38a3f1cde083c10a8d27155539be439867d0426086c46d8d2791ce035c0834a3f8cda270e3858a58805b2f74522802d147e29ec4e18d269c5f23d44ee8cac8d530e2c398885510ae2bdc47a8e390eba11d42a585590d5219f410d8cac9a4f0e2c0738d2707161cc44168ab115ee216447c875d0812101c23a8c35055e07240de84930c96152c65e4cd58aba335262cc8cb05ea1f5a51fca4517ba148c016c0b912b2258c0168c590aa228fa656caa91c720c542a58cac9c570e2c39880e7175a20bc55881c911f230d465d8d3f1aa938961e38ddb868a26fa6e1cca507822ac442c84b493870f1c4e14d69978e38bc5d64d279572270e1a289c299ff1a1c13a829c992f15b47154c6385562a9262cc3c717f30d144a24bdd8e1229125e9c24115e9291605c8a4512c12eee3f7814c974f05b406d814c96d734145b540b981722f325b5ce831a912c3656e86791c01291e01488e3017e291a55fcb3b182d291e2038409090202941558a468bef19e469945038e620f1c5608af70bee238c2818bfe940331745c74985878e2b0457b8a190eba08bc5ee47d58e620bfc60a838b078e26142fb882d10aa23cc60b8ab90faa11d461a802901ba152c2ac88db177607e43838841143117de17f83c715822bdc3d785f7143113e641688f3157213e461a49ed878e2b0457b8b0d14311f561e384091402063c6518aef19e91cbe1c48407081237f4052863583760b922dbc6a311762bdc69340b986a602e453c45b39b862b7205cc353017227ea1eacaab0fa902e61a483530b6602e41a185b7135a13bc09789cb078e285c4998a950c6a29b44c88b6b121620dc42083d5182d16de4d680b9068616cc4e583c705fe18d454a8c0d1266285c52483c710aa23cc5d2872f08121c5c0e78bd3150628641558cfe87ab286467a83d5157116ce38980b887ab02fc5fc42e58f9e1eb46b48724843b083c3d140b9868602e410e89bf13de2984172838b06922682172c731078e27b43a385af0b6e325c5ff421d86a6087405c834313f62c5c097830f0a2a272c54a83c70aa20b942d98abf07aa0e8c4c7421d86a6087258dc2cd080d16ce0e38da0843b02e41a189fb13960f1c10e81c71b422c5a10ec9cb078e04bc28a8521152a25dc5368a2f0aa2019c55f898f162e0bfc1c583d5149e30d42d9820d043a23fa55fc3c7071e28fe61a89ed91e623fc57b885f147e2ffa10ec0f9043a217c5d347df85fe30521eacc3f152a1cc42a8874713be0f5447945b398b22fea05cc3530171162e43c8021155502e652f89fb069202e2172cddb12ed02e64d680b91cda0f1c6ed897709fe0b944c783870b1613e42db8d3a85cb148451789771266285c52482ff078e0d0c097871105ca2a0c4ef837507aa20b442a8c17157220ac20384091a0a084c06e87a3039e16cc3e782ab1c490f561ba873d05fe0f1c560884315ee) (ReplayFast.packedGroup 6 0x6a45478363071606a450b893314920b2c07380010ac6272a000c1a9126629240008363142e0b2c1328a890482064c23a866d14fd064e0d489331492285c132838b0e6223cc47f8af710be2ffc3ae840903261a9c25542cb8002269c0d4898f149224cc50b836307161cc451f85ad0eb2258451889cb05fe30544bb874908ea32ec61a86611c8e151c2a5822905962a240d589df05c21d744858841109222c2170c69f0da22bd4203822f1a0d06ae0ef893507460a644ea8a1b030606ac1b382e105390b2e0d48a491266285c51f85ad0faa13d41654a31835200f24beca890d3e2f4a000c3cb07920f1c1e083b906c60e2c3988759035228fc2d68935142e24cc52489df139625f44b0800115120904518898f095611d457286611c8e25dc57a8229074631147258b8d054912ae5248933142e23fc42f8837178e2eb4255821b14ff149428c89bc89570c0c2554a3187960f241c582d71d0638ac47f8215041e217c41b8a811a8925f60d4880f878e39aa1b1ca0f12fa33544d381a9142e24cc52489ad1462277c1bd833913960c1c40781bd039229fc560884306c630741008b8e94ff21544798d5486c70c1c3988ac110862bdc5c3835d171e2ffc3ae8c9f02160d8a518c97d134e06a44c789ad141e33544bb83b1044a24d40978759147e34b43d083391506391c50d8a4d1462185430b8a8914fe2a7c11f82c90c1529fe1d8818303122bcc0428c18946306a44d683390f422a0c097873109de28c43a185250a3213dc5178a6d14fe2a24127c633049d29fe63b85cb1ab128c60d4873111e62bdc63b875d14622a22526c299126a15a42ba8e9d0c9a230413a808506de0a6c0d582e094370a6449a8e1b06d233dc136827511822a7c50d864c94631a7c2928a2f0c6631943954a1b810a3a6a507c1a9133926de47988ff15ee217c3ae86d3080d269e1c782d7176e3a0a4cec9ad12ff0d244b0497d878e06a44d6892b8672272a458c1950655220e0c48839810a23023d0c71913590b2e1e38731071631dc4808ab883531c2c38483530352256c1a589a701ce2a141c587310eb20d144e28e15157211fc4168e4d14cd06a651f82cb06a61e844b1851903511e86165864106a613bc39887a111060e2c0738839068a22c449b89c7049e2842458ca3f0f420d14073838b0a4a22c448483c71572335423f8ab112e2216466b49098a322702458c9bb1162289a41cc7a101ce228c1c587310c8228fc1a987950eb20ff42f983451072242426b892b126f0f1c7518ab8925725fc17786f10dde1a4c34186cd115a024c04a85950b8e16fc2b481ec921317cc1c584510a22042429289bb078e344241cc5f30f42190451f879509de115c41c8c8691630f1c23f48a3871638b2441c2cb0f4219041a984ef11060d141a589a91b6a093c1a5899d0a4a1e82444c3c70e622e942048d271d490cbe33c832f037a34ca441c2cb068a17cc3d08641147e0d4c3ca8759069626541e38cd512d2220c1b98d2b0df20bbc6da888909ae1bc437786930d061b3445182c91c35220e1a28a3f0f2a0d2c4ca87a1078e33544b487310c820d4c441888909ae335c42a885715ee23d43ae87630d3e19843734889932a0f1c2f98a3f0eb20ff4228899d0a1614445778e930b3a2bcc099897d07463822441c5f3147e13bc4d184570a2e267441cc4d708ce2c6412b80611ba51e863988353121a252c4a8834b12860e2c41c895d068a1e844a24839947e0d4c1a58943071625444a5890d0e6216b41a28945078e1f5427189571c9a20e2165c70f05962a444d587310716222444183451391220e07383c708fe2ae47518a6a8f430bfc4c2882d11e62ae460b8add105611d461a8d8701ba084c2a588da85971c3c51f85ad05962a144958a0f1482269c398838b062e039c3d08a7f068a271455c898510591e861c58265078e0002132c38b0e62099463b890119610b2e2778937025e0b2c3d08a8b0c620d142928a310a32093c53747a1926e1c3c441838b0f41220e1658937025e1c3c27789a90c620d1428c89a30a4a093c4ce42cb926e1c3c35188b1135e0d144e683c7136e0b2c3b085191216242453788411106238c6b08bce926f24dc5cc49859c9e261249bca3f0b5a1ce41a283530e6219b423a88f315ee328447f838b121a252c4a283c70c6a1d2239cc70f0e7122c61a28cda91130d4c4af4839905a23cc55c84f518691e861a288388e730d4c4a1456395722ac442c88f91aa90996073838b0e621a8c63b890b120a217c47a8e39080e0994204431786a6256a165c73b0e721bf417f85cb0c2e1a8c0738a4d143624dc51f85ad0b0a14645378cf908b634044168855111222c446b831705961cbc33785e10f42158c27d42cb8bc61b6436b842d05b20b2a680cac10b6e347419549b785fe31dc48589091082220c1958b45179e04246af8a6e925b06f4712483999b619b4398876311e623fc47c8af710be20dc45a8ca110721d745ff840708121a9c369858505b206f46268525125a26dc0738bad1572086c10989131a8926de4ca899d1a0236d241cc3c707920f2c4ca8913136e20e266dc66d0e621a8c30b85cb09720e2c4ca83c718ee241448488b3110622145e285e3179e1b5c4ce8425089a12f4322846698d70bfc5e34a118a4a26ea496c92d142226a441ccbad178e086c10984ab91ce)) (q (ReplayFast.packedGroup 6 0xbc09f408d8eb2201439289ad12c2001452f8039151e17cc2e583fd01721ef449a8a2f08a23a442148517157e29b461c8ba1100a1c944d68217131e084c10d80050eb20ff44b080b914be00e454787bd078e16b44998a170ec220b442a8ab90da2101c20480eb0f4e029440088271ac602340e847618d220f1c3928805135a00143ac83fd12c202e43c78ac115ee33d4084850d0b0a1d7c3b0873d0d3e277c37683a50b761d5a3dec78f06ea0e1c1c489df131e25dc3488e86809320145418a5f00722a3c39289ad000a1d641fe896101720e2c398803d13960f1c02480670c862c64677844d084a207c3de882d11e6305c2ef8474903f172c0028abf041a085c4c782ef04b608bc6ae848080931c9440289ad000a1d641fe8961017216b45248a1712661f542718a6d09ce139417f83c70e620e2c54185cb145e303430c84291d123a4c4168abf0cce20ac024403d900a00f2404c78f172e0c6c4ef80d301d625dc0ef8e8710121a3a409cab3096920161a98725128600140d48dc68fdb03dc08088c48e4b0d2c4bf471f8af215ac4be47078e3e12e2249c49319a5011e02380450c01080e3e9808f0fc6204471a8237040621ea350c3071582210c57b8c1d171e1d7415b86550bd61ab440988d4832715a432640398e4a00140d487070072064c4ef89331492329464d873d06ea370c180882d038206f44218af7171e0d7464f875d0ebe14dc49686a10fd91c9662e8a368e0f00e41e089de85c3090419b403998ba00e40028723146100e640282e118ba1c1c0c9812f0eb213bc1fe8a3f035226b44bb80e70072263c25a838710ae1c94554855b9572272a01cc577074e24d414c803907f22304042855b05da0b7c04b8a9f02a206121fcc93502aa33dc1b782c104ea2a7c1fc8185098206cc0438d890c99156e1d38935044e0214542829b054a09b434b8a9f1516193201cc577074e24d4465855b03c602041768185031205541b3810500722822402c70718ba20140028709135920161e383b905c21c1c62e8193147e06a44d689771396039c1d383690e22097454188050ab6263c1c382170ce2207c18d455b874e386c67b893511960a6450d883105da156a402c3a71c3633dc16682d7131e0a6450d88310ab723044148e3a85c3064c0708c5d146e00141c481a905c2215442b8af715520c5455c86ff1396156c63b8a890a4a3a54517455b98ba28dc0c980e107120b8442b8aa9062a0c0c38186ff0da22eb43fb885f000a06a45248a1712660704383835707721fbc4c783a506d20dac12e814102d205ac012855b0a9a2aac388887915061a8433188048fdf0f2c1c486d101c207046b487ef18fe01bc0b481710a9a0532170cc5d146e0e240c981c105c2102251bc9ad096706a4391888285c331741e38a3707960ee40c981c11a4603843838c5d147e06a42d689ad1266285c5248389081a0b6416b8c7f0f62263c45383a506d60504170890b0e222a0c17288350ff605ac28c855b0a9a347c2598e7e98bb1c54383c6cf059600143918a310d9e0b2c391833b86720d2c4e541938e0e064c391800518ba0cec4d64c5d83261c8c51b834d0e0d28de0028a31935a220e1a2899486770cec4e5470783261c8c2b1c945068a25820c9c56303261c1c441885510ae210c57b8aa90352277c4b08349135a0dd451b48838e0e064c5188a3f0b5a158c0d48882941f1d3c3ff48839396277c4ce83750b62101c6fe80a518b91c1e0c98a310d9e158c16581a9147e1d641fe89cb12c225dc0ef8577133a1c1c4c784b510ae2aa41c38c17042e3a32383c3a70e0d1d3e0c78ca30e771bfc19547079c320a64369c9d5110517ae183873d19c630720c9c19310ae2aa451881a91396283c13dc0eb07122ae20c9c563141e0e24203840903760b4c16c838901d628c451f85ad0d9e158c16581a9139624cc52482ff04f62ae43a787cf0f6220b441988370fc220344538ac115ee2aec71a8a1903261b4c3b0875d0e7614042c6419395ee292450b8193046e1c440fc8203150617ac39d87068fb313943ec4c6f885a19bc6c2419395821a8c0c98c76946f1b440d489df1266285c39e830117d62e5c3af835b06ba03b40fd8a3698bb10244ef893314921ffc523873d06021d7c62e8cc8946f066451b4a478812101c0528d4286230c445234c198e46394a201c2cf08052f6e1ca8e2e8c6b0e2431a403188f200c24a6c0051299026e1ca8d7c8083010404d4bd38c662f6a2c3c49d093e1d5a201c38f0b0d0cd62018334976f11fc6bb4a4d87462932587c0051c992c360028e4e806302440184a1b8746286a4f6c7291c151ef600289ec8977186c25d44ad800a1ef2053c4ad014d1c861ca8b0c8137026c58745038e42140a20fc41f198521b61d1886c97330e2472248f7800a23da260c3a3098111fe394847e966300147014af9800a3442577c3a31d392a2e1d38c96950b0e9467f4a7f80ca2cc24bec3a31bc903fe1d880fe91c700144714481800a120237bc3fd0ded22c63488e0e908312946374725896a0b5c42a885715ee2aa418d8315042e1bfc57c8a8318ee25f2368c0dd0d4f0c1418a45b7804e01ea2b1c3c703521416735896089570b641b1c1c508190b8641b87fd0e4a0c540b4802511cd0b2e0d4800115290996674832a83271d842db86ff0e760cac282858c8003) (ReplayFast.packedGroup 6 0x143988855083a0662249c1c101be32220ccc30107820e2c002873110aa215c4218af7155223d41ae8bff159e11d45f181990a6e035c24945058e463272281c005005900f6385803c89f3268431281a888930f1c5598ad68887037c47b44378382037c1c48d3a885304040c4436587160f2c1e48d4484f3373416a88ff0f5a20dc6a341c5811a215c3f2840d02760154552408d8426086c10b838b011906ae34986f0814b084c10d82170716070406f840910ae023655488f5062a11d46c38d51060a236a029c38b0cda187423a8ae117e500be30c838b0b9600bc38383c907961cc40298055154a31fc5cc8d47014a02345d9412d8716001409641678382037c5aa840882b7210427e403d8e1a00f2096c58915d500f6006875907fa00f4002802d035216b448f8a351406298452c8c110e620d144df83c705fe2edc52a811f81e62ae460b8add01ae038c10987a7023e2c3442a8409037a04c4444411f8cda39cc69982d3196d03ce002882d15522bdc6668c18811b19dc04640a5800a351c4738d0c811b1c145f98a4f0cce14c42b0403d801a0d2c6cb89a080770e3c2fb402f8cf23602006c02f0e2600bc38b800d100a2a543988725135a0e2c2148a8f007608340028961149224cc50b8a83042e263c033864305de096c1a1822f13960f1c50c84ad10762b0441e88f510aa241c23a87471b0e2e945ff875d194619dc052852f055e2c0a006c02f0e2e201454a87310e4a26b41c5842900762584002875907fa02e401784ef0b5a29244998a17150600344ef83c1007a272c0468ac115ee1a845c38bff0a0604242c2850f14d9023618083c10426086c398838b000a20b442a88f3159e102423a87470bb6059c04680ef0093030c43b400d900a10a45478725135a00ec5418217131e00bc002875907fa258405c8049068600345448d4101e603f62b2843681e720144b08429151e18b439289cb152a1cc44d6838b00760834002875907fa02e45ec898508aa21544798937081211d43a3866102ce06ac4bb400d900a1c944b089ad000a1d641fe80b9005e00ec1068a83042e263c2148a8f05de0d0c4e58049152a0e2c079800d04e203f408f85470bce30d413c88f3045e2b04240411f900a1c9454a8731135a0e2c002802f09fa034c55c8937105a140c53640fd90821124251829e81e71c9440289ad000a1d641fe896101722a54024802f00762a0c10b898f08522a3c2f98731071603cc2a385650ade30d432688f30d0609d4610865e81e720144b0802f01e6114439289ad000a1d641fe80b9007608345418217131e10a454782ef0686012449a84fd108203f44608449023e11e426884a3054a0a7c1b2826d11da2b8c2d540fd805e20144b080f30e4a26b4002875907fa02e427e89cb08522a3c01d8217131e0bbc54a838b041a24d45248933142e0174221812d05360a7c1d181c512ee03f412d412d801609d4136800f15c6056c5d4812d027d071633086e10dc634cc0db85c881fb08bc1228481095a0a9c41d81c503762aa417240f381e603f2214c02f0e2e00bc38988050e4a26b454186cf12c200143ac83fd017216b45248933142e2a5472384751cd623fc41b885f071600141e3872f0e91080e1c38812807700bc3898725100a26b454a838b000a1d641fe8961017216b45248933009200ec1a189cb182e2aa4046403b8092201454a87310e4a26b41c58005149224cc50b803d13960bfc60b8a4f105a2ac42a7855f15822bdc42c88f9090233d45ff875d081211d415b819d0c960714581402f900a00ec54a8711005d00ee01785d9100a297c39289ad000a1d641fe8961017216b45248933142e0e2c398803b00920d0c4e582ff182a023455488f515721b4423a874709ea03b443b87d503fe175a046c38b000a215c41d8905174a102424080a50556283a024c805101e258201dc8050e4a26b452f80050eb20ff44b080b90b5a2924499803b0e620e2c00283c705fe305c60a882d15622b0457b885909021d7c3ae82b7148d00ee4028504805f201452f8039151e1c944d680050eb20ff44b080b9126a00bc544862d011a1e3c01d84d700921b9c377868f1742159c0ec8b108077201439289ad000a1d641fe89610172297c01c8a8f011a1e3c0178a890c5a2a0c49a803b042e263c3488b510dea137426886b50d7a025c3268ae30ace16642e1403b8e4a20144d68961000a1d641fe80b914be00e4547808d0f7a20244168ac1005e0d0c4e58cf502120f1c240822f151218b401d8a6d1906182c28780490b2a2f0201dc8050076297a046c80514be00e4547802f151218b45418725135a00143ac83fd12c202e45248933142e2a541a189cb011a083410b898f05de080c3308429145e019c26b8b190c0e096a101c2ff078e1cc41c5800508ea39cc69988f311f202945608af7090233d43a782ab040510a64028a5f152a258439289ad0686272c398838b0a2e29b458684f8811b1cc41c58039000a0f1c17f8c17149e20b4558854b0ab22b0457b885911f212043ae8ba51b0e0aac43840498f1e24d435a86bd15c6265c2e4402f900a2a0c52f8039151e1c944d680050eb20ff44b080b9126a17cc2e58049152a1e3c01e89cb0f7a0234033864309ae33bc5a88425131e085c60b882d10662b0455d8cf50bd2042433086e71a2e11ec35c844b15c6))) (q (q (ReplayFast.packedGroup 6 0xf1c4ef89cb067226b401e8977067a263c11482ef0d1a00ec1d18bbe867b0034073802d149224cc50b833d03920b54206882f10ae085471c855917b50cf600683c907961cc40168a491266285c63f87b108de35a40838a52807b003407383c907960f0401c8731005a29244998a1703822b942ae88ff10be20dc3fe840d02e21fbc74b4001805a297c0008b35001900060168a8314be2a540068001135a0e2c073830d14da00f44e583c701e62ae201ec02d061a29b45248933001a039c451838b00722a3c01784d70e622e0c544833d19aa25dc1bc8409080e0d940de81c913be00f44808bea86f30034073838b000a00e40168a491266285c42b86a91a690d96016898f071600343988a491266102420381b7037a07241f3803d0a8e2d6219ec02d142e2924499800d00722a3c07388a3131e0bbc01786430e621d641dc83c107960f244ef833d12ee00ec1d18c45010e1a4c15086eb04da1b3219ec0e707160704572855d11fe217c41b87fd081a179c172430d8a3200320d4cc9b03322fac18081bd0392101c4168aa510860aa45c7403b805a0ee41e0864b13bd00060168a5f00722a3c01784d715062a5400681a909fe0cf419c89cb19aa25dc01d898f000208941d889df18a20c34544845318e22ea4326430d860e0dec0168039151e263c177802f0c86003466a87230e62292450b85cb06ca215442b8b531582210c47a830d0a96156444d8da286cb0c1c1bd800d0e6200b45248933174a102465381c9007a2a9448582a910920d6a01dc723001a00e4398802d149224cc50b838f00762d2c72d82cf037a072449688f311fe23e43d88af710be223446a875d065e11c42a584e50d5a172c470830919d2355c2188b7c867b00b41e3892a8487114c564862b0486119c23588c10876366a0d4c02d0e560032016c70d005901f61e483cb039a0cf2016c7090e1601f4017834b005a0fa400281a914c21cc41fe8c11001a0d9418f83c7086e29641bc831114ba335c5878854805b0d2c016436586960d92188c2ff078e1cc4336838b0fd612e469988f311fe26dc0de8ac11cc6217c41b8bf319820c4455c407d8e1a1c2403e428f81be2ae203ec00d025e01f46d58759068a0a3c0d48a55140628d44df800d0b5a124c1a584f88bcf027c0b8402d801a0ff4016437992de0de44b545b1829a05a227cc75909f10cf606f85571b2238e447f8857106e1ff420685f105c900b601681a90bce001419e85b08be3027c59745e783521c8c71145b19b52268203ec75914c201f40d445ab89ae29fc5a744b386021cc4002866d0fd623cc4db884315ee12cc5f944b98e623284520890511ea1faa259cb8f0eba084c64844498e621fac47f883710be0704052840d1a460f2c16c82e487d312cc4d043cf87420e7c4b3402f805e1c4c00683cf1b0509064f18240879f1c2401743798e4606a2016c9a1000a1d6401689a086cb220c00281a91bb50cbe39883cf0812101c0de81c9059e1f4c3d888a1020e16345b142cb8d1617c201ecc770d562a92017c02f007a28bc2d585fe855f1524083427987161e82120c29907460624260883882b31d34083c67b0cd621e207fc723078e0734398838b05fe10242248d3315d6041c42a821b0cee199c06b8158805f003401e8a2f005e323a029c64b053215e40438bf10bcd00be01e8a83152a28bc5248933142e003401789df01fe297c029871b135907161bd83c10e6220ec560883d108a23d442a890706ba361c3b18c3506f22ffc29b8df080a70dec1e08731000a066418080330b62329c20381c9023e19b402982d308ea086c10989e711fd047e55282af055228043ae40ff807a16ac517402f8b5a00f454a8a830e6228bc5248933142e003401789cb078e1c8c07f89ad0716124c17f811f14d903fe4e585ad152a2a0c0e281250003263c1cf822513961c8c1e3800d152a1d641fe800119aa0bbc4bb8d2d0532286c1fc8a4d118203fc0428814838b1c8c1e3800d0e622924499838f1b9a00ec4d38e5b11e606f40e482cf15ee023c3e98bff0eba234c45081c5065e1ab4238858c838b3a4c092c71b14bd00be01e8a83152a28bc49a8a491266285c0068339135a00bc05289770b56297c2b88033131e01561d18299171a2dd454f89e3031100ce1c58dcd042e396c47f82cf04f2217c65a402f807a2a0c1f48339135a001454a8a2f149224cc50b800d0772175c4c7802f151209041708c07021204944608227006625dc1d1864b18a20b2c5f88a5e806700740068a17126629242eb898f07920f2c1c581c101be149452f80330426023442b87e5081a04ec02a8365154a2ac43368a42806700340298b99151e0b346a0862d01fa00ca017c03d001a285c4998a49152a2a0c19c89ad0bae263c1dc83e90b5a28bc2f984510b56297c2888109024a00bc4bb82991902192a017c38b000a12e42eb83c90796070406f81c501be07041c5802f15d10fa6006803d1bf50f9e14c83a305de24d4312864b07d20f9c04b84dd01020bc430381848c970e8c6228e1b0c99189614c83a3010e31440c282270c0f055446040a5871602940b345f7810e24c22f3c8c101ee37b22ebc3c907960e2c6e6821711fe09e442f8837081a351c65b45ab8a4a00322c4c0811c2e28221fccaef07f114be4c789771a5a286a249c3c707162eda0ccc4930602) (ReplayFast.packedGroup 6 0xb5c00083c50612098428c852300e909860cc8261041319ec3a6415987720b2c03a82070f6206640ac41c587420d2c4bb407591fa0ee416581c5040e1ec41b58369114e22040a08591063a041c29284cb04120f04217807509310f065e488f3077207141b5814101b20da416587cf040e09f43d181f7064b302c1e3432194ee1dba104c7b10a4a2f241dc8207114e164447e8141063a041c12e88fb04fa21e4324873304120c943ed869f078d0c261e28203055a0b5416b80010a96156413088f311fe23e447d87bb10461464020c55107720b2c0e2804106d6050406c40418f6223543e785590a96154413e83b9038a081c1b48879020e0974324873304120f0429284f106120c943ed86b10e4e21ec190813b0082008414543258b9a17441a589bc86131f3c1dc83090f462b7c2ea813b064a21ea1e3c70f1c7a1dba1e0c0e509ea355c18485d510f61f6c39386b084c30c34201834b1265081e1308a0a838b0d5c1d0802f12f625d40e2897284070ee41bc820710ae080c156840c840f038400085230a320e7a101c35706f2157407083b90002148c28c82cb073e215c2068203040e23fc3fe816b02e2090e0cb809f0fb9081e00083b906f203842918519073e215c20682030fca149457286fd0e6615743a6819901c20d5c1dc820716ee090c0a0816b0ff2223427d84190f5621cc42687c107ae02240cd813b0763008c02b439f8aba1fdc0b5814116ee264c105c98b1312390c5b7420386f2157407083b9040e080c47f87fd02d605045bb42078696263a101c37915ca1ccc37e86fb0aba1d340cc83c50a32148c000820305b206a433687191971080e2ae874d07720b2c070830d154a080c051809f073e2ddc0b8824306d2082c0a087f50ff2097406c87e7111a04ec27d83230bc210c41034379877208e21bbc1991b0e2c0c2ac86770e990d96503833d8efe2dba197cd1b09f50c7639a854b0fb108e611c8311869634b2103c199170a081c55a430d8e1e285a184c30919d22814130ca17143e281c1308a12859724cc49d89271c822dbc49142618efa2dba11cc3cf069608e44c7897705da33dc18e82991c360da446087d704ea016c47484a30c99090e0d48677041508e61e7834b126a263c130897684171c645338a8710ea2dbc53942039326262c4c68989038b1e0c5b741a98ab235320ccc7351ce104b611c820a82571374178411f830e060c0408b5681ff37b4043897c80670e4401940f3930202961c7837680d31294034408d86023434567407d807600f60768215063500ee3d388e7041e2eaa01cc439059500ce1c489ae805f275c1d08970805b0ca4195823304622f52006c21704050006000871300021c44017802d001a04bc1fe83550e2a0002017c02d14be00e45478001005e00343ac83fd00660ce44d6800517ba1ef43c784d7007a2eb4558885900fa25dc2bb85c90b7e06dc202803b0d1e1654395407d801a00b452f8339135a00141fe875900022f7401c8a8f0f7a00bc3c784d7007a2eb4558885910662aec41a87b701ce00cc54181c1080a0c345368243151201f409d810909ae1e3c01d8ba30d1d01f62e58051007619843218c0e80770b345ce4033801a00bc016800114be00e454783b90782277c19c89ad000a0ff43ac8bdd0f1e135c01e803b006625da01dc78f007500ce01984d70f1e26b409783fd02ca2e6416686430de21a3c34085670b7e16ac2e48b4f0b2a150c2cc84570256024c5f6403d935a2a0c10b898f0c862d4201dc3a71d0e386c34740338f1e1a441d288311d4e1d5c619864c8003000438b800d005a00f453c81cd000213bc54a8a491266285c541803b135a00141c580ff0066272c4c7807d025a10244c88aeb14da06644bb858513be143c199805280fb00b40068a171266292454a803b135a00cc4c78001007a29e41c583b9078201f44ef805312ed00f601e8717000100f62d6800109de00b454a8a491266285c017800d0eb20ff4541803b135a00141c58033131e00f44e583c705fe10dc1888977011a277c0cc81c50812101c6538a190392318a046c93505320e8c4f18be5087e0fe4210403d805a003450b893314922a0c54a803b135a00cc4c7838b000a0004398803d014a25dc02a89df03320c042048407194e072408f838b001a00b45248199080e102450b893300660b4c4968b1d096501562b8893500a900f6016800d142e24cc5248a83152a00ec4d68033131e0e2c00083b907820f2c1e489df00a625dc0e080df007a10345cc808d10ad00f6016800d142e24cc5248033131e0e2c4bb8449151e0bbc017864309ae037c0e089df000a1cc4097875907fa2a9404c809f007a23fc4858c3508ea151c33086eb0d3e1d6c2c285c103da068c0d0809505c21b3413a8370807b20dc3fe831b062a05c40b4821b060a153c4738bba8067175c019403b8e3600060168a95000209e452f800d007600f44e581a9135a039c23f8ab901e629b20d4c719000100f601d802d04f200e45248933001a0cbc4ef8339135a039c01e81a8865f00b401d800d19aa25dc13c8039151e24d419c89ad007a263c114868d18b100f600680e7005a29244998a17007a215c55488f51c7235a44ee854b0ab221ca01ec00d005a285c4998a490e6214640028409080e0cbc0de81c9059e11bc3d6403b805a09e401c8a8f0782)) (q (ReplayFast.packedGroup 6 0x2efa15fca6f14f60cf454a42858b421832140c55302d501de1a28a968057146403b8001152e14941a28077000228cc01589b10a4629f41fe8a9714e2039c39f8b27143e294449d89cf07860f14635883515621edc42c88f9057a2a4c385879509ae18fc5438001143e294449d83770392103416682d501461bc43778993027619643498109174612a211ac4d10de2128c6778446840706f40e48d188143127c1784077814201dc1a28b348357135417a81aa83ef0c7c1dc89df0fba047404c8c4b02eb0afc04b415f871623e40cc8933149207da050c51901420d1403b40a1877216b40ac869f14da166c49a8a4912660004050828100ee14945178b831bee2a2414284850d861974101823503160efc4ef836911de05d40af4203926a080c1c580e700ee0ee415683bd13be0da4477817512ee07042ae840d02f738e442b417582ea05440bd88cf012d08d6101838b046a329455882bd91f206640fb423584060e2c2d68077063e00044ef87dd07ae23bc0e482d91096213c0a0840d10d2225c42e841b0b220c7411a42858b360a042928a2f00ee2e0c6fb828515121a7c49a8a4912661b3c101831f00561cfc1dc83fd025e1934363852d17520a9c0498095058e0b0c15e844d046a0efc4ef836911de055c2a081ed076e17042318465168639dc59e42358716001400081f7156222fc5e38ca50e060c0c1eb8605046a212a0fbc38b10b223e40fb428585021b3c03b83b908f211ec26686c7054e024c04a82c3050a0efc4ef836911de057c0bd81750b810a162448479149224cc140820301ce01dc18f82cb12ee057c0e088ef050a277c16c8c848597122449a8a4912660e2c073831f000215d42e081b7050a0b642068c8510ae277c1eb8aa91196212c6b4898e850b0e2c07380010f5a1f7439b8ca5190a11bc558828391f22092140c0770772000428c85ad068a01b2101c02b00ee0d144d641c583322ad206cce1b001d01de015807701b20e2c6d440d9805601dc71183c507862cd41dc80d90e6a1ccc277812f040639646d4852318d628f450589271562216447c81a90389080e3be87710ede1adc35f85231252146453285a10b4a232404b8489013232f206cc0771c460f141e180d90406148c6358a3d1416249c558885911f234fc0d48199104a2a0465e4203805601dc6d440d980ee388c0158077077236a409784ef1cb2148c6358a7912522ac453b88f90ee21dbc28c87450d6e1afc53286610b421694464809709aa0c3203bc07700560ee406c82850772080c37986ff0b5a00ac1dc800107860f141418c6b105a2ac4560885911f221f40d4851901420714524833d1471071639a87330389036601583b9050a01dc1dc80d90407272c19e890881b300ac1dc83c3078a03643bf8a17126629244d68c6b1562216447c820281b316b45b782811a7e06a40cc87450a32000416580a1134628e406c8d6d18d607243d940d994720362190ca1712662924326848916050c365d08acc850b0e2c141c9ad067a36d203bc5ad07720004292851900da0cf41428077144e1aec1418457061329fc103428587722a3c19e8ea88507004400480130a32214a140c8ff106e146463589a284ff31a44c74261953e15d4562420999ba2a0a103c7830ee21dbc2cf8a28840706640fbcd3f035207165818825150100ae01589df07760cea072cba1185900ae1dc802b149203942918a3c81cb0004528833d0a3228e2044c543160d00ae29183b900560e3c1c8808881b3281c4918b02805f1564104402b80560704017837881131c3c2978a78805f00bc19d407985120a1c0128078805f00ac20083b90786146400081c1039a07240de82cb196e24b416587b10fa622842c880d90cea09f401780a106d60da40a0825d011207dc605828481b30b2c13e81c5061a2f241b583690612050412e81f70112041c0cc831d11f90226044819913ba3a043a6408991e623fc06c88230f4e0a24012828680ef0c840ac407581160ae436d86d908ba1322015c5190a4600ac2ae80e104060ee40008075081a039457f88570cea19e433587f7111623d40b8819915ca01cc37e820709f61494437407584060b54015855d01c20d5c1dc80010596028403a819915ca1d3413086fd0506041c0cd81710f861fe429287e7111a04ec1d884fa80eb0ab42ae80e111e623fc47c87bb0ffa22340b58171032e09fc140807300ee1ec43e787cd0fba219c5928ce90f7e39bc27d8525086a015c09d83230b9e2f52015c20300ea103442b88f503322774072802b0cea397428c80010111028650b8a0b06ca287a044c40d10ae20741dc802f06d209741448287004a0d5c050830d10f21f2c428808900f102862068857103a0ee4017836904ba0a2414380250596216c44283c3078a349405086db0d3e0a165e4834b02b329e46248a6c805f0d5c1d0802f12f625cc19e897681cb156433d8afe8113022c04483d680db38f4020cb6f14d900ae28c833b0a460f141e18001038a080c03a840d10ae23d44ee81991116207442d885910aa09f41dc82cb1792081c1b583690282097406c830903ee010457f874702b219ec37e8ab501ca01b427d802b050901061dc81c506d209f45e4830904ee004c1b587e70a8e010404c809702a206844b98971199e25da03ac07506750c260e2832506d101d610182ad05aa) (ReplayFast.packedGroup 6 0x6ba0fec06505da282412d824f08b106e63bf84d90b362a7c2e341af81ea00741c5803312d224444d686f90dee0dcc0978523134a1dfc5b7859b1496143c1f7814d025103d6387801d061e057c1c8897706f6277c1c7898f01ea24d41b9822504720fb45b9808105da28241b3817f153e2cd20bac227010a387454f829b054a09d434c849f0aea0bc42e2859f012d05360aa8aef19ee25f41f685f680ef168428740418c762ca2015c05b044e00fa00ec14d0056007400080768057007400089b1152e01044e7802b0e122a62015cc6b156221640158af9021e00740008a93143e294449d83c8829b0074025c00117910106000801d152e0d14000801d0056273c1a589b118d62ac442c804115ae29f2020c01d000200ac4e7834b136211fc5388af90212143c2ce85950f2a31ac4168ac1090208bc3208041127a2e846018c83012e12a426e82350de202cc6bf40418002007401589cf069626c423f8a7115f2042428785950a2231ac55888591d3e114200ec01d008205343848dd0808305341a2817500960c3c00e802b073e146401589c1124628e45038c6b15f22ac4087804082eb00746d6814d068a053438587830096007401581af040e06e4271847f122a07f435d8629045a182c556817483fb24540738005061e115c0fe85cb011a277c5b9852514fe26ea0dcc01d00562704635882d1582120411781b90d762dea0dcc01d138200ac18781fd003a00ac3678a39140e248c0dc8c6a840f1e0c3b786bb08ae081c23f8517122a0c244dd4207861e1e0c3b786bb03fa172c6ce86b707ce13443b8859f000a270451c8925140e31ac17f8207105a20cc04c8ac115760c340168661043610c42f441af94ce11fc4e2415f835e28745b3404b809600746da414d803a1caa025c01d0e1e1caa00ec01d04c213fc01581af0096053442b8aa918d6329413289df07d633c4384831c829b05343848ad714f1053656b8a7a80970074130814d0056166c148804b1852057c3848a228097166c277850f00960aa41998b708553166c2d684ff152a0afc673877f1cd10a462cd81af04ca304c57c426593961c244e641af943a26b20c9c09716e636fa0a6c6cf003a0534384877d1475053600e8b350d9e1e0c0a68709147505362cd8783198a2a544cb83cb1445007613084ef025e064c00e8b351cb20d140158da91c46148c6358af9021e282c51e89271562010615e88591bf900760c9873f04c200ac277859b003a0cf4673877f0a1e06bc027876d02120b2404b829118520ccc6cb80e711ee284200ec1930e7e09844d683c7003a0534020419383262cd4132877d04c200ac31486bb0c161dbc11783311b52388c63588f10901099613086cf068a00ac6d48e231916148c6358a0b147a249c0dcc82d15622b0442c88f9090208cc192419384c213bc09787830b36316c48b8b6f0d7e143c08481af0326012c04b870b19ce137422885c70c7e2cdc059833308da26e409484a30016112a0c9c02b135a24cc49a8a49142e039c0c981c10aba23dc04b89cb01320fac4ef8737194a0c0441688351562210c3fd885911f20d741ad8171037210143a581470552193c24b8b02832724d43c18cc512ee0f040c9842e84c30ce41324193926a2a7c1308193158909963878b350e1e1c5454a859b0e1e09946148a2284cb0edc387859b0e321c5401589331492285c5418e4713962a2454786170e4e172c2878109079e10242038dfd037a24b41b288f311f22b0445a82650862178a1e7c85510ae2b0447a832b0dfe1faa1dbc70f166a245c35f812f0e1e1c643c18b6f0b3613bc49a85250a1e28bc0d784d70c862e8404b81290de201940058dcb19dd0e7e1e789aa83fb0edc534417b82f610220a6cb3501c200ac0e0840910ae10e454788f5029a00042d6877b152a1574665874d1c7214644ef8675135a0fac1cf414d88722a3c0fe814c88731e0c59a443789b62e721fccbc5145d01060e0802b152a0fe439b89df0a320fac0204435812e0fcc362876e885f0fcc103442199ca0fac71f42f582e2125c3a5414d838200ac4e58a49142e2a542ae840907f2215442b86ff0de61ccc39a873715821fdc47a832b05ea06a4087810b19a205321bbc4d10d7618b471887730dce2cdc1bb43f9958e10221f4c21717850f9e456847f1b710f3e4e4847f14d5082e17f8301136507f63bd8b34834b06941fa415f868a2a52046c737011900764bb8a8f0a3224cc50b8a4901ce16b40008a6d0b3637dc0af8857155223d45d68ca50352277c65683eb003a08545fd820a82bf24cc50b8a490056102420384b5037a0b4c4c7815f196e2ac46a386d1178e32940fe87a713be00745fd43cb8f0622ba1e4cdfd05790f061e08b34878f00ac4d689cb07922be4558810f10b20f1a1e0c02b135a272c1e08af914da042459643c9935a31ac4e543c7935a285c4e58a8f18d637f4558815e878326b423f89ca876f26a423f89c68763172c4f643258056102420381bd03920c9455243a18d1618dc373437995961d121bbc4a70b890d960d4819910490cee4c782d71c790c96017819908050bd60e080e102d500ae17a800100562a643848a968647000454b42f586461c2417a43238a320bd41dc831d8a4629b45b88a7885eb00ac1dc85230a320afa165c36b02a20da413680971c3622c417184d50062))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc6c4198abb024e29fc1298456824f28bc22a8177151218b45cf40cb804601c411c89770382263c1c68a9501960b5c33a840d10ae2aa447a8339135a037c6bc40cb81962a544bb81c1131e0e345248933063e1d6471e8557067226b406f8e3902f6215c20682d5059e043c3ee8197141a1fe43fd8ab111fa38da087cbe315a62b3a065ca9512ee07044c7838d07fa04bc06582d70cea103442b88f50e9a151c2ab8a790b3616fc28785c3024e02dc0f640cb92ee2a5400e8a8f015629e42ab8a5f0382263c1c68339135a037c71c817b10ae0ee420682cd0a4e28bc32180cb0e2e2a0c33c8e0104c1032e6278581093a0bda055c4ff14be28ac101821d08a101c60388709047201c6011820701560074126801d00e207041a580ca8157081c00e8953040e00740558023040e0a14154801d00e20e441a5810e8553008c00e824c850b00740558953003a29dc1268071071e369c14280df157220b456082ff003a0af41548b4507721dbc38686bb14b50af606f81c1003a17cc15484ff0226115c5fb851f00a21c345128b1914ad0aa63868a5714aa0a462cd850f1736042447b42858e1a2972126c70d12dd087635d89350b36093466283770c99080e2cd83cb198a03f2079c2310f4d01b6204885510ae2b0447a8de30e761d12011c023068a01b2011c01d14be1c4c4c7806d063e1d6454a8339135a03cc5418023042e19e41c7801d14be285c52489330a8e15c42bc856b1b1e29e432688571152073410e864913b21024390874d05aa0b3c3ee8197033e1bfc381870511e623fc47c853d0b7220dc45a8d47091617a2011c06d131e2a5419c89ad01e62a0c10b8679071e007452f8a17149224cc18f87590406073410e826110662ac455d885911f22764204874513ba1d3416a82cf0fba1bfc37d87350aaa066c2f48873084a219429384fd0866034c0118bee84c3085c33c838f003a297c56e809b06361c0c47c80d3116a0fda101c98f152a0ce44d682170cf20e3c10189df0e6e07d45cb4203952a0d5c4c78339135a085c33c838f003a297c50b8a4912660c7c3ac8261050a20cc558882110b20a1c20682031a5d0a1610b8679071e026c6a388ff10be208c2068d2f050e0acc65b426187d629e44c789350eb20cec16b876f151e1afc2108a9f19d9094643987351a9508964738224843b0c0439b838f0e8a2ebc47988ff05aa0b3c421885f106e33245678b970f9e038c06b821c849f2bfc206885710b623d444287451a7e1b6c39a848d0ac101b60368709047201b211ec217182d08e600e81258e26297a036c12500da00740384225862a035c01d406d80da049400e80aa83fb07e43cf413993b212c41ff406d80da04941a586f9021e00744a9410f82721c340e6840910aa2b0466088571552007451a8a031342238c5eb8239021e083c16a82cf03f904e6386801d146a247c50189a1027208e2092c06d039a24cc5248a17131e272c54a838f024a26b400282ff04720b5416789db02720cac204810f10ae2aa41124239871e07344ec8857155223d45eb8ab913ba083c10a80d70f4e2aac6a58735020e2ad42aa8afe82730f141e1838f05aa0ffc5698224824b007409240f3803a17fa036c06d040e06dc00e813913be03cc038801d04720074055801d12a60d2c3868737060e0eec00e89a10e16296433c8add105a2ac456088f9168a1d2c52a8547199d04e600e8953003a01c400e834b0df202ac1a58357003a04e411cc70d14ad08d633c821702ed08965eb820f03f904e6112870d036e007451a891f1406268417f813914aa333c2a3870b0e42296209cc1131b1623dc41d8ac101ae038c5548138844b07240de801d07720f0c200833d0e1a28d448f89a114aa3a143e782ff02262c743858a590cf2085c56e882d10662ac4560882111f20cb414389dd040209a2103c01d14be0ff4097871b06a907f65eb82151a8904e642a803b080e0b3c65b40cb8e1a1be400e83fd130e29844d08dc905fe103442b8aa915ba270a036c06d003a0d2c37c8da700e20bfc055870d0e1628d448f8a0314c2296433c8add042e1c844198ab11576216447c8409081a1d141e286fb0e6a17a4247840281571c344c340718e1a26fa036c01d1266292450b8a5f131e272c54a8a79071e032c03682d70cea103442b885b155223d438d874d135a057c60b8745157234fc1e183c5041e085439a813901ae351455a848d00e202aa036c01d14f2032c52f8571126a1d645478e3d0e3626b40af83b900da147c51784d70c8606be5a38c6c82bf102456188e2819704240898b2d14d900760658001003a2a5a025c21b1ac900760658001003a0ff402589b10e122c9a025c0cb0095033e11e83f1066d02261f587710ede022436380cf05c1047e12881aa81eb025c54f82ed0b1102be0c380af0305032e07a870901ea00741b9815f07120e1c1ba8977131e277c3958299126a0a140d7857b0d2e021c3ab81b916e61da41768e651542143c23b80cb023d06e614c8cf706d20dac23b826d02a22854732415f81ea1cfc0af41af853224d4326897d0906089c6ef40f5835e37440d7801d06e603d437b86f9152a00cc4bc83450e1624e4277812f040e19140fe83ed16e606e467841fd927233ec1b4836b044e09b40a881fd012d081e67c81af803a03d41c58db5003a03d41c589ad068a) (ReplayFast.packedGroup 6 0xe2c42f88370f761ff4206831b062a04ec16982d906060c1401087dd17fa065c3e2816b02d2157c03d4055952a0ce44d6838b003a297c50b8a49126604bc4bb807101c6035c02a8a6d0156277c39b83bd077e39f4180800511e623fc421885f106e103418982d90f9e351459280ad83fe07ec3d7836109d2052202ac9770b5a0ee454a838b14be285c524893309fe1c5c0ac80551506391c34f89df049e1cdc18083bd077e0b646b987ea80e30e2c03840ab83ee049a038c71700aa2a0c4ef8737159e2b4c3f540538472081c00e8a5f142e292449a893300462a5419c89ad071601c454780ab00a606dc0e081bd039207344bb8a790ae206bc63389df14da1cdc180808301a6033c1ae8141030202041f980ac819f020c07183010e6e0e2c002884710862ac442a88f3172e101c3a282d31ada351427481ff10f502b64ef8737151e24d46ce876f0ee2167c0d5864d010e06043f482e1019e1b1a041c3010e6e0e2c567810f105a2ac4421885911f20d7420384b70e89014e011820700e202ac54a8a8f067226b41c5801d14be285c524893304fa04bc120840913be215c1f587f7155223d43b787711a7e014c53681f7015a25dc06f851d02ce354418a817b14f20c0c182855f01062ad432e802511de05040b4405387d60e2c00e8a5f00a6166c4bb8a79023b037c2ab817a8157007452f80ab036e073453c81c112ee06bc4ef8a95151e0ce44d6838b026e032e39b8a5f159e2ac447c87eb1b6502ae0558a6d152a2a3c19c89ad142e2924499827d019625dc06f851d14f204741de83bf03e5047609789df03ee0ce44d6897701be0ee43b7869f0ee229b4547838b000a007452f89350b3e047c0cb809705da020c61d865d0cb22a244778d9f023a08bc1238717053e2a0c03585fd02d21ff446141f784da3774067411f81be0e2c50b8a49126604bc08f82ad081a2e6442b87f7155223d471c83151a7e3544181855f060a02263d58ab50fe200942d840838ee2167c49a80971b3a1934044808311de0dac14a88eb18e9047e4ef831f149224d449987590fba07dc04c8d9f012e09b447740cb87721dc40558a6d152a2a3c19c89ad0716001400e8a5f142e2924499827d015a277c18083bd077e07cc06980e301ae032c54a89df0e6e1dc43b78a8f126a167c0d587710b3e367452f85710b5a277c0b2876f0c9a021c08f809303c61b1c0c087e905c1047e54a87370d3e2a3c50b8a49126a24cc04b843505be0b0c5448205049e1d1416c88f30f9e1e8c2e9811f0f5e13a419042058cc2391c114829e83e70c0439b838b000a2b3c0878c85105a2ac416c884311f2023c69f8745103235b42748533011a0d841028266815b24d446583a30126024470d81270b4d02ae54a8a8f067226b418f80ab12ee037c1dc838b149224cc3ac877116de161453c85571c72043c42b88a9096210342dc82d30daa1f743a6819711fe1ff450640ab952a007452f83b9151e0ce44d6838b142e292449a893307fa04bc3b7877116de16842d28a7900a6277c39b83bd077e02ac06980e301ae02b40d5cc3b0cba19643618a89012e0204176829f041a08a410440ad93be0c0439b8a8f142e292449a89330c9a15e404380ad01321f3c3d18717150635c43f5411f8e6e34fc33285d504c6195c47940ad812e07cc0c087e9019d02ae1c58acf021e321455885550a920a0a038ca95015a04bc00e8023040e0ce44d6811f0382037c055838b142e2924499827d048205ec4ef855707d601c453c40ad952a0ee4097801d0046081c19c89ad023e070406f80ab14da032c038c76f0d76115c536801d14be0ff4097807118e902ae0b282ef071624d41fe80ab14f202b42ab817b07721dbc3b88a9b0d6e1684326808309aa06ac12c80ba823f008c1038339135a007452f8a17149224cc13e812f12ee06e44ef821d023e29e40e682250481047e2b882ef126a047c21781e309ba2b14615876b0b2e308c326424186021cdc1c5840910aa215c4218aa911ea0d6c1ae8acf172e2f8c3a281fb0c9e030429980e311b5047e6ce81b9126a1dbc3b8842f04821adc2cf864d18fa047a112c023040e25dc0dc89df077208745368339135a007452f8935044a034c06582418ede1afc177842f0ae22a7c26e8d9d0102060405d87e917cd08961df83bd0d9e292449a8933004609f46428aa5013210bc065421d8046081c19c89ad0372277c18087370716285c524893304fa00740558a79039a0874204885510ae210c55488f506b60d745678b9717c61d140fd864f0182038c13541b987d606e210ec023040e0ee40dc89df077e0ef419c89ad060200740558a79039a1b3c1c58a5f142e292449a893304fa2a6c04c8aa513b2321442b80e30e2e2aa46a28d6f150506e649a83a30c961a4c0dc420380c229d2093c935153e06ba038c935024e01c20d7c57105320902093c64309ae15c40d740fd8c8608a421e8c4080e30bbc26b85ab185603f2011c023068a01c2011c2390045032e28e8a788047032c536802312ee07044c7838d142e292449980710eb22a540938339135a147471e833b0405049e54a80cb14da008c4bb81c1131e0e3450b8a49126601c419c89ad0a3a29e40938a8f05ae080e33a840d1732215c10a8aa911ea0894472412792ee0e3400e8a5f12ee037c49a8717085e2a0c17d8679042e)) (q (ReplayFast.packedGroup 6 0x260c09b85b28257135c09d870b0252002c6e5812b08ce019428485c70b7e3a840f6413b8b3a143c0d185c6822304444f941398e1a04c44f741378e1230da098c525129104ae31f8cee824f2cec18c411d86a6047208fc50313fd0476291894880ab33846e289f90efa0154088c9490e1a3662066c0cd06d504365698adc80ab0d3402a40fd9a121d2a07ac4db0ddd033e14c894081970f6c70340ad85b20b4c3ff40ab8db21b7435280a681473544203840903762092044c1c7071a1032041c01f12c101ee0008a63003a259203bc3d306b60ad43ae407188f2121434d405b88f2121434e4055817200144cc4053868a26d2027c19d11c501061e182cf1a5d007e00f8709004100fe2b58de880570e8c042803f088a09d414d40238bf21b5a010c01f0e1a010401080d3003a2984501891f146a007c011827d025e26fc02780551b2a25bc01589df026e0eec120402b8eb2007414c83a300a606dc0e68a57161600ac26083ed07de2264004822701e9014e00e805507fa30440978053003a2954089805b02bd00ae015877080b70e8c14c83b9173633dc44c80850056016c0d685a680b7313c6f4402b85320e8c67b8899044e021470e8d9d0b3e00ac589404f803a26fc0108a611406247c51a801f004609f41fe8055000a304417f804f13be0eec12081b7039a04c452b832b199e20ec2a38bf4809f007409780d300aa36544b7804f00b6073452b405b803a04bc06989bf00aa36544b782ff01c600145018a350532013c52b807107720fb41f78ad702be12b4589885510ae0424117809905da2b0455484d3005a305c44c8a5b041a016c318825a80e30e8c14c8cf7113202140388af30252068c0bf407185320e8c67b8899044e021470e80770056053c589402b810a089c17687d70056282425188dc809f0e8c14c8ce70b360cf40278a4b07da0fbc07a814d029500860108041868a007a010c01d07fa007c5308055182201c452a851d0046007c00e8a6100aa26fc1fe8c1100e229540898b3113be2ae44168ac11b160ee43ac8a57161636745cd859f004200740db81c112de0e8c14c8cf71132002411380851c3a2c4c1768a0902561f5c0ba869511b9008600e83fd1822298455c882d15820bfc0028a5502260cb41178d8b078a0f0c558885910662aec41a87b7123e28d413e840d02760b3428f805101462b7c0208aa5011e000c0108a59102236f411b4071803e007402a89bf15722ac447c88591406247c51a8071039a276420483b907fe04e404c8a5d0efa1dc43b785a50d7e2c4a038c9bf0eb2295c585829080af304c47b4055803a3692029c77f1b55007e11c801e804b1a5c4f0401f80a6285c5248933004609f41fe8a95040e0ce44d6838b003e009453c879d039a09044ef81b9023a25da012c01f152a008c0298207067226b400e8a5f142e292449987590b5a38f401281b7038206f44bb81af13be04dc041402580a61e0c00f8a950046081c19c89ad0716007452f8a17149224cc13e82410812277c42b83eb155223d401280d301be286c4bb4025952a043418a401f952a008c0298207067226b41c5801d14be285c52489330eb2007c0db81c1037a0734200897714f238f40d7878313be1cdc1de8cb7125a2c9401280d301c6035c3d38055152a1cdc1c58a5f14da39f4180800511e623fc4218837015a2e5a02ac57119ce166c38b84fd16da2a0c25e84611a6e28ba012c0cb1529007e54a8207067226b41c5831f142e29244998759003e29e402a80df0aae38e40878857081a0ab401288ff170a0c5441a87fb165e090c5064025855a037c1c588370ffa0c6c18a8b2f141a0c0c012809f032e351202ac01f14f237e4011820700a60ff400f879d12ee06e44ef83bf077a2a5439b8a79067226b41c5801d14be285c524893309fe015407180d700ae2f8c2aa85490e2e2a0c6f5841f0f4e13b4109894c80af035c07183010d9e001400e8a5f142e2924499827d11e623fc47e884310be20dc455840d172e2a940548527145e03f4541821300ae11c45b28b8106c1015e3d488430f4a1f441b087af0b9a2e0202ac4ff077e0ef454a873700a60ff43ce86cf14f2008c1038339135a0e2c002801d14be285c524893304fa2b3c0878c85106a2ac42a48aa50a4e1edc47c80a3145e04ec07e810915fa2a0c54485cb1bd6023406384ec803f2a540118053040e0ce44d6838b063e285c524893304fa1d642d687831c7a015406f807b14da01c447f8d3f1aa2022400f840d1732215c42c8aa91c721f9c18a855f02760c0c182858a803f24cc5248a17152a0e2c13e807111fe34fc6a8808901be02ac00e8a5f05b2033c0cb811101be2fbc18a88350ff605a40b5851f092a007c43c87c300ad044654a810d8dfe39f2044c0df01560e2c0868111019e10345cc88570fee2aa471c83150abe0c0c044407181be02ac1c5885f00e234f420640cf85a60b643ee407b9266292450b8a95067226b402a80df0156277c2d683b90eb213fc2cd81590a1e1a7c084807a81570e2c56783bf021e3214558855f0a9e0a0a03dc4ff0b5a0ce44d6831f003a297c13e83570e2e2a541c589331492285c03888ff1aa234fc46f80df003a2a0c72387eb0e9a239437f855f110e2fbc18a8879106a1f2c3fd852900f6117c36d407b85a60b643ee819702d2007c03d407181be) (ReplayFast.packedGroup 6 0x1a1c14e45b1803e264a223c7a70acd09462238250839b111c0e6418d888e06320d5c44703550676223819c815b111c056402f888e00ba0acc44702b1028e22380a2820f111c08345ad888e2ad2016c447005916ae22386348b53111c65b42e5888e0b922d3c4471549167e2238b6a8b3b111c675459b888e201a2ccc4470ffd0b6e22382da8b2f111c7064595888e37aa19ac4470669164622388248b17111c5e84589888e35221ffc44707fd065622381948b03111c3e343cd888e0f322bfc447160511ce22384728afb111c3d54577888e21822bac44710f115ce22387b08ae3111c3e7408f888e023a2b7c4470f9915a622388728acf111c3d64565888e35b22b0c44711c9156662b8a5e8a9f11e425744f588a213d208fc78d023d14f6241850a8a5f12640f583f08a530aa42334513892e119a288c477095d142624e83c08a0b0aa42854503896e02dc25944f98906331227ac4710ead126e24b86f0847708ec224446988d611a424d800e89e3120c3b644e9896612bc0d381eb09c3025c17e82950ddd137e0f484ae81470e44051402d8e4e00b226ec3d10bd501d6156807483731cdc0dc408d800a02321f4c67107d1039604880e482771c8c09d41c18e4607021d0c4cf074108f61c3823c86cb1e141b244d98c7230f20f8c5ad03e1135e2d6857e89ab16b42be44d38b5a1e72268c5ad09bd13362d684e0899716b42d444c18b5a169a1f8c5c707e112e62e283f0896f170c1f844b38b7e0fc2257c5c907e1079e0f383f083d707ac1f841d783ae0fc20ecc1d907e1076e0ed83f0895316541f844a58ad20fc2250c56707e1127e2b283f083d307a41f8449d89ba0fc224cc4d907e1125e26b83f0892b16ec1f844938b3a0fc2246c59f07e1122e2cc83f0890f165c1f844838b360fc223dc5bd07e111e626883f088ef15bc1f844758aea0fc2238c57307e111be3c183f088cb15c41f841df83be0fc20f1c1e307e1118e2bb83f088c31e6c1f8445f8f1e0fc222ec77b07e111663cc83f088af1e1c1f841e583ca0fc2229c77f07e111463c983f08897129c57d4449855208e2223ca4906a629241a8895113d6000400f8a5086c72eac1ca81f4829700040a542ed87a20d8a0e6c1cd0cf90b7e17682df012d059e18083810e6e00145f1810f149e23cc560884315ee059a057c0af077a060a1bccb5b0d5d063639b8bb903720de40c680ac888b0c5418980db009510f613a8685054505a6035816882570c1c095443989421274236442f9b82025a1f8c43913e629e421783f0887708743b7443986a229e21cfc397073d10d61c08aae885f000400f8a7c82eb0aa40ba4429843a1db2210c44d0bf5107e135879105f21a0414186e8880730745c38237021632a21fbc3b706d50fce1c98d0e87e30d4c4ac42cb86a20d4c4fc895f0002007c5494277872e3642096c2770259005600a8271053238ca004c0090595064e004819281cb002407242238012088a1f3c00917410576004815c87b7002455143d380122cf21e7c00909050f2e0048b36879300241f943c780122dca1e0c00916c10b8e00482e285fb002417e43bd80122d5a1dbc0091671025e00480968037002400d439f8aba1d321c1c0df06ef0e5c55c43658d7e0f8c3b940938be6024a0d6ce7903590d8e28281ac86af17cc74c43559bde06b21a6caf503590cf637a81ac86771cb40d6433997a606b219bc48703590cc66a081ac864b144c0d64321980e06b218ec61103590c6e63281ac861b31c40d64309990606b2116c22d03590c0e6db81ac85e3300c0d642e198c206b215fcc2503590af661781ac855f2bf40d6423f847e06b211dc23b03590aa622981ac852b1af40d642918d8a06b2142c6c103590a0e35a81ac84d718b40d642638c4e06b2130c6330359096631781ac84a718ac0d6424f8be61162126c5f30d8d09162f982448487184c0d642418c1606b211cc60f0359089630481ac843b1aec0d642098be61b2a103c5f308ad08162f9864683ff17cc22840138c4206b2008c001003e12ba004c009127a00040ff891a801324d40098009002207fc452801f06a6243a0ffc351126907ee33f86e683f30bac20b41f786fe33ca071c0e319f9018e031813e837b1cdc0de41f3872a3752014c73d005107b62a88b48839b012c43941c986020e04189409389b6024c32186ef1b6210da0d6ca89035a0d444fb41ad951200040d641c58e6a15243a141c18e7a2c120dec3830f1106ee0e38389081906e61ae8ae70e8906be0428428835b2a341a9801f12b906ae3a382af0e89068e091813e81af035c353419d8da207120cdc05513f500be4ee802f033221ca05cc0050a162ea42d080b8832f18f472a4181806e1294225417b800a0c0439e87ae82eb04842884077865a0ca40cd811a805301dc0148b8f06ba1d7432a81fb01822e020b3c07700520f445c38c1d171e1d7405f81f91721056669f8d510f2e2c0c4128362829f044c221414d845e12020a5c01d003e0526531870d152d01365f98b890e06013209dc73d119904e63b781378582197a08fc78b0eee047a095c7370f5d01564fc8b150c820152088c3950b65015602a813913d10156386834513f204441a5899913de135c4a48055123626d417f851913e21c2438589fd13ea04ec5d0830d0dde1964095850f165a16544ff8c1b0d26))) (q (q (ReplayFast.packedGroup 6 0x2d1c30081290906121c21484af05f60bda214c0b3016a11ac10382bc82531df41a88303092e18fc5a3860101220d4c385870d08521dc41f883cb0166126c235846d1b96081c287800b066604a2300c097091a06941f845d5929e0074512442b8856197a181c6cf06a2015400f8af106061b3c1a88055003e17541a98dc6885709bc04b4379889e0bfc2e580050eb20e1c10b823d157e20b42158ac11176180419585fb046208cc08b83788bab1b3c1a88055003e07fc28b83530a7a255a0d5c3531219004600c801081ff03fc52c4011802e003c00888c481ff06ac4fa40af815e03fa13ec27d0c0501c613e807089db175427646218c4213b22fcc5f909d917862f084ec84e709cc27640ff81fe13b22ebc5d709d910f621e84ec802b005427642df85be13b215fc2bf09d91c1e62284ec86430c842764331866213b219ec33d09d907e60fc84ec835f06bc27640cb819613b202dc27d00b51c0e62a84ec80130024276402b805613b2380ce1d09d9009601284ec8dff1c7c27644d989b213b237cce0509d91b4e36984ec8def2a1427646f584fa30da14cc29909d91bce71d84ec8dd739242764031806213b2111c22309d91b9e46884ec8dc3240c27643db87b613b236eca2109d91b5660484ec85c70b8c27646cd977a13b2365cb5109d91b1e59084ec8d8b2d0c2764081810213b203fc07f09d909be13784ec852f0a5c276427584ea13b2343c68709d91a6e13e869a810b0214276427184e213b21dac3b509d90bae17584ec85470a8c276429f853e13b2150c2a109d9021e04384ec8d2f1a5c276429d853a13b2152c2a509d91a0e34184ec8d271a4c27646918d2213b21d2c3a509d9089e11384ec843f087c27642ef85de13b21d5c3ab09d90e8e1d184ec85970b2c547402d877200b41db424d859209322cbc0dd18a509b613684ec856f0adc15c8480809f067c027429b853613b202fc1750552019c130823b00be0f4a1d9c3b309d913ce2cb82d30acd139e18387ae89c312a425b41278e0213cc27384e50a62049a129c49704a61382360c70912c11af623784830ee51aee3d181be8d1b1a3427646b5872224344a5866d0e9a23fc39c834505ca2512226c44d19bd1a9e24b86a68b77137c29f83f0839316ec0e481670a92184226fc49709bd1ac639886790e951ab625086ab88e219322ddc2ff0b75184655888f9105a210c56082ff0e620f441c08be3086a2e1c2aa819486c719d41b144238032003c00b842283df07bc0e441ab803a256a083c38f13ba06ac39a81070b1109664ab801d14a908e61548259055e184411c4229845213b2354c49708de12ca353c07d07e11a9618383d1171d190634a89ac8c0715446ec87468c031c9c56088bb0c06180434f8caf1ca10bce17984ec86071df410e83030c821db21ccc39909d91a862ab8d148bf31a0c2fc469586a226640008695136100ce01986848d3b37f432b88548d0b155c3424695803e1ce2345c3ed06d11a160e38afe85770aec3b740cb8732032a1d6c3ad09d919fe55888f9086906fe0df81cf0ae104161a88a5e806b00d4082467d822608e411786048cd7149c4b046538c5a272a176c73d05d917263678b230b9113e623784f88ca3194c328466584c20c6a32bc8bb15822a7411983c31ca1193e1e2832a85cb20dc42f83890b5612ac6fe83c505c9192e22887568c8f178c66385cb0d6519062418454833b06a469f819c8c771ccc39a856886170c2c73a42db8db20b6c36b4181830211b231ac26b0ddd00a60e48029159d18ce23085c285b702a416d43658f0a0d942e884b88b6311bc15e423b84c208ea29cc46f087514c6025856889db263c1a8853109da260a298c94106a6263a276c0010b61031e063811309d903f6298835d0a6614e407e4531908e210c43d88f30a621d2a1abc79106ad18c603284db08d9039626d80e48c5f12a42a245c792c2171c4fd462d868625842e3833f13f5171e000801f152d0d7e321835e8487121c25084b8835b06b410e825308aa090a1afc0670b8d0d661ac86ff06bd189618086248c571184547462586fa2f2a0f3ca2f14da145c52f407d83ce076404b402f91ea01f401743c98c4a165a0d2c76d0ee20f241e382c9034918a624c83f08c4f1264257462585aa0b3c2b34621874603c467b83c707da0fbc0ee886c8c2711241928611845e0424302460f892e12ba306c4611c51033e4a3893f019e1fb2305c57d15b109460268667155222cc47a83131ace348412846078cf2181a304c3b7082d181e10b804c8c0b00145f445ff979a259203ec6d100f9126e31f849a8bfb0f9c37645f98d6e331424685d48bef04241574107820e38422f9c3b706d1124e2438428845b10a411684c083b7076c24983f081270bec04945f18c862d1a2f5c64305f20bda016c0990059179e22a8224877f0efc68145e185de2e722ebc21d0679175617186ec8ba70d2c52f45d183b607ac04b45cf895212ca2e4c6430dd1171e24b846a846b2af411a45c58e6e2b522e1c64309351706032825a8b7f0f9c37745bd982e20cc5588abb11f22ec42f445bb872e155c5274305800a012c2ed83050f5e030c18a40af82ae02ba294c49704a60aa42708529095e11ac5ef8d9a89c311840f581db09c103560a280d502d516ce43588a083f70a0c0fd4433886621942b4427384e6) (ReplayFast.packedGroup 6 0x17e4341849d026e025a0bdc07b0c5903fe03d8335029227ec24380ff02f6258400e8a5f093e1aa20bdc49700f60cd40a48127090e17c435340ff80f60cd40a4812700f203fc52f413980f6171a07fc49f090e03fa093c07b0d9e118419a8e3c80f301ec517852512c201e41914093869e0cd203cc07b145e124c0ff853d1d1501d603d871302721b0452f8a2300ea052409c86c10e2601ec52f807908be128409387150c821b7404989df06fa32c441687111506125c25782530b9605ec27185cf14d9024e03c84a1024e1c5409c864100f61c4c2ac86dd0e222a0c10b8a5f01260b8459f813d07b2272a049c45f00f21284093839d0eae19840e884970dba1c54320807b0e222a0c10b807510662aec0f38b95073a185417c80931b1a0d5c16185f283cf117c09381d10e2601ec52f81390d821c44294872a83a304e4360807b1a7106f61ce8608834b038406f89a08323122c576413980f6117c03c84a1024e1c4c0f484df0526079a03cc079024f01d40a4807b066901e622f807b00f2185434782f9024e1bc451784790c9a3a3c20f41378d7204da03cc45f00f21a04389807b14be049c5178525069e1b02093c2f90b8501e622f807b0d1e1934238807903d2153a03cc07b08be13d41d48641073a277c6fa813d06e61b0406f871314be11c436e807b08be1c44541821706020c644198abb00f220b42448933142e01d40a48525024e153c517817b0b96094a03cc5cd0cd2179203ac07b00f201d4243868e80eb04e403a845f06ca14243b8413980f201ec250868e80f301d422f819102721744257819108be01d409c85d1048601e403d86aa832301d424e83c108be1dc4246842e82730ba4623407588be01ec03a813908e211e42a7819100fa1b0400f89fa83231afc15d86ec827301e403d864d08be121c25080ff896e140c0d2407588be01ec347848709421c4c35484b314be28bc36f851700e901e622f80791989022e00e89fa80f31a0435b845f091a17f4246868108be127409c809680eb117c278807b14d900ce019803b92be01ec4b0403392c619d416b894b121a1bd4187802f10ae2364697840d032203fc47f8837104600f4368803b0f9201d401984b10ace0acc15c8079097e1b6a03ac0ff11fe20dc01e894b121a1b4401d887f100223e4446882305ae00bc42b8d2f081a064446c867509de022c0e885670aba365415981f509f60a242488074811703fc47f8837007a252c48686d10076205c41182d7005e215c20688d90cea13bc0458dff013a0a34144820f0caa09a45678b3317f2156207fc2d7121a252c01788571a5e10340c888d90cea13bc0008d3f0e9a06f40d48199073e15f423985511006213446981d1011637fc1eb86b31cc2258438580fe805f2aa4017432386462c521d5c0050e46265214dc2df044e0a6a1bdc00102910cee1138700866b00044fd40af8dfe02ba199c3b706d90c3624b85b08607124c0a442f780ce190c18682f1855205d405c846885c711cc40c42e181d60fca15ec1df02790ade3848952833f067c16d429580f60b2a0acc5470aae13f407dc0fb0279028e42c88f91bfa1e5c0ac83c50145052614a81488057040401542ad875604f214ac5ff003a22744ff42938942138213ec17508820ce2139c2211681095e68285668497119409e41f58e0a1bf40fa83148477094c30741e583ca04f2116c2b70db20aac156848081eb190c07a41ed84e6092c38141ab809604620bac26100ce08ec0ba83d283270a5413682e0827b04f44bb418b859201f209ec35306a224fc4b6801f000225ea099c2ff022104a614c89d5180a1b4a086c461093e12a425b85d10a1607fc178409b878a0f0c17f85a7021a0ffa03dc35301361b3c1a880550e1a01ea08cc5951c2618ea083c1190c9d02962ce810681370d4c367835100aa04a4386809b0baa007c6f0409b81361c2409e409b86a6026c26784db0d9e0d4402a877d02660f1c052413d86961a54180835306a21c34367805503021cdc1bd81290136133c26d877d014a0ee400f81ab1296255409e855111e623fc087884310be20dc07680dd0816102419a8b96814b310c3b7877100221afc2d1809681370d4c0f686cf06a201543848193014a277c04d863f0e1a04a43be81810e6e0d2c00f8b470d2a24344a58955012e154413e818b021e23fc07680dd10be20dc01d83c883271df404d83c70876064c3b885a5040e0d4c367835100aa310c2d180110c7e11ac23384a304ae1bc20f6c09b0c7e1c343be81ed0d061a34349822d078e064c21d87710b46169400782071b96119a116c35313be0d2c34a830106a21c2461f81ed0d261a3434186610e1a001404d863f0d9e01543be818101fe004439b852d086a2d1c47988ff012e210c20e88370316168c5cb8beb0ee2084c6ca801f03560ee44aa859706b907b63be85e08303258c00e8a60827b258c0f68954813701943be82bd0ee20ee4094863f01221c2c384822d0e1e1a5438686cf06a2015423582070a1e28ec0848333071604f416682e3080e215442b8ac1155223d4471809b138904f623680910de206046e5813d05250af63be870b0c7e1c3415e80b3016a10a423686ef0de216846e584a30d6e003a15ec63f0e161c3417d80650303060405d422d843a0c6c15e833b045a016c171412986a21df4181863f092e)) (q (ReplayFast.packedGroup 6 0x6d60a881b483af12dc28181d7012d04d61f38134877b0f2c21741f183c60ef20b2c16503e105fe0b284d682c305940b0410382ca040a09ec17f027906160c2813c830f061c09e4183830604f21dac3b50279075e0eb813c83c7078c09e445d88c604f222bc4750279114e252813c83a7074c09e41d583aa04f2040c081027905f60be813c810b021409e40f981f204f2080c101027907860f0813c83bb077409e43a7874e04f21cdc39b02790ebe1d7813c81e303c409e40f781ee04f2043c0870279113e2bc813c888b15ec09e415782ae04f20bcc1790279054e0a9813c82a3054409e417382e604f20aac15502790fee3ac83fa88871d6426542098eb2082221dc7590d9105263ba8148886f1db40a444338ee20522217c76f029110a63b98148883f12340a4441988ae0522205c45302910a16142814887e7168c0a443ef8d8605221f6c3ed02910fae1f7814887cb0f940a443e387c605221f0c5a102910f7e2d2814885230a440a443d987be05221ebc3e102910f2e35f814887931adc0a4421d843a05221e3c76b02910f063b38148877f0fac0a443a98f0a05221d1c77902910e463bb814881fb1cd407e402f872a00ba1c5c3910d090e2600485bc83db087c0f6438787021712186c3070619041e394810686f710642194375872e110a193c3950c0d057e004815e85f7002425640f585f603d20fdc2f90c65004e00981fa85eb0bec21b42e98012305a15ac07b08f900e631b8038845701ec19341978456065a14cc07b0d1d083e1a8801f803e27ba0fec0090a8e127c2e280eb003d063e17f814b0012001410784b510aa215c5608aa9005e0cac3a98ab8815b0bfc0a58009000a0eec39b81fd10aa02b42048cc9031e211c41e832a83fb1cdc1dd82ff00120014560884303fa0cac0628b78814b002460b8ab110b237f447c883310420bfc0a582d7096a0a344e983c5013a02942cc42578012305c55888f9105a210c56082ff000a0eec39b81ef16f22f8419585330ce606520fec30d166607f2051c55d01d6002413d8ab10f7210640514033861e00ca0d7c2b5172106866fe8256830328bc03d8a2c81b3157c17a40b5926601ec49740b3890e0522018ca1700f6284a004c03100121c4c057c01f01230074360403180120e2409e8375070e0dcc01880910102277c05782750d0e0b7c15040af86f60e1c1ba8389027a002401889df03ba020454580af0af61c2432640af870e0dd41c4813d001200c44ef862103ba0a641b987090da500c61ba803113bd00fe22e814880630e2409e838706e600c40a8809705d20dea018c389027a00246f383c706f500261c5800900570d4c54a4009871204f41c383fd187e0a641c58373030213bc06c80af118e0214004899f04ea00ac04a809102a22dfc1b6817f078e30c2015c38707fa30fc1c5818109de0e24004899f04ea04f41b9829901b202bc4638085053500261c38389027a0ff461f829907160dcc0c080d9015e231c04281af030e06841d180b3016e02d414d829901b202bc4638085007e09d41b38cb3001200c401543a38532060406c80af118e02140c381af03420cec04b40d9820203dc463400980121c1c06c439f8702297c2ac85510b890de607480db0b590d962e581770bca17a45178615084a144a1b1c217072a2f5c56986b086b7049c26f402995ee210c1808381000a00a20f4c127092e07a42dd40338e12007c320801d07fa0d4c01940458a2a01da01ec03d0da2375c189404380860114302891286af0dd41df432386ce0a6a186c3bb065101fe04882df00fe089c15240f381e6159a155cbb506520aac0df401f803e297a171c3a30279007e0008149003e0b8a174c26d0d150b8e1a9895485c309d432f42bb88de052215cc0050e6e0c0420e42b39a121d12144c483029102b639b885511e610242038747086a02b42a485648507156c3204253886a2c5a0c4c189027907de60e88f103ed090e39887de84770e641b442358cfe2b3a0f3c4a907e1077e230823a83a303ac2ae83971c7106b62b6813c82f715ac09e413985060cf2041c26d0ba207e2010c2ff0e7e24cc50b85d9066a27ec07f8149151e391c010812913be020c10b8bd7001a0b5c39083630b7a20cc1e283c313a61cd4399848f104215fc04e828c82530bfc1dd8435031a16ac47f408393f60cd40a480ff151e020c39f85d91c8e0bfc4998a17027223fc3a68547025204f4051856115621112094c3a303be04a209cc2ff1266285c41b82e5062a04f406983a30532077c31081291182129423a8085001e248413a829a826f0d6c1ae8267028e0b8a07fc12700f60cd40a480ff027204dc27c84830c9a11e41f884b300fa129c35f86ed07961af209bc07b0ca601ec09c817b040e04dc1af8a2e826f05ec07f807b026e193423c8a6d02720cd40a489fb000a049c03a8a95035a1a4c0f388c3106e074404a86bf09d9079e30c844f0b9617ec34f82ef0dd9074603e807b024e153c23b847514be09ec09e41ad842e08d45eb417b81fe01ec09b864d13f60cd40a4812702f607444168ac1090208bc0d641d1847a1a4c2eb417b80f60cd40a483b90a7104de03d83350292049c35b8cc5091a0f9c09b826b061a179a09bc12700f60cd40a48c4307723314246893313f604e4536817b1396192450b86cf040e0d7c517861906f2) (ReplayFast.packedGroup 6 0x28c4ef811f00ae078c28182d50d3e0fc422984570baa12f416e84bb0509096614b836f00a5032624b83170b85008600f801d0192102c4b083430692272c54a864100120082064c36f01920d1431640c984b2032400f419980120ba43688d87033214c2064c01d128a24344a581a912c200ec1a5866d0c82002409480a301910dbe1a1836e84330d4c31640c585c608640628096867b0cf454a436f80560d24320800906a60cf601089ca85ab078c314411f8512015c08f84328423087419e41cb8e261c3454a407d85220a1403e80970d5a189a04ac0950395062e01f828900ae12dc0c5843283531b044b1419d843203141088188823f0b241f5809681930bfc00484e305aa084c10d811f105a2ac456088f9020e06640d48d3f0afa16b43f880dd022e032208fc21b042619b417f80090da2012c0ce88f311fe23ec560885f110a041c6fe856705b210342038dff0772047a16ac66d00120ba41c48ab111f213dc3a6408990b223e40448e5705aa0ffa1b0c3ed07790c5e00884b28397107c3534195898e072c0c6c36116ca1e92056c3bb02960e0439b830104ae0634056867301da2fac598810f105a152c421819480671c4c01942fd88ba00fc1d38757057a01d425b84af083e161c24c869b012e0fb432d429795060bf44fa814b062d06f632c831a8177055c1218185076e0a5c1b6406589420bac06585d103f206f463980b10932019405d436387e6150c1ed824307c6105a192c45d06490bf61a88a828587113c043818882a30fdc0a88096844b078404b421987d60862062c3ed01890866171815106d508460408096818f0f8c06341fd851210ca0bbc3c90cbd056e1658a830c3a28ba07fc21d085d03f6112805708a9031e10e83a9085d031613683688117092c0f2815b0311015e14484368023129c03d86cf024e0044326865900ae03fc320808b145e10dc1448a6d0692147c01d408b80f6049c25380110c9a196402b808b092e031c0628428818f0fac09a40c5883e04d2045c9df018a125c330854700ea01ec54a801104562a0c15a81fd13f60e3c39b874b11fe217c4798ac100ae129c3268659024e24cc367862d0c860dbc09a89cb0dde172c04a841f0e4e0c1c1dd830d059a04ac35380fd065608cc202803b0116031c2d440c58cc2151c03a807b152a00441158a83056a07f44fd838f0e6e1d2c47c88b511e6210c5608057094e193432c8649024e24cc50b8a2f0c5a0dbc4e586190b9605dc393830707762de42f18211043203f419580c5084e16b20fec1e901ff015c03a807b152a00441158a83094e193432c82b5024e19842a380ff072a085c02d87b5145e18641b7405780ea01ec54a801104562a0c15a8547066a0d1c32083630ca50046093807b00220cd402d84428023114c29f812700ea01ec54a866100ae272c1be83af13f600442198641077e07f44ef405780ea01ec54a849f14be114c29f8127058629b421b843300220ee4320839701d6015a161c53f024e10dc03d849f14be13fc29f81270dbe0f2c1f8807d06ed07a61a3864083b72ae4329405b80ea01ec54a84610cc2151c36784970842190402d822b0c6e1c5c29f854103d2297c2ac803b070e14644ef8a6d03ce14bc0ed85d1076e0bf437782c306e1016e03a807b152a1084320849708c219842a386cf089a150424f805b03d2297c2ac803b070e14644ef8a6d0732079c0ed85d10822389c09a444d80f6129c326865907dd110e03d849f00f2297a211c07b0d9e288c01d442187de00461a383490cb2129c008849f0ba6022e03d86cf011600ea1f1c3e507c6025a1f7c643092e1184584436f84d610dc2178495036616fa181c2bb06060dba1d7c2bb086d00460088c1a86fb0f5c219437780f61b3c1bb40bb852e02ea1bbca6d0a3200ea1b7c42304490cee4ef837d0c810abe2338d9b08d504c615781310a090c961d7875680a7014c4fd415d8512143a058c36f0a8612e405886d505360572038c4a1066a0e743ab80710583020c11d427187d601ec1f68097077e136c07a82f50d960874330868915061c5432082170b96019426d89cb0c8208f44198abb181d090e040818484731614084832483af19b43a186170b6a1b5a0cfc6a311e623ec45d8af7110a2a7464a819f18ed06c61718271002a055c1b74191898210da098c1b10885014e029870d003d047e34f842e823b055437c405588421432029c05313d22c540984053823a0154029406180ca126404080ba80ab0c7c38489fd0e1627d41a5899900aa279448c8191023e01844e88c3f03ae0f446bd81f191e623fc41b802883af1c241a58999063e064408f8061187e274402a870b13ea27f4336807b0f020d4c4a480e718d614641c3882d13e2151c5608239051209340eb83ef086d047e02a870b13ea1c244fe866d0696266400280eb023e364c1bb8353105a2ac44a48ac1117623e428c8763165627c414486fb0472119421b8617089906461a5899905fe015438589f50e1227f432282170dea2eac72f882d158208e44f883531292118c33e406185c601841b5836f05820644373808708ae07c40c2419188a615140c88e7b01650186171815102aa055c16f8015114a0184042833b012e078c24c80ba823f0d2c4cc84ef023e1e0412189fc849b10dc126843288cb0a242854463855236ba22fc41f012d)))) (q (q (q (ReplayFast.packedGroup 6 0x20dc25886d106a6194c50b8933011f0ba402581a080db0a5c00d80530e4a19040368557011e1ad44b0408f8cda00242ab874d11f222d462688ff11e62b041a18e6d00860b92036c2970e4a1904029801b001219b40268213043608340f584ef0206252c486896102ba277c06781b1068a2514036894f011e23fc42f84b10342012c05e88c5010a080a047c90d129619b40e2874d1a9e361c2d68547017a13f421f88c480db130c004866d009a084c00282ff0b160b4c16c806d03fa23cc47f88fb1582217c41b88851a0a068418a86d70ae2023c406804b0616234c06182370c8e19442e5842705661cd42bb41038432014c14b801b03d604543928641001219b40268213043613bc0f189df17c223cc56082b90086040a0f1c0fb052e014c00d80090cda013410681b106a6285c5178067037e151c3a688f311fe2b0442f84b103c602f4460808514e906fe17180fb02c1045614b87250c82006c004866d009a084c10d84ef022a277c5f088f30572040c1a98932822b006c0d883530ca624cc50b84c308b60a5c004866d009a084c10680050d9e162c16682d305b201b447988ff1582217c41b81a115722034025830b017a08bc11b88c1040a017412d406d85b20b4c004866d038a353c08c8d8707fe15dc2c8804b037e045403641fd917222d442f88f91a0a07146a7859083db0d5c004804b09e507ae33687250c82002400f8d3111f622145c988f9116a313447f883710be23cc560804d0da2078c4868961009606845fc41e386860024021804b034239b20eccb6502d906761c883a3151d062e14282e082c302740ce415d809a04a610d8213020700141808737086a23cc47f884310be20dc66484b1062a03bc06180c10b3502760ee80c480af272c03d89c880430a44217401b80361c4c01084190036015c20781fd0139015e01084190036015c0fe8128813b0d3c360835101e9015e0108347003610643898103069e1b0419f835100ea0ee41ec841102ba1d5c0b0828900ae12e432c809c82c329b432089cb14be0cec23f415d80420f641a3801b08321c4c081834f0d820d4403a82cb052e11744ef81a501ea015c35686410c4a0a12081c01b00421064094828903fa0f8c0818502829f090c64981888207106409481fd07c60f941ec83b9075a1c4c1a786c1067e0d441a3845d0942277c08181610eaa01fc22e86ad0c82272c52f81ed06fe2be458083ce82530d3c3608351197d03d66468a6c813b161c34d401b80360154010407d85d604a202ac3511529006e01080550036106421940558042006c1a883b907c6062c02a8a6d0ca6044c1ec89df060e1cdc1f181eb07720d1c207807d0c8220ec1c0814f08fe23dc4228a5f01a60d741258141030501561a88653068e190404e805506e9027620c8023145e32641258502803703d40c5828900420a5c1a8801b0cf229b432983470c820e5428c82ff042e297c56d88331576147c517809d040e37cc1b282ca80370a2414b8021031603d41a88a6d0ca61ca40898933083e006c0598419068e04a4320839701be146417f838314be20b44198ab115822aec47c832d02ba277c39b851f145e076404b809d0b9608c409584eb03c60b2c72386171b760e1c2f1821b0abe218a0f1c3cb07dd07660f58499095e151c2f58e470e95057620c8399058103d601083d913be1cdc1f181eb078e062c144841902ba146428f83510ca628bc52f807d093203d441d84af1c8e23d42a3824b070a1d2a0c5c02102df0d44124415d86a229b2094c1e5055a105a083c285085d027620c842f08660a44142841f0166174404b864d0932144203ec3b907b2356c5a240558212044c0ae8a6c80470a2420c852f07c610ca010c0210e26096402980230296158a011c25900a6008c320803f8696052c4b04023863e0084029829700121c3419e402180460084029801f003a1b041a98075059600fc14b862d1396015402b818b0d5a0a147308b1680ab0084029801f003a1b041a9862d1396008c03a82cb14da2c5c3948933142e0b5c14b8671003a1b0400482171cc208f417f882d10662b044108abb020e0a1c14683e9145e0154039806f00fa0ee4194832b0562080408b844680fb00fc219842f083e01f202ac297047a2ac442c86c105fa277c5a6825f013a1662011c02100a60a5c00f801d0d820d4c03a82cb007e0d241a18641000a002409480eb139609ec41688bb00460a2402b843303161a7c1dc86ad11ee0a1408485cb0c2e0152011c01d0d820d0c09483490c820d4c4e5827b105a2b044998a1700ea0b2c5368517145e076413d882d000a0bfc27185cb0f5e185c32b8ac1020e2ac442c80090956008c2b985350b05008e13d882d000a0bfc27185cb0f5e185c32b8ac1020e00240758517156221644198885157620d456887fb112212ac2b9856f0ace22043e280230cc619bc2bf854d0a7605bc2db84fa8047185c2e584e3000a17942f1804b085a045c2648507004618120ecc353007e09840f1843700fa0a140ec86ad096d078e1a4864113960bfc002803f083e01f421783b9065208bc120412980ea00fc1da845d0eae1a1c34b87090c9a02cc2a2815702a610dc219824d05220fd208fc21d0c69008602982970042096400f801d12c20d2c1a286410012007c00e81a9007619b44b0840b121a252c14489450252) (ReplayFast.packedGroup 6 0x17c4ef83bb00da22dc1188a6d0152042405780870c9a0f8428740af8692190400480af01a601745f5821f15620a9442c8b1a815f06240c381b703a6050420482df10aa0a84421825d06b1017e0d8805d00bd026e2f68933142e185c004869d076a1a5c326809b13be01b411888b714da0f8460980a987762cc40af80ed01ba1aea04dc1b100ba0582005c3490036190414b83b50d0e1c2450b8933011e277c036822f0a4228bc033809b0eae02bc242805d00160f3c45b8a6d0242309c09f83c1034e0774215400b801602140c4818703a6058a04dc01b06920ed43438709052e190450b8933011e277c0368521145e019c11788b714da1d44054809b015f087c381409b80ba026a054c085044e0a8c152865d05be0f7c21b409b879e14545368121184e04fc0d381dd02fa0b7c04b826f0541023e1da81b1011e04741e7408f810a089c366405f876a058202cc0070e26001c02987250c8202bc00f801b06a6017c02c407782a6151202fc01b050a017a036c3bb0012001417d830d039e20ec5608aa910aa0ba436881ec80bf148428a8a2f0cca29b202ec0f901e2230202cc5210a2a28bc536806704c20bc2024c1dd03a6025a003c0530296001c022c02b12c5001e029801b052e017c165829500761c9401880b50ca6190417f80050012001c00f80450092198433386770bbe0c4c416883515622b043fd885911f234146a985750aee16243f9808f08120eec1ff89df013e02f42ab8ba7165d012630a87250c820a54329803b0092016402e8159084a0e2202cc03b0302019c392864100120a5432980b500620b2c177874d11e623fc47e8ac110be20dc45582e91572083410d821300ed012639286410012001414a865305fe02d401880490aaa155c2a4805d06262ac455488f91b0e03ba024c7250c82002414a865305fe1d3402c8cd8808b001c00f87250c82002400282950ca60bfc05a8031007602fc3338677008a151c2ab85490e8206fc2bb89df0776012442b883b0b12023c204404980122aa442282e915722de406081cc808b001c00f8049017e19dc33387250c82002414a8653016a00c401d806d11e623fc47e8ac110be20dc3fe88ab05d22ae4106821b042601140e381bb19560de404d80a9019d01b616581810c86019c33b86670cc2007c00482950ca60bfc05a803105de2f8c6a987470232277c23986fb10d2234c05e81c701d2083410981cd04b60de41178e3910ae20ec45e85890c0a045c03640e986262e2c41a837b0ff603a40138b2e817b06fc227817b0c9a0f241704049817e19dc33387250c82002400282950ca60bfc05a8031017a155c2a487410ad2012407788f311fe20dc18282e8809319dc333800505fe2aa41288ab90bb601240e640ef8aee215c41d8589011e10241ff83bb013203144ef40bd817e19dc33387250c82002414a8653016a00c416582ef017a23cc47f88fd1582217c41b87fd11560ba455c820d0436084c02281c7037632ac1bc809b098a033e04f81d8817b19dc33380090ca602d40188d53017a033c71c825104260de2067c0091aa615f44508857115234142c48cab07fe131428d85930d4102f65f189df0012354c33b86670cc2194c05a803103620b8c067820d039a0a9405e80db810a2302067c0091aa615dc00282ff04a2215c41d8589011e10241ff8099018902fe392864100120a5432980b5006200ec16582ef009a083410d821300ba1d3402c88f311fe23f40c08ac110be20dc45580670c862ae403bc25b008a08bc1c58cab01b6181404d8aab0152225435085010a55017639286410426086c1068009052a194c01d855700ba23cc47f8ac1106e011455c405d8aae03ec2a3825313be0b8c0b040598e4a1904109821b041a002414a8653016a00c43a688f311fe23f4560885f106e1ff44558d05157201140e3838b1956036c04d804b098a027c44f851b0d4205b429b8592808b1c943208005052a194c05a803100760b2c17780ef017a0c2c05f822f11c60eec4ef81b105c62304042805d054a096c04e80c50dc60162003c7250c82002400282950ca60bfc05a803100760b2c1778045000e199c33b85dd0bbe0c4c447882d156203b406e8ac111f214546a981190b5a1f8444980770a4208c430f40078c2a154400480050ca60bfc3a688f311fe23e4560885f106e22d468282e90da220ac1068213000e1ea428a88110fc601dc08d822f11c6096c1e1806707f208da022c7250c82002400282950ca60bfc05a803100760b2c17785210302019c32180450cce19dc06788f311fe2b0441b82e90da220ac10682130f52096c28a87e3045e01da067c55100120a5432980b5006206646a98747023220b455884730df621a445d885911a6162428a806c811f1004155406d8302001414a82cb14da106c17b85fb1ad61aba022c5510012001417f804d0e9a083410d821311e623fc12d8ac1106e08bc36887a90fc6011202fc05300360a5c392864100be01b400f870d12c101b64b0890d12962fe4004866d1a6223fc41b86d110be12c4047405f852e01b430b861d00a6006c3928641001219b402f85570e9a23fc1a98653142e24cc172405f8e4a1904004866d0d9e033c00f83530ca6285c49984d3145e017c08189df0252095a081c1bf089e05ec3268107050a0fac0c840cf801219b469888ff10be)) (q (ReplayFast.packedGroup 6 0x1d3447f883706a20a0a025c0df072e070c2ab829500622a3c02b8283075220b441a8ab10ff623e428e816b0282012c4ef83d907320daa025c0df03860e5c2ab816b000a1cdc06a8387028e03643308667042215f42e5812b0a461f42015c17306d9009e08088c08043000c0038045052e0034013866d005600cc01089df00960784062404b800606c400382ad05d60d441b580c506d205540ab808104ea230432680a100fd00ce1a0862c80430a5c00683010702006c336843511fe20dc189821301ae038c47e88ab11f6221447982b910862b0439b8007000600ac0028043006606dc0ea81e1082a025c15387a307fa0d44329889b0ae2131c01082db035e0632010c617004100ce00682970cda10d44798ac100860a5c0068381003619b421a88ff106e035c18083130426038c47982b90f460c5406988fd115623ec442884315821cdc003800300560ab4002812f07fa0bac1a884170ca60e7c44d82c3006608b416d8571035e0652019c297001a04bc00d866d000e0d441cf800305d60e0421a88ff106e035c180831311e60ae4025820d15821b3c30a861702b600cc04c85c1079a0532019c4cd00661474536831d05523002019c3c105220a1404b864d02f601da015c2ad07720f641eb83e30822277c1058081070210d40dc88ff028220dc60f813c804f000c00382ad008a0a5c00683fd00360a5416586530c5a0ea4179803313be016402f81f9036e07540f08097079610a42c2802700c615242aa852305fe02d4018812f0b9600ac1c08737000a116c2e48661009a10d4159821b042623e40fa80c30b5a218c45a8cc680c72f8c29388fd030222ac09a84bd0b71017e179803313be0e0439b82ff07520ab41dc83e30822020407281811932017c0bd844f0c9a0ad41e48e210549017e040824303120504069835d16d20a0a02cc3a9055a0ff402c81f903aa078401380970c320f2c0c085c908520ad41f08df880b30f8c208805901023264072818080b30ea415683e30822020407281810c32084410e82b502f60d8c21b404582de001a006c00d0e260154003400d801a001c00d81050a462d7201fc52312c100de54a807b1521000e0228002804f078406340038006016414b8641000e006c1a88a950ca6155c17f87208007016414b8641042e001c00d834f06a200dc50b8961152a20cc5588679072a208455d88f9123a13bc1938745086a384c6c381c50df6277c2ba85e9007e206c165861d06f6000c013828d05160b441344059800e0d44006801b12c2148c0924045868e001a01fc2f9006500de320865317ae2a52019c3a907b20e6c1b084170866069c112402b8cd6060200fc6410ca6156459f400d869e001a005c3951a61001e0298007007e0d24003c00b000e006c14b86410296085c006896100760b5c1a2804503762c7c174400d8016001c00d8297001a007c16b8671071600aa00fc295006202d454a80370ca5003602c8641001a0d4c32982ff0a4214545178a6d05ee0b2c16b8d12801b39b432080eb0aa6085c002838d038e398417482cb052a00c405a819d105a20d455885210a2a2b043fd8859030229b4140817100e601bc00689df169a0c340a18145059e03ca006c64304e20d8404784328017014c03680530016001c320814b001a00cc4b0400d852e001c320800b00360034389805300f6194c11e882d1582018c471810910662aec1d18217003e017c32188b714da01ac1e5850f011f0e8c1f083df05320bd404b406b874601ec217843703660f9c374829907c22a9a031c3a300f60ee41dd89df074e018c1e485ed0eae0dac0ab829880c70ee4217405f80f6194c367818118f209ac10e80ff06aa10dc1dc805d0366238c1f38109023e38c426880b700c500367368053000e0b2c16b82970ce2190410b80090016003411e83b9077620cc4ef8821074e0a1c12e8368808b052c4a2400b80a6002c022814b0075011614b801b000e014c0058295006202d454a8653069200de1c78641047a0bfc558872110b223e42aa85491b0e167a005c00b00a600fc1a4800b80a6001c320814b006e0a5c10b8053029619c418f823d105a20cc5608abb008629140528044800f006c00380530016017c16586910746084438a8295016a194c320806b074a277c02c80090e4e071c2a9827b01d620b441a8ab115821fec42c830d050205c45a682330286027c2d3406b852a052c4b086530012071c16582ef0d221d5c3898547003e09ec0758515106a29b43fd81710a4201ac0c082a500ce190c10f822708720f4c733817e80bf0b2c17783a30d220a541da8757088a06b4326862d0792023c37486ed085e190c55b84d08017014c005814b006f39b42b1400b80a6006c003800b006e0ecc1d289df0776071c3208da100b100de0298007006e1c4c02f406d82961c9202fc091003d00de029801b0016001c14b83490c82002401b86170d3a016417f8009038e0c7c2a980eb1b4209ec68983bb078a20b441a883305b22b043fd8ad11576010c1408c6f0ae2160459284311cde13ea01bc3490c820bfc029801b0016001c01b80598e26007a01bc3490c820d4c28a85211a2629b451782cd02ea0aa419c8227006e02e401282a48017014c0a5800700b21b04003871306920a5c30b8007076a014c00d801f0c82002434e800b06a6285c49985ed0136) (ReplayFast.packedGroup 6 0x25c1db82b504da055c1b6404785e60ab400a80630d0609d4150808102f20cca021c2970b96185c02f8043107e011a02fc0030d460a5c30b866d0b9600043988007033e1d0c0eb88d715ee16bc64a404b82de001c01683470c820004001829700be0a5416580b5009600a64ef83d1070207240b385490c2200a406b88f30355012e17982ad06620c84013804b00c70054161817b0c99017e0168351052e19b400383470c820004001893300be277c1e88167086a152447986110051017e0038321004e017c0f0802480bf05bc00382ad000200546fc8001000605ec2938131145d00ae15681d503c20f6c1db809704da00ac15040578e7e00dc15b8a5e809707540f08097076e064a01dc1b100ba005201bc4ef005b0114000c02d0002006e1078a5e8003000401d80028003000c000805306a2006a012c2ad0196054200dc653004a1cfc016800700060004029801b006e012c38e81e5055a0c4400a845708a6193413a84130475012e012873f00060004029803708c2391c4b089df00b219040738234802b06240c1808502aa055c00a88c0806f009439f8003005a0004029801b03ca001c15682eb00fa0d1c01b89df076e0f740d880810096015c22b80110d3209d414d811d1181015e04082430646053a025c081054201fc13a814f08ae114c326403792c2000c00080530036079400383470c82039c012829707022b3c28c882d10662ac45368ac110862aec47c8c1d0d4a35ec117825d059600dc15a8079092e079a01bc0030002014c00382ad05d60a5c0fd829d054228bc03c820d04aa021c63c804a804b000c0008053004a194c1a08264804b000c000805306a2001c001800100a607a417f831f0352006c0f282ad052e2a54228845d064a07e401283b9017631cc4ef83fb0e7a0b24162829314da0cdc27183b08037000c000805306a2194c001801b0e6200dc1a587df0d2900de001800100a607a44b080030e620004029803707060b2c55888f9165619840fd84228037006c001800100a6015c1a880070006000402981a907322a5401282eb00ea1144250807100ca10441db83dd145e02c428f83670c5e29b202bc0030002014c1a88a9500ea001c001802d0002014c0d48399152a0bac32580cb0d5a03d413a86f70cbe091c12a82090892288a00dc9df052e006c2ae80590c8203ac5678387105a19b4333867710860ae414a80570ca501660018001068e014a00dc0030e7a0a5c0008053035203840f4800506fe0c04658882d106a20cc5608843083a2b4455d805500ea0b2c02f85470a3201640fb86a5176a0ac410080630036100c10d8431065d018e14b866f0cc6015e180837f00061cf400383d103ee1a94158805680bf01d416580070006000402983ad06fe32c44198abb000a0c0439e8297105a10744218ac10c96016433083d103ee1a9423f8bb500360ac410084dd0806202c10d8431163a17a42e6826680b30d44329401b80060f4414b8bc50035015e100813680a31164315402d800600ec001802d00630004029402d805a001c001829706a2258450b89330ca60d1c32081cb0cda00dc12581e50062277c21a83d103e100c61cc8030806f0a5c001839707062b4c6bd40318362009c0c1818902aa036a013c0f7004d00b614a8003066a0d3c1658461000e0bbc02f82950ca618b44b083470c820bfc0168497006e190c0fd80c9072e037c00882b503be183c25481b714da081c089846b00a22fba016c961016a00c40c0802d1aea09ac230800700b2043415a81390c99012e184864c805b190417f896100061c8c230800705de1cc414b84ef0b9618640ff851f14da015c0258383072e037c416883510662b0442187af0ff62aec2c7806313be00b43068083036e0db4375814102d1018e1e88b87183a018c1ae4057852e18642e582ff00061cc40038373055a0e6402b80df13be20b4419808d07a22b044218abb06ea12041ae858f00c7042c118814707a9017e165829500ea2a5202cc46108ee11e4274405786e60a3c156404b9a52022a00fc09704da0db2003c04d00ae072c0258a2f14be001c18785251339001e001800100a6297c0258a2f000e0a5c320821707d222e441b834f003d013602680028097000c025804d80020d44029404b80ae188c001800100a60d1c025401b852e172c00186a3060e1cf4391884311762bdc00d835d179e1d942728143083616cc2c6404b952a001c14b864100960e4c32982ff042e297c075831910662aec6f98261105a2b04001800100a61b3c0b7891d08a2146453682a900b2277c1ce804d0c2613d43ab8495055d01662fb8b868097000c000805306a2012c02bc0030002014c329834700060a5c09986408097000c000805300961c4c02a404b800600040298351000600040298a95009611441928a5f000e1b3c14b83470c82085c58a8961003e20cc55d8df304c21cac026c31b037a1124163843a8097072c022c0030002014c022835112390116001800116bd00ee0008b14800f001c165403788c20794125860e800f001c03d8335000500861ad805b03f5006e39e84e6801b2bdc56081c104722e1a003c3470c82001c01b8003052a194c17f8111052d001e14a80030002066c1658075069e1c4c48e803a8007001c1a38641001a00840228003000e006c14b80df072e155c019804b0cda))) (q (q (ReplayFast.packedGroup 6 0xec460805300c6005c01380d107be083402381ef0c62277c0068154808b01fc020c041145d00ee009803500be011403b846d07c21b9436f8436802f004c01c803500c60f7c1f083e700ee005c12d800102ed007601d801c800f001c03540498092007202ec09d0039006e02e801c8017002c00d407d83460072001c003003501ce0e8801a80e30af400e400d801a0592036c0a3003500f601e801a805f00bc00d406984f6006a000c24f0001007e00f80ab0001019e00f80a680cb007c2cc4063984e0072030c99b0039016e3dc801a80b3048c00e405584620002029c1210039014628a801a809f154400d40418a42006a01fc517003500d6033801c8063037400d402b81da006a013c13f003900962fa8000804707fc00040218c360002007c2e3010a01b40074011803a0aec04a802107ce00442e14021803a000415d849706be12cc14482068037001c00d401f8296005200ec00d00fe171a00ac00d00a5004e018800d868e0d441a78001002a004c4b0800d145e07fc2328d74802b0d3c3168015005a2a5200ac015139625840068a2f0c82285c00980250046001c2ac801d003e277c010807100e50096165800d00b100564e58961001a28bc3208a170026014400a81e50047147c0114015801a28bc4b08d75002601444e589610c82285c27f8023000e156400e89df003e104c00a401f8c8207cc1ca88ff106e0a0a00ac0010736004c00681ff002a115c229847b0c9a1b8428682751a15007662f801e802b0ab403c82eb0362005400e80730de60a9446080870dc1008e000873107060e5c4168ab115822bdc47c8c95009e354469f87970c15008601582ad03f20bac03c8027076d00360168351152a0d3c1a38007004a00340108960801b001c006803512c219040d28397004500d6003800d0aba297a011c023186900961a880128047190447f883703b50076066801c801b0d441a783470019007e63d8000801b004c54a8961001a19041ca8653003e2a3c33a800714be31ac55888f90ec6008601180f4803f07940038127092e07ec02d8077097212a407a400d8c82001c2ac8001003e2a3c0f286530c5a018400686a313be317c09d401f808607ea009c34f007e004a00ec1570736022c01a8182801b06c40064013800e297a006c00100f20bac01480cb004a09142e0400180fe18b4016800d0002004c547801f13f6001c52f801d13962a54032800714be007c4fd801d12c20d24000800714be007c4fd801d12c20af40108a95001a004c02a8a8f1396285c49986410006277c034864d08ae00ec33a82d7005e029442b88d9042a063c020840d07720f142cc8063013201f46ff403b85c600ea034c00d003e27ec54a89cb0002004c547800714be24cc50b86410006277c0108055003a0a14034867505ae00bc0528857042a063c020840d07720f142cc814900c6026422f4069801a01cc0c540658e4a24cc0518640804300340038a5f003e27ec00e8a950002004c54789cb12661c9432080a30002001c52f801f13f600340598453152a004c54789cb142e24cc320800313be055c2a2401f869e001c52f8961144600340008023000e03d44b0400d805a00341a38334801b003454a802100ca19043988335003e277c1c0834f0105007e54a834f1396190417f800714be258460a801f0cea0e543a28ad318d5007e039808c801b2a5401080650c821cc419a800d00d2007c4ef83810126020e4e58641000e297c4b08c6b05da20b2034c6411396001c52f80010fbe114a00fc641000e297c54a89cb003e19d41ca808f0e89007e32089cb000e297c1cc80690fbe007a006ca951396190417f8731066a001c52f800101220d3c4b08c1508a6020c4ef838119621464006882c81230084320800714be2a5419a89cb0cea0e543b1808f91fe20dc635816e8107272c32082ff000e297c1cc8c15003e0232010c335151e00841a78059800e108c52f4021951e0be40008051000e297c24b85c30042004403b89610b9e1caa009c21d04d60aec041849700b2004c1814083843a0aec07e407d8d3e020a030c41905d601f403083e280e30e6c229801e80d70b8c00a806b0a8204f404080c480d701ac26a4001800e297c28a852314da14844b08001145d018e1488062801719d40054069800e01e4175806900e10236156807905d60a940408024803f055c05d81e103aa0edc00f406980d20a92031c23f00c500de01b82ca81170e6c0ab81848107025c20f8148800309f40004003800602b201cc039000101fe385800080f709cc00040798452000203bc22b000101d6111800080e709fc0004071857e0002009c013000101be001879e80db10f4000406b88960002032c2630001018e1a6800080bf065c00040598742000202bc4d90001015613c8000809b1b1c000404b84420002023c5ef00010116220800080871a3400040378c720002019c719000100b63888000805318f400040078e2e0002001c5d9000300040018033006100060008045000e01344e54007809a01643208623000600c4003800104ee23fc41b838302dd001e0018031000e285c01b870d140500360068a6c800f001c02b873f0395001e0198006804f0204152400780aa387c0008003052e001c0b7802d068e19041d583fd0096010c14a82cb016a00a415681b1004e011c0ea81e10056) (ReplayFast.packedGroup 3 0x159a002c013005201fc54a8079000a277c0d8801b00ba001a002c015009e01fc50b89330c822f8c08781ef077623cc0158ac1090200c402a806e800301fc54a807f151e272c00280d3000201445364005802a013c03f86410012285c4998e391572215c558805b11f210946a987470e9a015c399867b0b3d000601b807f151e010400a800d0c8201fc4e582ff000a285c4998001005e20ec00b80691562022200bc035002e0b9c1f3804900f9005e025807b04b6012403040018026012c01c803500860bbc02686c5045e000414f817700320f84287810900b2181404b883b00e60202006c013009e01fc3208045006a)) (q (ReplayFast.packedGroup 2 0x945178605006a0424013801b025a025c20f81b4800f01c40d882e3003a114c22b864d023a01d400788c0800b0004009807f151e00445178023007e1194536400180fe272c000801500fe2a540038641126601b40028040800f005432082ff00fe002450b8933005e002c42b88ff096234146fe8837007a) (q (ReplayFast.packedGroup 1 0x272c3208009142e24cc54a8001000a01b4038800313be001c16b8675005e029442b883b11b208346fe84b5081a0ee41e2806700ca007c36d80990042) (ReplayFast.packedGroup 0 0x19807f0c5a00b400a801300fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486812 : (runProg 6 (evenMask 217) (s2486812,get4 s2486812 0) p2486812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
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
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h60 h64 h84 h92 h122
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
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
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2486812 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3471,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),Z4082,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1614,Z2618⟩,⟨⟨Z287,Z3696,Z287,Z287⟩,⟨Z1088,Z4154,Z1088,Z1088⟩,(R u101 Z1898 101),Z2781⟩,⟨⟨Z484,Z3880,Z484,Z484⟩,(R u57 Z1242 57),(R u44 Z2177 44),(R u57 Z2926 57)⟩,⟨⟨Z700,Z4001,Z700,Z700⟩,Z1507,Z2379,Z3297⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3531,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z894 84),Z4102,(R u84 Z894 84),(R u84 Z894 84)⟩,(R u101 (R u65 Z1692 65) 101),Z2674⟩,⟨⟨(R u7 Z338 7),Z3754,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1126,(R u101 Z1936 101),Z2808⟩,⟨⟨Z523,Z3922,Z523,Z523⟩,Z1353,(R u44 Z2234 44),(R u57 Z3011 57)⟩,⟨⟨(R u71 Z733 71),Z4025,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1532,Z2420,Z3318⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3579,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z952 84),Z4120,(R u84 Z952 84),(R u84 Z952 84)⟩,Z1754,(R u84 Z2691 84)⟩,⟨⟨(R u1 Z392 1),Z3789,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1169 71),Z2027,Z2843⟩,⟨⟨Z599,Z3941,Z599,Z599⟩,(R u92 Z1427 92),(R u101 Z2311 101),Z3166⟩,⟨⟨Z770,Z4042,Z770,Z770⟩,Z1557,(R Z2483 u108 108),Z3353⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3620,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1028,Z4138,Z1028,Z1028⟩,Z1845,Z2753⟩,⟨⟨Z453,Z3833,Z453,Z453⟩,Z1210,Z2061,Z2896⟩,⟨⟨(R Z649 u69 69),(R Z3957 u60 60),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1472,Z2351,(R Z3235 u64 64)⟩,⟨⟨Z798,Z4063,Z798,Z798⟩,Z1586,Z2560,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),Z4088,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z1629 u28 28) u64 64),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z304 7),Z3707,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1100,(R Z4159 u60 60),Z1100,Z1100⟩,Z1905,Z2790⟩,⟨⟨Z493,Z3884,Z493,Z493⟩,(R u57 Z1250 57),Z2214,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z704,Z4009,Z704,Z704⟩,Z1512,Z2388,Z3301⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3550,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z903 84),Z4107,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1726,Z2678⟩,⟨⟨(R u7 Z344 7),Z3759,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1132 7),Z1957,Z2817⟩,⟨⟨Z540,Z3926,Z540,Z540⟩,(R Z1363 u28 28),(R (R u44 Z2244 44) u60 60),(R u57 Z3015 57)⟩,⟨⟨(R u71 Z742 71),Z4029,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1539,Z2432,Z3323⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3596,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1000 84),(R Z4126 u60 60),(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1761,Z2700⟩,⟨⟨Z410,Z3806,Z410,Z410⟩,(R u71 Z1175 71),Z2033,Z2856⟩,⟨⟨(R Z621 u5 5),Z3945,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u92 (R u84 Z1434 84) 92),Z2332,(R Z3182 u64 64)⟩,⟨⟨Z775,Z4046,Z775,Z775⟩,Z1562,(R Z2487 u108 108),Z3375⟩⟩,⟨⟨⟨Z189,Z3645,Z189,Z189⟩,⟨(R Z1049 u5 5),Z4142,(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R Z1868 u108 108),Z2760⟩,⟨⟨Z457,Z3854,Z457,Z457⟩,Z1217,(R u57 Z2076 57),Z2907⟩,⟨⟨Z673,Z3962,Z673,Z673⟩,(R (R Z1495 u89 89) u125 125),Z2359,Z3247⟩,⟨⟨Z803,Z4067,Z803,Z803⟩,Z1591,(R Z2566 u58 58),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z871,Z4093,Z871,Z871⟩,(R u92 Z1638 92),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z320 71),Z3716,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1107,Z4163,Z1107,Z1107⟩,(R u37 Z1912 37),Z2794⟩,⟨⟨Z500,Z3904,Z500,Z500⟩,Z1305,(R (R (R Z2220 u105 105) u108 108) u123 123),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u7 Z713 7),Z4015,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1516,Z2407,Z3305⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3566,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z932,Z4112,Z932,Z932⟩,Z1732,(R u84 Z2682 84)⟩,⟨⟨(R u71 Z364 71),Z3775,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1141 7),(R u37 (R u7 Z1973 7) 37),Z2831⟩,⟨⟨Z547,Z3932,Z547,Z547⟩,(R u92 Z1372 92),(R u37 Z2281 37),(R u57 Z3106 57)⟩,⟨⟨(R u71 Z749 71),Z4033,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1543,Z2439,Z3328⟩⟩,⟨⟨⟨Z141,Z3612,Z141,Z141⟩,⟨(R u92 (R u84 Z1005 84) 92),Z4130,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,Z1787,(R u37 Z2712 37)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3823,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1186,Z2051,Z2863⟩,⟨⟨Z628,Z3949,Z628,Z628⟩,(R u92 (R u84 Z1438 84) 92),Z2341,(R u122 Z3196 122)⟩,⟨⟨Z780,Z4050,Z780,Z780⟩,Z1566,(R u57 Z2499 57),Z3385⟩⟩,⟨⟨⟨Z263,Z3663,Z263,Z263⟩,⟨Z1054,Z4146,Z1054,Z1054⟩,(R u37 Z1885 37),Z2766⟩,⟨⟨Z467,Z3868,Z467,Z467⟩,Z1222,(R u44 Z2118 44),Z2911⟩,⟨⟨Z678,Z3972,Z678,Z678⟩,(R (R Z1499 u89 89) u125 125),Z2368,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z808,Z4071,Z808,Z808⟩,Z1597,(R Z2590 u113 113),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3524,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z883,(R Z4098 u60 60),Z883,Z883⟩,(R u37 (R u1 Z1666 1) 37),Z2650⟩,⟨⟨Z334,Z3739,Z334,Z334⟩,⟨Z1121,Z4167,Z1121,Z1121⟩,Z1931,Z2800⟩,⟨⟨Z512,Z3909,Z512,Z512⟩,(R Z1313 u58 58),(R u44 Z2227 44),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u7 Z720 7),Z4019,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1528,Z2412,Z3309⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z944 84),Z4116,(R u84 Z944 84),(R u84 Z944 84)⟩,Z1750,(R u84 Z2686 84)⟩,⟨⟨(R u71 Z370 71),Z3783,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1149 7),(R u101 (R u71 Z1999 71) 101),Z2836⟩,⟨⟨(R u44 Z561 44),Z3936,(R u44 Z561 44),(R u44 Z561 44)⟩,(R u92 (R u84 Z1422 84) 92),(R u37 Z2294 37),(R u57 Z3116 57)⟩,⟨⟨Z759,Z4037,Z759,Z759⟩,Z1553,(R Z2459 u64 64),Z3337⟩⟩,⟨⟨⟨Z178,Z3616,Z178,Z178⟩,⟨(R u92 (R u84 Z1016 84) 92),Z4134,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,Z1817,(R u101 Z2729 101)⟩,⟨⟨Z444,Z3827,Z444,Z444⟩,Z1202,Z2055,(R Z2881 u64 64)⟩,⟨⟨Z637,Z3953,Z637,Z637⟩,Z1468,Z2346,Z3211⟩,⟨⟨Z791,Z4058,Z791,Z791⟩,Z1580,Z2541,Z3395⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3670,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1067,(R Z4150 u60 60),Z1067,Z1067⟩,(R u101 Z1891 101),Z2771⟩,⟨⟨Z477,Z3876,Z477,Z477⟩,(R u84 Z1226 84),(R u44 Z2130 44),(R u57 Z2922 57)⟩,⟨⟨Z687,Z3978,Z687,Z687⟩,Z1503,Z2373,Z3292⟩,⟨⟨(R u1 Z814 1),Z4075,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1604,Z2613,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3472,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z827 1),Z4085,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1620,Z2619⟩,⟨⟨Z289,Z3701,Z289,Z289⟩,⟨Z1092,(R Z4155 u60 60),Z1092,Z1092⟩,(R u101 Z1899 101),Z2783⟩,⟨⟨Z489,Z3881,Z489,Z489⟩,(R u57 Z1244 57),Z2183,(R u57 Z2927 57)⟩,⟨⟨Z701,Z4002,Z701,Z701⟩,Z1509,Z2380,Z3298⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3534,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z897,Z4104,Z897,Z897⟩,(R u101 (R u65 Z1698 65) 101),Z2675⟩,⟨⟨(R u7 Z340 7),Z3755,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1127,(R u101 Z1937 101),Z2811⟩,⟨⟨Z526,Z3923,Z526,Z526⟩,Z1358,(R u44 Z2236 44),(R u57 Z3012 57)⟩,⟨⟨(R u71 Z736 71),Z4026,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1534,Z2424,Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3589,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,Z4121,Z958,Z958⟩,Z1756,(R u84 Z2692 84)⟩,⟨⟨(R u1 Z396 1),Z3792,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1171 71),Z2028,Z2847⟩,⟨⟨Z602,Z3942,Z602,Z602⟩,(R u92 (R u84 Z1428 84) 92),(R u101 Z2317 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z771,Z4043,Z771,Z771⟩,Z1558,(R Z2484 u108 108),Z3359⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3632,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1041,Z4139,Z1041,Z1041⟩,Z1850,Z2754⟩,⟨⟨Z454,Z3835,Z454,Z454⟩,Z1212,(R u57 Z2067 57),Z2897⟩,⟨⟨(R Z651 u69 69),Z3958,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1473,Z2353,(R Z3236 u64 64)⟩,⟨⟨Z799,Z4064,Z799,Z799⟩,Z1588,(R Z2562 u58 58),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z859 u89 89) u113 113),Z4089,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,(R (R Z1631 u28 28) u64 64),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z305 7),Z3708,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1101,Z4160,Z1101,Z1101⟩,(R u37 Z1906 37),Z2791⟩,⟨⟨Z496,Z3886,Z496,Z496⟩,(R u57 Z1251 57),(R (R (R Z2217 u105 105) u108 108) u123 123),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z705,Z4010,Z705,Z705⟩,Z1513,Z2392,Z3302⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3551,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z906 84),Z4109,(R u84 Z906 84),(R u84 Z906 84)⟩,Z1728,Z2679⟩,⟨⟨Z360,Z3762,Z360,Z360⟩,(R u7 Z1135 7),Z1958,Z2824⟩,⟨⟨Z541,Z3927,Z541,Z541⟩,(R Z1364 u28 28),(R (R u44 Z2247 44) u60 60),(R Z3024 u60 60)⟩,⟨⟨(R u71 Z745 71),Z4030,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1540,Z2434,Z3324⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3609,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z4127 u60 60),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,Z1763,(R u37 Z2703 37)⟩,⟨⟨(R u65 Z415 65),Z3809,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1177,Z2036,Z2857⟩,⟨⟨(R Z623 u5 5),Z3946,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u92 (R u84 Z1435 84) 92),Z2335,(R Z3183 u58 58)⟩,⟨⟨Z776,(R Z4047 u60 60),Z776,Z776⟩,Z1563,(R u57 Z2490 57),Z3380⟩⟩,⟨⟨⟨Z247,Z3647,Z247,Z247⟩,⟨Z1050,Z4143,Z1050,Z1050⟩,(R Z1869 u108 108),Z2762⟩,⟨⟨Z459,Z3857,Z459,Z459⟩,(R u84 Z1219 84),(R u57 Z2080 57),Z2908⟩,⟨⟨Z675,Z3963,Z675,Z675⟩,(R (R Z1496 u89 89) u125 125),Z2362,Z3257⟩,⟨⟨Z804,Z4068,Z804,Z804⟩,Z1592,(R Z2567 u58 58),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,Z4095,Z873,Z873⟩,(R u92 Z1639 92),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z321 71),Z3727,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1109,Z4164,Z1109,Z1109⟩,(R u37 Z1913 37),Z2795⟩,⟨⟨Z503,Z3905,Z503,Z503⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2222 u105 105) u123 123),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u7 Z714 7),Z4016,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1517,Z2408,Z3306⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3568,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z935,Z4113,Z935,Z935⟩,Z1734,(R u84 Z2683 84)⟩,⟨⟨(R u71 Z365 71),Z3776,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1143 7),(R u37 (R u7 Z1974 7) 37),Z2832⟩,⟨⟨Z548,(R Z3933 u60 60),Z548,Z548⟩,(R u92 Z1373 92),(R u37 Z2285 37),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z751 71),Z4034,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1544,(R u44 Z2442 44),Z3331⟩⟩,⟨⟨⟨Z156,Z3613,Z156,Z156⟩,⟨(R u84 Z1008 84),Z4131,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z1799,(R u37 Z2714 37)⟩,⟨⟨Z440,Z3824,Z440,Z440⟩,Z1191,Z2052,Z2866⟩,⟨⟨Z629,Z3950,Z629,Z629⟩,(R u92 (R u84 Z1440 84) 92),Z2342,(R u122 Z3197 122)⟩,⟨⟨Z785,Z4055,Z785,Z785⟩,Z1568,(R u57 Z2503 57),Z3386⟩⟩,⟨⟨⟨Z264,Z3665,Z264,Z264⟩,⟨Z1056,Z4147,Z1056,Z1056⟩,(R u37 (R Z1888 u5 5) 37),Z2767⟩,⟨⟨Z470,Z3873,Z470,Z470⟩,Z1223,(R u44 Z2119 44),(R u57 Z2919 57)⟩,⟨⟨Z680,Z3973,Z680,Z680⟩,Z1500,Z2369,(R Z3262 u123 123)⟩,⟨⟨Z809,Z4072,Z809,Z809⟩,Z1598,Z2594,Z3449⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3525,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z884,Z4099,Z884,Z884⟩,(R u37 (R u1 Z1672 1) 37),Z2653⟩,⟨⟨(R u7 Z335 7),Z3742,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1123,(R u101 Z1932 101),Z2802⟩,⟨⟨Z515,Z3910,Z515,Z515⟩,(R (R Z1314 u28 28) u58 58),(R u44 Z2228 44),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R u7 Z722 7),Z4021,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1529,Z2414,Z3310⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3574,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z947 84),Z4117,(R u84 Z947 84),(R u84 Z947 84)⟩,Z1751,(R u84 Z2688 84)⟩,⟨⟨Z386,Z3784,Z386,Z386⟩,(R u71 Z1163 71),(R u101 (R u71 Z2000 71) 101),Z2837⟩,⟨⟨(R Z567 u28 28),Z3937,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u92 Z1423 92),(R u37 Z2296 37),(R u57 Z3117 57)⟩,⟨⟨Z761,Z4038,Z761,Z761⟩,Z1554,Z2463,Z3339⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3617,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1019 84),Z4135,(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z1818,(R u101 Z2736 101)⟩,⟨⟨Z446,Z3829,Z446,Z446⟩,(R Z1203 u20 20),Z2056,(R Z2883 u64 64)⟩,⟨⟨Z641,Z3954,Z641,Z641⟩,Z1469,Z2347,(R Z3232 u64 64)⟩,⟨⟨Z794,Z4059,Z794,Z794⟩,Z1581,Z2548,Z3401⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3677,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R Z1072 u69 69),Z4151,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u101 Z1892 101),Z2773⟩,⟨⟨Z479,Z3877,Z479,Z479⟩,(R u84 Z1227 84),(R Z2142 u58 58),(R u57 Z2923 57)⟩,⟨⟨Z688,Z3979,Z688,Z688⟩,Z1504,Z2375,Z3293⟩,⟨⟨(R u1 Z817 1),(R Z4076 u60 60),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1605,Z2615,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3477,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z830 1),Z4086,(R u1 Z830 1),(R u1 Z830 1)⟩,(R Z1627 u28 28),Z2620⟩,⟨⟨Z290,Z3703,Z290,Z290⟩,⟨Z1097,Z4156,Z1097,Z1097⟩,(R u101 Z1901 101),Z2786⟩,⟨⟨Z490,Z3882,Z490,Z490⟩,(R u57 Z1245 57),Z2188,(R u57 Z2928 57)⟩,⟨⟨Z702,Z4007,Z702,Z702⟩,Z1510,Z2382,Z3299⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3545,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z901 84),Z4105,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1712,Z2676⟩,⟨⟨(R u7 Z342 7),Z3756,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1128,(R u101 Z1938 101),Z2813⟩,⟨⟨Z535,Z3924,Z535,Z535⟩,Z1360,(R u44 Z2238 44),(R u57 Z3013 57)⟩,⟨⟨(R u71 Z739 71),Z4027,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1535,Z2427,Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3591,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,Z4123,Z969,Z969⟩,Z1758,(R u84 Z2693 84)⟩,⟨⟨(R u1 Z398 1),Z3795,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1172 71),Z2029,Z2850⟩,⟨⟨Z605,Z3943,Z605,Z605⟩,(R u92 (R u84 Z1429 84) 92),(R (R Z2325 u105 105) u125 125),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z772,Z4044,Z772,Z772⟩,Z1559,Z2485,Z3372⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3635,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1044 u5 5),Z4140,(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z1851,Z2755⟩,⟨⟨Z455,Z3837,Z455,Z455⟩,(R u84 Z1213 84),(R u57 Z2070 57),Z2899⟩,⟨⟨Z652,Z3959,Z652,Z652⟩,Z1481,Z2356,Z3237⟩,⟨⟨Z800,Z4065,Z800,Z800⟩,Z1589,(R Z2563 u58 58),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,Z4090,Z864,Z864⟩,(R (R Z1632 u28 28) u64 64),(R Z2643 u113 113)⟩,⟨⟨(R u7 Z314 7),Z3710,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1102,Z4161,Z1102,Z1102⟩,(R u37 Z1907 37),Z2792⟩,⟨⟨Z497,Z3895,Z497,Z497⟩,(R u57 Z1254 57),(R (R Z2218 u105 105) u108 108),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u7 Z707 7),Z4013,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1514,Z2404,Z3303⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3563,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z909,Z4110,Z909,Z909⟩,Z1729,(R u84 Z2680 84)⟩,⟨⟨(R u71 Z361 71),Z3763,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1137 7),(R u37 (R u7 Z1962 7) 37),Z2829⟩,⟨⟨Z545,Z3929,Z545,Z545⟩,(R Z1365 u28 28),Z2276,(R u122 (R u92 Z3091 92) 122)⟩,⟨⟨(R u71 Z746 71),(R Z4031 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1541,Z2435,Z3325⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3610,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1003 84),Z4128,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1765,(R u37 Z2706 37)⟩,⟨⟨(R u65 Z418 65),Z3816,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1182,Z2048,Z2858⟩,⟨⟨(R Z625 u5 5),Z3947,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u92 Z1436 92),Z2336,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z777,Z4048,Z777,Z777⟩,Z1564,(R u57 Z2493 57),Z3382⟩⟩,⟨⟨⟨Z259,Z3651,Z259,Z259⟩,⟨Z1051,(R Z4144 u60 60),Z1051,Z1051⟩,(R Z1870 u108 108),Z2764⟩,⟨⟨Z460,Z3861,Z460,Z460⟩,(R u84 Z1220 84),Z2086,Z2909⟩,⟨⟨Z676,Z3965,Z676,Z676⟩,(R Z1497 u125 125),Z2365,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z805,Z4069,Z805,Z805⟩,Z1594,(R u122 Z2584 122),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3519,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z881,Z4096,Z881,Z881⟩,(R u92 Z1651 92),Z2647⟩,⟨⟨(R u71 Z330 71),Z3732,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1111,(R Z4165 u60 60),Z1111,Z1111⟩,(R u37 Z1914 37),Z2798⟩,⟨⟨Z505,Z3906,Z505,Z505⟩,(R (R Z1311 u28 28) u58 58),(R u44 Z2224 44),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u7 Z716 7),Z4017,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1518,Z2409,Z3307⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3569,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z938 u20 20),Z4114,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1735,Z2684⟩,⟨⟨(R u71 Z368 71),Z3778,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1145 7),(R u101 (R u71 Z1988 71) 101),Z2833⟩,⟨⟨Z551,(R Z3934 u60 60),Z551,Z551⟩,(R u92 Z1375 92),(R u37 Z2290 37),(R u57 Z3111 57)⟩,⟨⟨Z754,Z4035,Z754,Z754⟩,Z1546,(R u44 Z2446 44),Z3333⟩⟩,⟨⟨⟨Z159,Z3614,Z159,Z159⟩,⟨(R u92 (R u84 Z1011 84) 92),Z4132,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,Z1813,(R u37 Z2716 37)⟩,⟨⟨Z441,Z3825,Z441,Z441⟩,Z1196,Z2053,Z2875⟩,⟨⟨Z631,Z3951,Z631,Z631⟩,(R u92 Z1443 92),Z2343,(R u122 Z3201 122)⟩,⟨⟨Z787,Z4056,Z787,Z787⟩,Z1569,(R u57 Z2506 57),Z3388⟩⟩,⟨⟨⟨Z266,Z3666,Z266,Z266⟩,⟨Z1058,Z4148,Z1058,Z1058⟩,(R u101 Z1889 101),Z2768⟩,⟨⟨Z472,Z3874,Z472,Z472⟩,Z1224,Z2124,(R u57 Z2920 57)⟩,⟨⟨Z681,Z3976,Z681,Z681⟩,Z1501,Z2370,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z810,Z4073,Z810,Z810⟩,Z1600,Z2601,Z3451⟩⟩⟩,⟨⟨⟨⟨Z35,Z3528,Z35,Z35⟩,⟨(R Z887 u20 20),Z4100,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u37 (R u1 Z1677 1) 37),Z2659⟩,⟨⟨(R u7 Z336 7),Z3746,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1124,(R u101 Z1933 101),Z2804⟩,⟨⟨Z519,Z3918,Z519,Z519⟩,(R u122 (R u92 Z1329 92) 122),(R u44 Z2230 44),(R u122 Z2998 122)⟩,⟨⟨(R u7 Z723 7),Z4022,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1530,Z2415,Z3316⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z948 84),Z4118,(R u84 Z948 84),(R u84 Z948 84)⟩,Z1752,(R u84 Z2689 84)⟩,⟨⟨Z387,Z3786,Z387,Z387⟩,(R u71 Z1165 71),Z2011,Z2839⟩,⟨⟨(R u92 Z578 92),Z3938,(R u92 Z578 92),(R u92 Z578 92)⟩,(R u92 Z1424 92),Z2299,(R u57 Z3118 57)⟩,⟨⟨Z764,Z4040,Z764,Z764⟩,Z1555,Z2464,Z3341⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3618,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1023,Z4136,Z1023,Z1023⟩,Z1830,(R u101 Z2742 101)⟩,⟨⟨Z450,Z3830,Z450,Z450⟩,(R Z1205 u20 20),Z2057,(R Z2885 u64 64)⟩,⟨⟨Z644,Z3955,Z644,Z644⟩,Z1470,Z2348,(R Z3233 u64 64)⟩,⟨⟨Z795,Z4061,Z795,Z795⟩,Z1582,Z2553,Z3412⟩⟩,⟨⟨⟨Z284,Z3689,Z284,Z284⟩,⟨Z1076,Z4152,Z1076,Z1076⟩,(R u101 Z1895 101),Z2776⟩,⟨⟨Z481,Z3878,Z481,Z481⟩,Z1228,(R (R Z2165 u105 105) u108 108),(R u57 Z2924 57)⟩,⟨⟨Z693,Z3999,Z693,Z693⟩,Z1505,Z2376,Z3295⟩,⟨⟨(R u1 Z819 1),Z4077,(R u1 Z819 1),(R u1 Z819 1)⟩,Z1606,Z2616,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3488,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z833,Z4087,Z833,Z833⟩,(R (R Z1628 u28 28) u64 64),Z2639⟩,⟨⟨Z293,Z3706,Z293,Z293⟩,⟨Z1098,Z4157,Z1098,Z1098⟩,(R u101 (R Z1904 u69 69) 101),Z2788⟩,⟨⟨Z492,Z3883,Z492,Z492⟩,(R u57 Z1248 57),Z2196,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z703,Z4008,Z703,Z703⟩,Z1511,Z2385,Z3300⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3547,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z902 84),Z4106,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1724,(R u84 Z2677 84)⟩,⟨⟨(R u7 Z343 7),Z3757,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1129,(R u101 Z1939 101),Z2815⟩,⟨⟨Z538,Z3925,Z538,Z538⟩,(R Z1362 u28 28),(R u44 Z2241 44),(R u57 Z3014 57)⟩,⟨⟨(R u71 Z740 71),Z4028,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1536,Z2430,Z3322⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3593,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u92 (R u84 Z998 84) 92),Z4125,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,Z1760,Z2694⟩,⟨⟨(R u1 Z402 1),Z3801,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u71 Z1174 71),Z2031,Z2855⟩,⟨⟨Z609,Z3944,Z609,Z609⟩,(R u92 (R u84 Z1431 84) 92),Z2329,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z774,Z4045,Z774,Z774⟩,Z1560,(R Z2486 u108 108),Z3373⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3641,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1046 u5 5),Z4141,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R Z1865 u108 108),Z2758⟩,⟨⟨Z456,Z3841,Z456,Z456⟩,(R u84 Z1215 84),(R u57 Z2074 57),Z2906⟩,⟨⟨Z665,Z3961,Z665,Z665⟩,Z1487,Z2358,Z3245⟩,⟨⟨Z802,Z4066,Z802,Z802⟩,Z1590,(R Z2565 u58 58),Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3503,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z869,Z4091,Z869,Z869⟩,(R u92 Z1633 92),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3713,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1103,(R Z4162 u60 60),Z1103,Z1103⟩,(R u37 Z1910 37),Z2793⟩,⟨⟨Z499,Z3896,Z499,Z499⟩,Z1288,(R (R (R Z2219 u105 105) u108 108) u123 123),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u7 Z710 7),(R Z4014 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1515,Z2406,Z3304⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3564,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,(R Z4111 u60 60),Z917,Z917⟩,Z1730,Z2681⟩,⟨⟨(R u71 Z362 71),Z3774,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1139 7),(R u37 (R u7 Z1971 7) 37),Z2830⟩,⟨⟨Z546,Z3931,Z546,Z546⟩,(R Z1366 u28 28),(R u37 Z2278 37),(R u92 Z3096 92)⟩,⟨⟨(R u71 Z748 71),Z4032,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1542,(R u44 Z2436 44),Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3611,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z4129,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,Z1773,(R u37 Z2710 37)⟩,⟨⟨(R u65 Z424 65),Z3820,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1184,Z2049,Z2859⟩,⟨⟨Z626,Z3948,Z626,Z626⟩,(R u92 (R u84 Z1437 84) 92),Z2339,(R u122 Z3195 122)⟩,⟨⟨Z778,Z4049,Z778,Z778⟩,Z1565,(R u57 Z2497 57),Z3384⟩⟩,⟨⟨⟨Z261,Z3661,Z261,Z261⟩,⟨Z1053,Z4145,Z1053,Z1053⟩,(R u37 Z1875 37),Z2765⟩,⟨⟨Z462,Z3866,Z462,Z462⟩,(R u84 Z1221 84),Z2117,Z2910⟩,⟨⟨Z677,Z3971,Z677,Z677⟩,(R (R Z1498 u89 89) u125 125),Z2366,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z807,Z4070,Z807,Z807⟩,Z1595,(R u122 Z2587 122),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3521,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,(R Z4097 u60 60),Z882,Z882⟩,Z1656,Z2648⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3733,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1112,(R Z4166 u60 60),Z1112,Z1112⟩,(R u37 Z1915 37),Z2799⟩,⟨⟨Z509,Z3908,Z509,Z509⟩,(R (R Z1312 u28 28) u58 58),(R u44 Z2225 44),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u7 Z719 7),Z4018,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1519,Z2411,Z3308⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3570,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z940 u20 20),Z4115,(R Z940 u20 20),(R Z940 u20 20)⟩,Z1749,Z2685⟩,⟨⟨(R u71 Z369 71),Z3780,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1148 7),(R u101 (R u71 Z1997 71) 101),Z2834⟩,⟨⟨(R u44 Z559 44),Z3935,(R u44 Z559 44),(R u44 Z559 44)⟩,(R (R Z1393 u89 89) u123 123),(R u37 Z2291 37),(R u57 Z3112 57)⟩,⟨⟨Z758,Z4036,Z758,Z758⟩,Z1552,(R u44 Z2448 44),Z3335⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3615,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z4133,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,Z1814,Z2722⟩,⟨⟨Z443,Z3826,Z443,Z443⟩,Z1197,Z2054,(R Z2880 u64 64)⟩,⟨⟨Z635,Z3952,Z635,Z635⟩,Z1447,Z2345,(R Z3208 u125 125)⟩,⟨⟨Z788,Z4057,Z788,Z788⟩,Z1579,Z2511,Z3390⟩⟩,⟨⟨⟨Z267,Z3668,Z267,Z267⟩,⟨Z1060,Z4149,Z1060,Z1060⟩,(R u101 Z1890 101),Z2770⟩,⟨⟨Z473,Z3875,Z473,Z473⟩,(R u84 Z1225 84),(R u44 Z2128 44),(R u57 Z2921 57)⟩,⟨⟨Z682,(R Z3977 u60 60),Z682,Z682⟩,Z1502,Z2371,Z3291⟩,⟨⟨Z811,Z4074,Z811,Z811⟩,Z1603,Z2607,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3530,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z891 84),Z4101,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2672 u20 20) u60 60)⟩,⟨⟨(R u7 Z337 7),Z3753,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1125,(R u101 Z1934 101),Z2806⟩,⟨⟨Z520,Z3921,Z520,Z520⟩,Z1341,(R u44 Z2232 44),(R u57 Z3010 57)⟩,⟨⟨(R u7 Z725 7),Z4024,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1531,Z2418,Z3317⟩⟩,⟨⟨⟨Z87,Z3577,Z87,Z87⟩,⟨(R u84 Z950 84),Z4119,(R u84 Z950 84),(R u84 Z950 84)⟩,Z1753,Z2690⟩,⟨⟨(R u1 Z389 1),Z3787,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1167 71),Z2025,Z2841⟩,⟨⟨(R Z594 u108 108),Z3939,(R Z594 u108 108),(R Z594 u108 108)⟩,(R u92 (R u84 Z1425 84) 92),(R u101 Z2304 101),Z3158⟩,⟨⟨Z768,Z4041,Z768,Z768⟩,Z1556,(R Z2482 u108 108),Z3351⟩⟩,⟨⟨⟨Z182,Z3619,Z182,Z182⟩,⟨Z1025,(R Z4137 u60 60),Z1025,Z1025⟩,(R u44 Z1836 44),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z452,Z3832,Z452,Z452⟩,(R u84 Z1209 84),Z2059,Z2888⟩,⟨⟨(R Z647 u69 69),Z3956,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1471,Z2349,(R Z3234 u64 64)⟩,⟨⟨Z797,(R Z4062 u60 60),Z797,Z797⟩,Z1583,Z2554,Z3424⟩⟩,⟨⟨⟨Z285,Z3691,Z285,Z285⟩,⟨Z1079,Z4153,Z1079,Z1079⟩,(R u101 Z1896 101),Z2780⟩,⟨⟨Z483,Z3879,Z483,Z483⟩,(R u57 Z1239 57),Z2170,(R u57 Z2925 57)⟩,⟨⟨Z699,Z4000,Z699,Z699⟩,Z1506,Z2377,Z3296⟩,⟨⟨(R u1 Z821 1),Z4078,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1608,Z2617,Z3469⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486812 ok2486812)
