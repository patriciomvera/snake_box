import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2296213 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 92369177608216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 94569275629700) (lf 6241755205) (lf 13577312605488242360368)) (node (node (lf 1302673) (lf 123157516910646) (lf 1302673) (lf 1302673)) (lf 8707709976289488437388) (lf 48934106603545) (lf 8255299647)) (node (node (lf 100615985488019) (lf 126458870415456) (lf 100615985488019) (lf 100615985488019)) (lf 104465886920854) (lf 6376087639) (lf 3522861)) (node (lf 12819112095) (lf 141300197744817) (lf 16712016103) (lf 3359079))) (node (node (node (lf 9463472261) (lf 92369446043676) (lf 9463472261) (lf 9463472261)) (lf 127005875364007) (lf 1827023) (lf 9445818464107209818288)) (node (node (lf 11879456905) (lf 12885450816) (lf 11879456905) (lf 11879456905)) (lf 16040452263) (lf 14564368537) (lf 141303956119745)) (node (lf 119307280507029) (lf 11585104751532957909018) (lf 12986944728738332016672) (lf 3350935)) (node (lf 53330676293657) (lf 1614019) (lf 1941613) (lf 3391859))) (node (node (node (lf 1368199) (lf 105564391079976) (lf 1368199) (lf 1368199)) (lf 1044928033423917192) (lf 5839167571) (lf 2072789)) (node (node (lf 46731190509587) (lf 15436636262) (lf 46731190509587) (lf 46731190509587)) (lf 97318524526761) (lf 53332555817045) (lf 3547567)) (node (lf 102814874558611) (lf 139101174472861) (lf 6644342821) (lf 3244369)) (node (lf 123705863905425) (lf 13356277897) (lf 139104396091597) (lf 3408255))) (node (node (node (lf 24740957921293) (lf 13892943916) (lf 24740957921293) (lf 24740957921293)) (lf 1053944578930204834) (lf 990910679573102740) (lf 1007723)) (node (node (lf 117108525670533) (lf 16107823216) (lf 117108525670533) (lf 117108525670533)) (lf 8855234388183685070992) (lf 123709890928845) (lf 3277083)) (node (lf 121508719730837) (lf 106115691405487) (lf 128108608413863) (lf 3490135)) (node (lf 2751766563) (lf 1044953874766020744) (lf 132507192058031) (lf 12886007872)))) (node (node (node (node (lf 1597573) (lf 105563317338136) (lf 1597573) (lf 1597573)) (lf 56628540153895) (lf 14832771277) (lf 132507192107217)) (node (node (lf 1433759) (lf 138550679928886) (lf 1433759) (lf 1433759)) (lf 7449485359) (lf 14564384981) (lf 1720442135784439870)) (node (node (lf 6715326495144419672198) (lf 131956831289446) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 104465886920854) (lf 122610245099679) (lf 3375413)) (node (lf 14966579355) (lf 141300197728417) (lf 136905372803241) (lf 3506535))) (node (node (node (lf 10000375941) (lf 10469531676) (lf 10000375941) (lf 10000375941)) (lf 1384489) (lf 53331750395921) (lf 974947)) (node (node (lf 14027202705) (lf 116561118134336) (lf 14027202705) (lf 14027202705)) (lf 62125695688749) (lf 136904298930329) (lf 1157561459784024256)) (node (lf 972865490711134356) (lf 104466222637226) (lf 123709622460577) (lf 3227973)) (node (lf 106113677910173) (lf 5704818693) (lf 8389533805) (lf 3449251))) (node (node (node (lf 9740061028098481635332) (lf 13892911144) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 32438747504683) (lf 102157552558725185994768402) (lf 974903)) (node (node (lf 1677893637) (lf 2031811) (lf 1677893637) (lf 1677893637)) (lf 132503030849705) (lf 53332555767885) (lf 3293453)) (node (lf 981871590655615122) (lf 1564735) (lf 1603340847951921188) (lf 3227987)) (node (lf 8265006124671624773776) (lf 15638143175) (lf 1135039063399416012) (lf 10200743943))) (node (node (node (lf 9887797121270329483268) (lf 126455380754476) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11068532859376786292772) (lf 103367511432038939215151126) (lf 2072701)) (node (node (lf 954848893111279748) (lf 16913129596) (lf 954848893111279748) (lf 954848893111279748)) (lf 417827) (lf 123709890863261) (lf 3359011)) (node (lf 8117414157133615890572) (lf 105015911309487) (lf 1071984270166769830) (lf 3539291)) (node (lf 3020234789) (lf 1695949) (lf 1076488969238724782) (lf 14362402902)))) (node (node (node (node (lf 1597587) (lf 13892780056) (lf 1597587) (lf 1597587)) (lf 100616656707747) (lf 14832738445) (lf 141303419347177)) (node (node (lf 5435957261) (lf 13893058618) (lf 5435957261) (lf 5435957261)) (lf 11879702699) (lf 136904298930391) (lf 141304224751857)) (node (node (lf 18143619768341) (lf 138554572243056) (lf 18143619768341) (lf 18143619768341)) (lf 450585) (lf 1843297) (lf 3522869)) (node (lf 1318945) (lf 1153027620231151776) (lf 7315742763) (lf 3285391))) (node (node (node (lf 13221798021) (lf 123155772080156) (lf 13221798021) (lf 13221798021)) (lf 92919941079177) (lf 16174948557) (lf 1007699)) (node (node (lf 1812127763) (lf 131954281152576) (lf 1812127763) (lf 1812127763)) (lf 62125695672361) (lf 6241869907) (lf 3252619)) (node (lf 1269787) (lf 104466155389082) (lf 9445746397716005126304) (lf 3260743)) (node (lf 123708011454623) (lf 14295801989) (lf 68727060930605) (lf 3391869))) (node (node (node (lf 10268778629) (lf 126455112319016) (lf 10268778629) (lf 10268778629)) (lf 10994736881380318601250) (lf 46734814781461) (lf 17249018073)) (node (node (lf 5704491029) (lf 14228774996) (lf 5704491029) (lf 5704491029)) (lf 132503030833321) (lf 68725718556749) (lf 3260687)) (node (lf 15944730714125) (lf 4362592287) (lf 1892455) (lf 3391829)) (node (lf 87650737709102135901454371) (lf 14564237449) (lf 7584211051) (lf 11274616839))) (node (node (node (lf 112711552966797) (lf 102266795671606) (lf 112711552966797) (lf 112711552966797)) (lf 130304007577765) (lf 119311441649815) (lf 1711436586065690716)) (node (node (lf 84022336846697872777953286) (lf 131955623329876) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 417813) (lf 8265136760400524181660) (lf 3522857)) (node (lf 6375612447) (lf 860289795624386718) (lf 1908841) (lf 3440993)) (node (lf 368677) (lf 1794255) (lf 62129856913457) (lf 15436144742)))) (node (node (node (node (lf 1409392645) (lf 126454038577176) (lf 1409392645) (lf 1409392645)) (lf 127005875314855) (lf 778319) (lf 141303419117745)) (node (node (lf 5436219409) (lf 126456320278586) (lf 5436219409) (lf 5436219409)) (lf 11745452199) (lf 136903762043033) (lf 141304224686273)) (node (lf 5972893717) (lf 335897) (lf 53332287299617) (lf 3277113)) (node (lf 35736342732817) (lf 565315) (lf 16040960235) (lf 3457393))) (node (node (node (lf 319495) (lf 138548935098396) (lf 319495) (lf 319495)) (lf 128104984289417) (lf 15101206673) (lf 679987)) (node (node (lf 84672462880915) (lf 14228676692) (lf 84672462880915) (lf 84672462880915)) (lf 62125695639569) (lf 14832853147) (lf 3350935)) (node (lf 50029859659795) (lf 103916399599773) (lf 876643) (lf 3260747)) (node (lf 106113677893777) (lf 12027736546106338197510) (lf 7315497005) (lf 3506557))) (node (node (node (lf 11342585993) (lf 100067101294636) (lf 11342585993) (lf 11342585993)) (lf 102816082649251) (lf 12544200349672429731860) (lf 1024123)) (node (node (lf 117108525670547) (lf 15034081376) (lf 117108525670547) (lf 117108525670547)) (lf 106114751733905) (lf 139103322218715) (lf 3211543)) (node (lf 103914654638235) (lf 4228309039) (lf 108203214782563847118798886) (lf 3359063)) (node (lf 93469629776035) (lf 1044953874766020804) (lf 7449960551) (lf 12214919222))) (node (node (node (lf 647185) (lf 12214460470) (lf 647185) (lf 647185)) (lf 8707709976289488486564) (lf 118761685827734) (lf 16980484317)) (node (node (lf 118207768879251) (lf 126458199326806) (lf 118207768879251) (lf 118207768879251)) (lf 4228309031) (lf 6510338139) (lf 3309867)) (node (lf 6375596055) (lf 4362477601) (lf 7584161833) (lf 3391845)) (node (lf 95119098552453) (lf 1925339) (lf 13577312605488510992464) (lf 2031751))))) (node (node (node (node (node (lf 1106053) (lf 94568200896536) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 7315497029) (lf 13577312604388730732592)) (node (node (lf 1433745) (lf 126456051843126) (lf 1433745) (lf 1433745)) (lf 1433647) (lf 53332287348761) (lf 7449862207)) (node (node (lf 118208171532435) (lf 131956428636256) (lf 118208171532435) (lf 118208171532435)) (lf 12752183462) (lf 6376054815) (lf 3178801)) (node (lf 14966595743) (lf 141300197744801) (lf 136904835915945) (lf 3408231))) (node (node (node (lf 10000343173) (lf 100066027552796) (lf 10000343173) (lf 10000343173)) (lf 6715398561535624495238) (lf 1958095) (lf 9445818464106941382832)) (node (node (lf 14026940553) (lf 13087801408) (lf 14026940553) (lf 14026940553)) (lf 16040583343) (lf 136903762026649) (lf 141303419248833)) (node (lf 88520954929289) (lf 11585104749883086422042) (lf 12986944727638820388896) (lf 3522881)) (node (lf 53330676293649) (lf 1630403) (lf 7584194667) (lf 3424627))) (node (node (node (lf 1630343) (lf 11274838056) (lf 1630343) (lf 1630343)) (lf 1044931881915957384) (lf 6107603027) (lf 16913465556)) (node (node (lf 5704425491) (lf 16107044931) (lf 5704425491) (lf 5704425491)) (lf 106114751783085) (lf 68725718605909) (lf 3211529)) (node (lf 120409073885339) (lf 1135012671898730668) (lf 7046996005) (lf 3293521)) (node (lf 123708011454617) (lf 14564335815) (lf 139104396091565) (lf 3441023))) (node (node (node (lf 24740957888517) (lf 116559775957036) (lf 24740957888517) (lf 24740957888517)) (lf 1053944579064422562) (lf 1761367) (lf 1007707)) (node (node (lf 954848893111279762) (lf 2031695) (lf 954848893111279762) (lf 954848893111279762)) (lf 8855301943827497287824) (lf 139103322218709) (lf 3326235)) (node (lf 6936696433977169445004) (lf 106115691405471) (lf 131407143297191) (lf 3539287)) (node (lf 3020202019) (lf 1044953874766004360) (lf 1080995317913796814) (lf 14227767303)))) (node (node (node (node (lf 1204359) (lf 10201096216) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 14832738501) (lf 132507192107185)) (node (node (lf 1695903) (lf 105565599039546) (lf 1695903) (lf 1695903)) (lf 7449468971) (lf 136903762043093) (lf 1720442135247568958)) (node (node (lf 7895918115861830975622) (lf 16644882534) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 104465886920854) (lf 1008928926708908190) (lf 3424565)) (node (lf 12819095703) (lf 141300197630113) (lf 16175145129) (lf 3539303))) (node (node (node (lf 11074117765) (lf 13087506460) (lf 11074117765) (lf 11074117765)) (lf 7046832169) (lf 62128917192721) (lf 974931)) (node (node (lf 7674638256168252833928) (lf 117660629778496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695688745) (lf 16711884953) (lf 3162371)) (node (lf 972861642219094152) (lf 104466222637210) (lf 141302345375905) (lf 3342661)) (node (lf 123705863954589) (lf 11953868503918561476612) (lf 7584194637) (lf 3187075))) (node (node (node (lf 92918464454789) (lf 116559507521576) (lf 92918464454789) (lf 92918464454789)) (lf 32438613270563) (lf 1744981) (lf 7986798679)) (node (node (lf 46730922074117) (lf 16912449603) (lf 46730922074117) (lf 46730922074117)) (lf 132504104607919) (lf 68725987057749) (lf 3162383)) (node (lf 981886983952621714) (lf 4362592315) (lf 1603338648525766692) (lf 3277139)) (node (lf 2617548835) (lf 14564253833) (lf 1135037413930401964) (lf 10201653272))) (node (node (node (lf 95117487743109) (lf 131952938975276) (lf 95117487743109) (lf 95117487743109)) (lf 11068532859376786243596) (lf 103367511405016791359471638) (lf 1711436586065690716)) (node (node (lf 1237015) (lf 117661971955796) (lf 1237015) (lf 1237015)) (lf 417811) (lf 139103322218653) (lf 3227943)) (node (lf 1302559) (lf 105015911309471) (lf 127558852591782) (lf 3318163)) (node (lf 2751766533) (lf 1679555) (lf 1974385) (lf 15033171975)))) (node (node (node (node (lf 1597603) (lf 116558433779736) (lf 1597603) (lf 1597603)) (lf 127004935774371) (lf 8707854109071898083468) (lf 132507057856721)) (node (node (lf 2214731785) (lf 116560715481146) (lf 2214731785) (lf 2214731785)) (lf 11879702695) (lf 123709622509721) (lf 141304224751841)) (node (node (lf 1677910037) (lf 16913465468) (lf 1677910037) (lf 1677910037)) (lf 3691323417) (lf 53332690051153) (lf 3359031)) (node (lf 53328528793629) (lf 9445602264933595480224) (lf 7449960547) (lf 3375473))) (node (node (node (lf 7231862348606289805445) (lf 126454307012636) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128104447402149) (lf 132506252353741) (lf 1007667)) (node (node (lf 10134659219) (lf 16644571200) (lf 10134659219) (lf 10134659219)) (lf 62126769446957) (lf 6376087579) (lf 3285391)) (node (lf 32437673631771) (lf 106115557187757) (lf 9445746397715736690848) (lf 3342663)) (node (lf 88521223381137) (lf 954875284410613892) (lf 62129722466349) (lf 3416479))) (node (node (node (lf 11342520453) (lf 131952670539816) (lf 11342520453) (lf 11342520453)) (lf 102816082665643) (lf 48933972254741) (lf 16712016089)) (node (node (lf 5704425477) (lf 14362001487) (lf 5704425477) (lf 5704425477)) (lf 106114751766673) (lf 51132995575837) (lf 3293455)) (node (lf 51129237069837) (lf 4228341815) (lf 61029942616135) (lf 3424597)) (node (lf 11208532131) (lf 15638143185) (lf 7584211047) (lf 11275395112))) (node (node (node (lf 774704907479523460) (lf 105565330604086) (lf 774704907479523460) (lf 774704907479523460)) (lf 130304812884133) (lf 122060287959238) (lf 1711436586065690716)) (node (node (lf 84023517438318590189256710) (lf 16644735060) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 303125) (lf 9298154428528259072156) (lf 3162411)) (node (lf 4228112411) (lf 1581121) (lf 7584161895) (lf 3490145)) (node (lf 3020201989) (lf 1925327) (lf 62129856716849) (lf 16107044871)))) (node (node (node (node (lf 4630618117) (lf 131951596797976) (lf 4630618117) (lf 4630618117)) (lf 100617059360931) (lf 909391) (lf 9445818464107210014928)) (node (node (lf 82209907429036952849055752) (lf 131953878499386) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12819226795) (lf 15101272277) (lf 141304224555201)) (node (lf 84628054144109948558278664) (lf 1405158271735889944) (lf 12986944728738600517712) (lf 3359035)) (node (lf 53328528777233) (lf 581699) (lf 15906726059) (lf 3482023))) (node (node (node (lf 581639) (lf 94569274638376) (lf 581639) (lf 581639)) (lf 792726454291169416) (lf 16174948497) (lf 13651140118577370775602)) (node (node (lf 1220629) (lf 14362894422) (lf 1220629) (lf 1220629)) (lf 62126769446929) (lf 14967070875) (lf 3449251)) (node (lf 10404368998033204142098) (lf 139100906021021) (lf 811043) (lf 3293515)) (node (lf 123705863938193) (lf 15503909063) (lf 139104396091627) (lf 3539325))) (node (node (node (lf 11342651529) (lf 102266124582956) (lf 11342651529) (lf 11342651529)) (lf 129205167055019) (lf 12544182333624451366932) (lf 8389615723)) (node (node (lf 86321931657349) (lf 15435874383) (lf 86321931657349) (lf 86321931657349)) (lf 132504104607913) (lf 123709890977949) (lf 3522841)) (node (lf 103914386186389) (lf 4228309023) (lf 108203214755541699262988326) (lf 3408215)) (node (lf 1351717) (lf 972891882010476680) (lf 7449927727) (lf 12482723847))) (node (node (node (lf 647215) (lf 13893025846) (lf 647215) (lf 647215)) (lf 8707655931444491223180) (lf 122060220711062) (lf 16980484285)) (node (node (lf 100615985504407) (lf 131955757547606) (lf 100615985504407) (lf 100615985504407)) (lf 4228309015) (lf 6510338135) (lf 3326251)) (node (lf 6375858207) (lf 1441187619047604256) (lf 136905372803303) (lf 3424613)) (node (lf 94569275629730) (lf 1053962173398220994) (lf 13577312605488510992432) (lf 16912449543))))) (node (node (node (node (node (lf 1204357) (lf 100065759117336) (lf 1204357) (lf 1204357)) (lf 56627600613411) (lf 5167947789) (lf 132507192107241)) (node (node (lf 1302663) (lf 131953610063926) (lf 1302663) (lf 1302663)) (lf 3288719399) (lf 53332287332377) (lf 1720442135784570974)) (node (node (lf 118209782145171) (lf 16644833376) (lf 118209782145171) (lf 118209782145171)) (lf 12752183446) (lf 123710025195735) (lf 3211569)) (node (lf 10671579287) (lf 106115557105825) (lf 15638257833) (lf 3424615))) (node (node (node (lf 11074084997) (lf 102265050841116) (lf 11074084997) (lf 11074084997)) (lf 8486285992611741450374) (lf 1712209) (lf 9445818463007429755056)) (node (node (lf 11879587985) (lf 12885549120) (lf 11879587985) (lf 11879587985)) (lf 8781505959783715651750) (lf 16711950553) (lf 1157563659344281824)) (node (lf 119307817394327) (lf 105015911211163) (lf 123710025212121) (lf 3547567)) (node (lf 87045020344130017658339344) (lf 1613893) (lf 8389501035) (lf 3539315))) (node (node (node (lf 1122313) (lf 13087604776) (lf 1122313) (lf 1122313)) (lf 1044931881915941000) (lf 5704933395) (lf 974951)) (node (node (lf 1946361877) (lf 16107724912) (lf 1946361877) (lf 1946361877)) (lf 132503030849709) (lf 51133398294557) (lf 3178765)) (node (lf 102815008776339) (lf 1135011022429847708) (lf 7315431461) (lf 3342673)) (node (lf 123708011454609) (lf 15638077639) (lf 132507057627309) (lf 3473791))) (node (node (node (lf 42334217805837) (lf 117659287601196) (lf 42334217805837) (lf 42334217805837)) (lf 1417261) (lf 48934106587207) (lf 1007675)) (node (node (lf 954846693886673028) (lf 2031823) (lf 954846693886673028) (lf 954846693886673028)) (lf 450611) (lf 123709890928797) (lf 3522845)) (node (lf 8117414157133615939732) (lf 106115691372719) (lf 130857454854342) (lf 3342681)) (node (lf 303139) (lf 745549) (lf 1080995317913600174) (lf 14228185172)))) (node (node (node (node (lf 1335431) (lf 13087473688) (lf 1335431) (lf 1335431)) (lf 88858040197222780681601030) (lf 15906480325) (lf 141303419363537)) (node (node (lf 927837191354318982) (lf 12482797626) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243495) (lf 119311441764505) (lf 1720439936224313406)) (node (node (lf 7896026205551422750854) (lf 138553901154406) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 532535) (lf 1008928926440472734) (lf 3473717)) (node (lf 14966579351) (lf 869299194305052832) (lf 16712016041) (lf 3359083))) (node (node (node (lf 11074183301) (lf 116558702215196) (lf 11074183301) (lf 11074183301)) (lf 89464347790445215167578120) (lf 12396644407632502292496) (lf 974899)) (node (node (lf 1204243) (lf 123158187999296) (lf 1204243) (lf 1204243)) (lf 62126769446959) (lf 9150593986187843240088) (lf 3195139)) (node (lf 972865490711134344) (lf 855787295844155546) (lf 9445746397716005191888) (lf 3211591)) (node (lf 106113677910169) (lf 14295867589) (lf 7584194605) (lf 3219847))) (node (node (node (lf 9731907717) (lf 117659019165736) (lf 9731907717) (lf 9731907717)) (lf 58827831877675) (lf 48933972369477) (lf 7986798647)) (node (node (lf 5704458261) (lf 16913031292) (lf 5704458261) (lf 5704458261)) (lf 106114751766697) (lf 53332555767837) (lf 3211535)) (node (lf 1286173) (lf 4362592311) (lf 1603340847549022244) (lf 3342675)) (node (lf 2885984291) (lf 15637995657) (lf 1957999) (lf 10469212167))) (node (node (node (lf 95118293082253) (lf 16644407340) (lf 95118293082253) (lf 95118293082253)) (lf 103915728511147) (lf 103367511432038939215052822) (lf 208915598884972)) (node (node (lf 47830433718291) (lf 123159530176596) (lf 47830433718291) (lf 47830433718291)) (lf 3959873587) (lf 139103053652125) (lf 3309863)) (node (lf 2214846487) (lf 864796144299262110) (lf 1071984270166769830) (lf 3375457)) (node (lf 335909) (lf 1794253) (lf 62129856946225) (lf 15033491552)))) (node (node (node (node (lf 873787397950718084) (lf 117657945423896) (lf 873787397950718084) (lf 873787397950718084)) (lf 100617059377319) (lf 663631) (lf 132507057660081)) (node (node (lf 5435957257) (lf 117660227125306) (lf 5435957257) (lf 5435957257)) (lf 12819243183) (lf 16711885015) (lf 141304224751809)) (node (lf 2214797335) (lf 532521) (lf 53332690018385) (lf 3424567)) (node (lf 53330676293663) (lf 1153027620231053472) (lf 7449960491) (lf 3408241))) (node (node (node (lf 73735) (lf 131951865233436) (lf 73735) (lf 73735)) (lf 97318121824393) (lf 123709085556881) (lf 811091)) (node (node (lf 10403094675) (lf 138551351017536) (lf 10403094675) (lf 10403094675)) (lf 62125695672337) (lf 104576584825608357357961242) (lf 3293443)) (node (lf 32437539397651) (lf 106115557187741) (lf 9445746396616225063072) (lf 3195211)) (node (lf 106113677893785) (lf 1630279) (lf 8389501005) (lf 3441021))) (node (node (node (lf 92919001391241) (lf 16644374568) (lf 92919001391241) (lf 92919001391241)) (lf 102815948431523) (lf 51132995510293) (lf 141303956185305)) (node (node (lf 86321931657363) (lf 14362992726) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607917) (lf 68725718556701) (lf 3326223)) (node (lf 10478164982626875818004) (lf 4228341807) (lf 61029808365639) (lf 3490133)) (node (lf 11476967587) (lf 14564335753) (lf 62129856897071) (lf 11543085063))) (node (node (node (lf 918828891648401540) (lf 12214362166) (lf 918828891648401540) (lf 918828891648401540)) (lf 130303739076749) (lf 999917878962077846) (lf 208915598770268)) (node (node (lf 87421443301523) (lf 138552693194836) (lf 87421443301523) (lf 87421443301523)) (lf 169328146415636) (lf 1826911) (lf 3195179)) (node (lf 6375596059) (lf 4362592305) (lf 7047274537) (lf 3514795)) (node (lf 303109) (lf 1794243) (lf 62129722499121) (lf 16107233392)))) (node (node (node (node (lf 4630683653) (lf 16644243480) (lf 4630683653) (lf 4630683653)) (lf 127005338427555) (lf 1712335) (lf 9445818464107210014896)) (node (node (lf 10805715085) (lf 16644522042) (lf 10805715085) (lf 10805715085)) (lf 16040452267) (lf 123709622493337) (lf 141303956250849)) (node (lf 88520954929301) (lf 1531963) (lf 12986944728738600517664) (lf 3440955)) (node (lf 53330676293661) (lf 680003) (lf 16040943787) (lf 3506545))) (node (node (node (lf 1122439) (lf 100066832859176) (lf 1122439) (lf 1122439)) (lf 1044931881915957412) (lf 132506252353681) (lf 2072825)) (node (node (lf 1677893651) (lf 15033983072) (lf 1677893651) (lf 1677893651)) (lf 91880723694654925561987088) (lf 122060556427418) (lf 3457285)) (node (lf 87421711769747) (lf 106115557073053) (lf 6913024035) (lf 3342667)) (node (lf 123708011454621) (lf 8486466157489704943750) (lf 132507057873069) (lf 3359103))) (node (node (node (lf 6198790635083801870468) (lf 105564659515436) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 837765199746654370) (lf 12544200348022960848916) (lf 8389615707)) (node (node (lf 117108525703317) (lf 15436734566) (lf 117108525703317) (lf 117108525703317)) (lf 132503030800529) (lf 121510733455517) (lf 3195163)) (node (lf 121506572230805) (lf 96111964126363120197550110) (lf 108203214782563297027211302) (lf 3424599)) (node (lf 24741763391523) (lf 1044949476048404616) (lf 110620845065368920025317422) (lf 12483354682))) (node (node (node (lf 9961593105864873607174) (lf 116560447045686) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707709976289488486540) (lf 1777753) (lf 16980353213)) (node (node (lf 118208171548823) (lf 16644751446) (lf 118208171548823) (lf 118208171548823)) (lf 93696104730988573316399126) (lf 53332690001951) (lf 3440941)) (node (lf 10805829787) (lf 106115691421873) (lf 16175145191) (lf 3457381)) (node (lf 92370051022980) (lf 1679437) (lf 111225344864161882050265136) (lf 16912539772))))) (node (node (node (node (node (lf 1335429) (lf 102264782405656) (lf 1335429) (lf 1335429)) (lf 56628003282983) (lf 14027432133) (lf 141303419363565)) (node (node (lf 1433735) (lf 16644489270) (lf 1433735) (lf 1433735)) (lf 4228259887) (lf 1549291054346977304) (lf 1720442135784570942)) (node (node (lf 118209782210711) (lf 138553498501216) (lf 118209782210711) (lf 118209782210711)) (lf 12282282134) (lf 123710025162911) (lf 3260721)) (node (lf 12819095707) (lf 141300197728433) (lf 16712081641) (lf 3457383))) (node (node (node (lf 13221568645) (lf 105563585773596) (lf 13221568645) (lf 13221568645)) (lf 8486322024707295297670) (lf 62128917192781) (lf 1007735)) (node (node (lf 14027071633) (lf 13893107776) (lf 14027071633) (lf 14027071633)) (lf 1450033) (lf 15101272217) (lf 1157563658807279808)) (node (lf 720660063086346376) (lf 855787295844155546) (lf 141302345490641) (lf 3178821)) (node (lf 88521357631641) (lf 5704884293) (lf 7315742765) (lf 3252619))) (node (node (node (lf 22541129293829) (lf 11274936360) (lf 22541129293829) (lf 22541129293829)) (lf 1400875) (lf 6107619411) (lf 974935)) (node (node (lf 46731190542357) (lf 2031683) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783081) (lf 68725718605853) (lf 3195149)) (node (lf 120407194820755) (lf 1135012671898615964) (lf 1603340847951921220) (lf 3195219)) (node (lf 8264866511433774596240) (lf 14027382921) (lf 139104127393965) (lf 3506559))) (node (node (node (lf 9887797112474236461060) (lf 123156845821996) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 26941055131685) (lf 103367511432038939215151174) (lf 8255135803)) (node (node (lf 954848892909928580) (lf 16912449615) (lf 954848892909928580) (lf 954848892909928580)) (lf 483379) (lf 139103322218701) (lf 3178785)) (node (lf 8117414157133615939724) (lf 106115691372703) (lf 130857454854310) (lf 3359067)) (node (lf 3020234789) (lf 12175328519692063703106) (lf 1080995317645164718) (lf 14362001415)))) (node (node (node (node (lf 1335443) (lf 10201194520) (lf 1335443) (lf 1335443)) (lf 88859811084653856798556166) (lf 15906611405) (lf 132507191877809)) (node (node (lf 1187857) (lf 12482895930) (lf 1187857) (lf 1187857)) (lf 7449600047) (lf 15101272279) (lf 14093861976347205419070)) (node (node (lf 1253401) (lf 16644964464) (lf 1253401) (lf 1253401)) (lf 450601) (lf 1004422578034032798) (lf 3506485)) (node (lf 14966841503) (lf 1153027620231151792) (lf 1925227) (lf 3211631))) (node (node (node (lf 13221666949) (lf 117658213859356) (lf 13221666949) (lf 13221666949)) (lf 97318121824421) (lf 12396716465226540220432) (lf 1007715)) (node (node (lf 1543675923) (lf 126456722931776) (lf 1543675923) (lf 1543675923)) (lf 26941055115281) (lf 6376104027) (lf 3227907)) (node (lf 972865490711117960) (lf 103366643761306) (lf 8302034753247350751392) (lf 3227975)) (node (lf 123705863954585) (lf 13758931077) (lf 68727060930637) (lf 3375485))) (node (node (node (lf 92919001325701) (lf 123156577386536) (lf 92919001325701) (lf 92919001325701)) (lf 10994736874783114616866) (lf 48933972369429) (lf 17249018089)) (node (node (lf 1946329093) (lf 14227767375) (lf 1946329093) (lf 1946329093)) (lf 97318390276241) (lf 68725987057693) (lf 3244303)) (node (lf 18143888236565) (lf 4362592303) (lf 1603340847951675428) (lf 3375445)) (node (lf 2886000675) (lf 14027366537) (lf 62129856929895) (lf 10470088732))) (node (node (node (lf 95118293049477) (lf 138550008840236) (lf 95118293049477) (lf 95118293049477)) (lf 103915460059301) (lf 103367511432038389123694614) (lf 208915598884956)) (node (node (lf 47832447049751) (lf 126458065109076) (lf 47832447049751) (lf 47832447049751)) (lf 3959840803) (lf 9298167940976811344076) (lf 3408169)) (node (lf 4228128799) (lf 864796144030826654) (lf 130857387475110) (lf 3408225)) (node (lf 2751766533) (lf 1925325) (lf 62129856913489) (lf 15435874311)))) (node (node (node (node (lf 1089541) (lf 123155503644696) (lf 1089541) (lf 1089541)) (lf 127005338443943) (lf 647239) (lf 132506789224625)) (node (node (lf 5436088337) (lf 123157785346106) (lf 5436088337) (lf 5436088337)) (lf 16040468655) (lf 14564384921) (lf 141304224686305)) (node (lf 2214797333) (lf 532505) (lf 53332690018337) (lf 3506487)) (node (lf 53328528777241) (lf 1153027620096835744) (lf 109412288176133265261609002) (lf 3441009))) (node (node (node (lf 188423) (lf 16644276252) (lf 188423) (lf 188423)) (lf 128104447402121) (lf 16175079633) (lf 811059)) (node (node (lf 10403111059) (lf 14227767363) (lf 10403111059) (lf 10403111059)) (lf 62126769446953) (lf 14967087323) (lf 3326211)) (node (lf 50031738724379) (lf 139101174472891) (lf 843875) (lf 3244363)) (node (lf 123705863938201) (lf 12027664488512300269574) (lf 8389500973) (lf 3473789))) (node (node (node (lf 10268844169) (lf 138549740404776) (lf 10268844169) (lf 10268844169)) (lf 129205167038635) (lf 12544200349672429731908) (lf 140754200363224)) (node (node (lf 117108257235091) (lf 15033172047) (lf 117108257235091) (lf 117108257235091)) (lf 132503030833297) (lf 123709890978005) (lf 3490065)) (node (lf 10478164982626875768844) (lf 4228341791) (lf 108203214782563847118798918) (lf 3539285)) (node (lf 11476983971) (lf 15638077577) (lf 7584210991) (lf 12214255623))) (node (node (node (lf 918828892453707908) (lf 13087719478) (lf 918828892453707908) (lf 918828892453707908)) (lf 6936768500368374268044) (lf 122060287959190) (lf 17249050861)) (node (node (lf 100615582834835) (lf 123159664394326) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 53332690034775) (lf 3244331)) (node (lf 4228112407) (lf 4362592289) (lf 62129454243881) (lf 3375461)) (node (lf 95119098552483) (lf 1925315) (lf 62129454063665) (lf 2031623)))) (node (node (node (node (lf 78582687194285503361908741) (lf 138548666662936) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 127005875298467) (lf 1695943) (lf 8892402629997261095088)) (node (node (lf 10805715081) (lf 138550948364346) (lf 10805715081) (lf 10805715081)) (lf 12819226791) (lf 16711885013) (lf 141303956250817)) (node (lf 84122774184073) (lf 11585104751532957909034) (lf 12986944728738600452128) (lf 3277119)) (node (lf 53328528744465) (lf 811075) (lf 130857723322538) (lf 3359091))) (node (node (node (lf 1237127) (lf 102265856147496) (lf 1237127) (lf 1237127)) (lf 8560081976655523119240) (lf 8855446076609906966672) (lf 2040021)) (node (node (lf 1946329107) (lf 15435874371) (lf 1946329107) (lf 1946329107)) (lf 91882494649641645491191848) (lf 1810525) (lf 3514795)) (node (lf 102815008792731) (lf 139101174472877) (lf 7315677253) (lf 3178833)) (node (lf 106113677861009) (lf 15637995717) (lf 139104127639725) (lf 3383707))) (node (node (node (lf 1155085) (lf 11543371820) (lf 1155085) (lf 1155085)) (lf 1053937981860438178) (lf 12544200349672429617172) (lf 8389615675)) (node (node (lf 117108257235077) (lf 16107044943) (lf 117108257235077) (lf 117108257235077)) (lf 132504104607889) (lf 139103053766813) (lf 3244315)) (node (lf 121506572181645) (lf 106115691405495) (lf 131407277777095) (lf 3473751)) (node (lf 2751766563) (lf 1044953874094915720) (lf 132507192090855) (lf 12885426183))) (node (node (node (lf 1187975) (lf 117659958689846) (lf 1187975) (lf 1187975)) (lf 8707709974640019669132) (lf 53332287348821) (lf 1153060608667254972)) (node (node (lf 118209782161559) (lf 138552827412566) (lf 118209782161559) (lf 118209782161559)) (lf 105015642742935) (lf 6510338079) (lf 3457325)) (node (lf 10805829783) (lf 141300197744829) (lf 132506789404841) (lf 3539301)) (node (lf 94569074278532) (lf 5436448837) (lf 13577312605488510795824) (lf 85772107743256))))))
set_option maxRecDepth 524288 in
private def p2296213 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29cc3d9875b0eb21dd43aa8a5108ae1b3405d80cd0186034c06883a51082202441383d907c607b41da8057050619ac3da87a90ef6152431485390a76119c00084f712390a0e313865d0cb6119c23583e709fa03ac39a81290f5a069c1414759899629aa3a9c63f1152132c22085a914e215e44208a6d0d9b132c5288457019a0e9453b88088bdf18fc45484cb085610942d48a710bde29a426584410b52229445087df0f5e1ec43da87bf0f661ea43ac87950ea61dec5288457019a030c06983a5101212ac4e788410af207b42fd8549055618a429b853b115e00042c086ad07b21eb41da86cd08ce13f403e45ef8c7e22a42658441084a16a453885cd0bde17cc536863f115216a453987b30dde132c5288457074a29e2538c47f14e129fe459863f115222b445884cb0b5229cc3d9876f09f6146a53ec05b048529ee5368a5094f316a40668809095629dc42081ed14f21ed43d4877b0a9214dc45785810ace0f8c1018045045929e62d4867494ef12ac2c68a7580b60f8a539c4cb0f6219d2538c8a914df18fc4594a6d8eaa1dd4535c7b914d319643354a67859a0e3a532c49108ed298e49487ae94c3197c267866e8e7b1cf41f34993860e0c1414f899294bf11dc1e5847a94bb294452dc70b0cdd296631986370ce6295e3be854894ab12ac2c68a5380b60f7a528c4cb08b1293e2c384a50cad29363188458949719cc524c70b08b1291e3368a4592b2180a521c21112c10c9e09f832694830b4c161808c8e070af4381807c947f065c29149ab8cd61df64d5877c8db716a433646c18d821b6a51ec6cd00f928ee29b8556924b249417a41898312052a51cc0ff025528de10c8302946b041418347378e6e0f9a519c0ff08f1288e05b8a229463152c31a845a945f0d241814a2d81fe0c12515c0cd08b528a616d8624944f048c11d4a258b16189239cc21106050a0e366808d050601f2359c3e70d661ce2511c18502952886339862f0a9124fe0d7893e943f03fc18349cb8cbe0d4c32489cb0cd92876323865909f6132c4e4c689139219ba50dc5490c5e19b250cc7bf0eb108061af832a83f707ec00382008e3f06fc16c83948da31b443c8871e942f02940464a158b76186a509c5df0ac9284607d808c928b251438d47bd8f7a1efc38442c985920232507c05107620f7a506c2df05960232505c0a5052e0232504c0ff1369281e2e984fb0d15281629b854894071eb43564a018856180a4ffc585077927f632c866c93f70b9c17a892f0cd927e62cc85e505460a7419449f7831212ec28549f5888211a2346c2030432242c29b86450ab11a2e34686270d1527ce332831e93e306d40db88ac935f0a8414b82428d771aec17a86330c7219bc22e870b8f6a1afe3d487528d771c2c38786bb0d7e1ed43aa89ae8a5705fc29549ef859a276a4f6c6330cdd27ae4f0808d027e0dac19549e184a627824f4c29f0485279e2e985f893cb0eec23d49e38e6a0f9a4f0c3690651277e38882f493bb07dc0ec49db83ee08ea4ecc255065d26661b0899893af13ec34449bd82fa0cac197818113792756160808c93a70da404649d1842a0da418049cf8b1a26fa4e6c3670719272e34489c992aa1eba4e3c24303a609124b3c4cb0a451e064b38780938b0d7c18249c3842a02324e0c2c9048526fe25586569287250c17a49bd853602324ddc5d30ab126e61688244936f086412047318f221cc24dac3bb08f126ce32c85b70cd926c632f866e935f1174318866e935b195c31e86a6934b2694203452b8a56072237fc26b0dfe19b24d5c79b0f6d26a61cb8181071d269e1088306934b0f841ef83ad087d268e31e88b49343070c254812c933f00544cec3a107460f7a4cdc9250a9526661b1808c932308544c8499784220c024cac29513270604046499186ca0c024c7c41d083e0f82372c6c10dc91bfe3db879b0dfd2636163808c93171e543bcc7b30ef12626122824303a607fa203c3e107be101c1d94987899e055a4c2c44108b5260e26a8672930314dc40c495b877615aa36ec6d90f5a1b723a8c95b0ea125fe4bf82cd05a222c24bfc85d05b621aa4bec4a101ae04aa37ac7ad0de922e645c801492f710dc1f049798956129c48249778956128447949758f521dea4b9c2db0c3925c616d824292df12ac24b88fc92db0b6c311496b8d0a25a64aa876c92cf1efc3c9496586a61a224b1c07d07ce1b343d6873492c30c0c183818b02151dce3ba877292bf14744aec7b112b71ecc3b7495992561e524abc9550f251e163d4878492ab1efc3de49538f0a1ea43e14951830a02dc084494f8ba617ea4a6c4f50d091c563d48714929708642b5494988d2251e3e1875d8f521d72388c6c10e211e7e31d866f0f3e25163df87ae928724b4387494189aa19ba49fc1c1011924f63cf863a92770b6c0d68394927304fc195493780da0a0236ac7330d7301f435c86d4926b133c28e493380da02aa498c1d7044d24be48c87b4925b1afc3aa492b8f661ec2494c7bf0f011c4e3df8712924f000403e86ad0f5a1b32358c0010d5f1ac435749258e1a248e3cd877c8e471b0439149218f661d4248fc001123b0f9c35787a70e6d246e1fc84f292331aec38549178cbe19b2381c6cb0f561c0a48ac339064a09f20ddc1bb035602322eac57f0432090a1fbc3f70029082e10585d50ab1) (q (ReplayFast.packedGroup 6 0x2c2e4ab85fa96130e5c1c8836714812c1e1a48aee95ef2bdc23c4b05876a2c0e2e6856496030d3c1a886b495ff14dc2ba854895fb19941a589d695f707a42a44af992422bd24c5c98b0bf52bde083850b08e52bd624280c7099a1162579c29f04492bc633289d695df19945714aed8aca15ac15085e495d71a144a3846695d31304264873c95cf1de43ca894e95cb174439249d78c8e275a571c6450ba61a1a570c6b50e5e0ee256fc02b02d12aae2c08566951b061c0c784bc93ff0cfc2e1867e923b002448e49fb89f213fc4b142af849614f40e84061855e018413549eb888a11624f1c3bb0b0215924d2c02b0ee91b762138962849f1654079c0010df2093a058c0b102761b74079492792aa1a1a48ec01300221dd2349c6950d2622b2466c249124d232622f8523074a10941f148c58562180a460c24b13e522f6267819d02a922ee0c280b7021922e619c806d04ed228e16782c1157d03d606b80f701ea049c4e88055011921de1af8333071a290407d8304908b0b341c6482b816a0caa406c057087602aa174c2e905d61ac23f4c13f06d60cb23e7c04b01551efe19982c305a60c9a3d9c53b05ad1eb62d4885281eb03d40a280b8864f2664193808c8f5704bc093848d02191ea60f688208f4f09f413b85bd002600240fe47a5867227aa326c65f13f50216042864c802b1fd400a47998fda1e623c6c7fd0f191e1e3e587868eeb1fe43ba476b8fb21daa3b4c7e10ed11e8e3f288b88ecf1fa43b347618fe21d823a6c7cf0e991c863e987208f43107c4ff43a380860e8a3cdc2a313490fee020891c877b107c1de43b9882e0ee21dbc417076d0ee61cd83b8876f0e6c1db401380260fea004c00907f5004600883fa802b231400a4799917a00523c6c8cd00291e1e40680148eeb232400a476b90ee00523b4c8a300291d9e45d80148ec3230400a474d90560052390c84500290fd61fa801487470e8c00a43eb87d600521d0c3a100291ade39086b68df71c8437d46e38e421b8a1f3c76b07cd01f63b5807c80031dac00047438ed61d0a364c76b0d9111263d384488dd71e9c375472f8f4e1cba365c7ad0d951c963d689e28d5b1eb435646c78f5a1b1a35ec7ab0d791bce3d586f28de31c9437847018e4a1c0239dc7a90e751ba63d986e881371dd404d474b8eea1d8200fc79b003d1d263cd87988e8f1e6c3c345978f7e165a25ac7bf096907463df81d08c771e9431d473b8f4618ea374c7a10c75165e3c68596896b1d9c25a46d78ed212d2224c74908911b4e3a684488d9f1d2c22446cb8e8e11221f3c73b07cd074637481d081371b5c04d407d8da601f235ec6cb00f91ad6367807c803f1af400f40018d6a000235bc6b7000126962cc86070bc926764ce89a4950f00fc54649f994fe2a1a39ac41b0e6926f621189f88c9b022c4de4407933a101a105c64d041529ce0d38aaa949f0d7c53947558b161d52507c4a1141d27fe1d189fe8a57029c295420d80720832078c03701e1083e01c820e88930e74224442f882a10ba2eec41b0bb90eae1cc83aa809300d402443b980760ee21dbc03b076d10b620a842c81e700dc07947598afe1d62505c69d149d24c62118a0a80bb00f402e443f883a10fa085c03f0215043601f810c821300fc084491d853224c2112c0410449088e0208222844f0104113450b8842142a2f1c4230bc5179621185e48bcf108c2f3450f8842143a286c4210a190ef61d183bc8bd3108c2f4429d853a24724fbc42113ed254601f895095bb174c29b855895b729343374a5387761592501c3bb14a51b460008a030db10d7634385fb05561a142fd817b05721b441ae4ad98a8228aa356c6ad00012b5e025823a95ab01544f7471b8f7e1c6a4cac0a513292b4e31b854895a30414182493d859e023216bc7bf12790b1616b82c501192b3e12a8328959b03d405c46af81a604ec00086af0dbd1cd61f385dd0e6a1eb43c74acb8546023203bc055150204bc208802900ed2b263428ac789ea11ca562c10706092b0e00380e6958307e411d4a49949219ba23ac0ff08e92afe0468abd807e01041804abb80b604ba12bc25706511e460a4832a8e0f140c28089628dcf1e4438341a580fa069436587ab0dcd2ae6041808106e12ade210841d0a652ad632c866e8da31b4403e493385aa06e449944ef881e13ba499c43b12652ace036816295330d243664a87950e2a621d9c3a107652ac654383b307c52abe0a684f2955b16f43104aab81aa2aa607a8128954f03e423b4aa588821162551c423083e15b2550c305060603ec4e14a9f81fe04a254eca8906052a6e10a83029533188c312840f0b320fea54bc02d01cd2a561a485cd0d0d2a4e02d812c952303ac2344a8f881610241ec494d8b9a2532546c391072e062c4c64a8b81b604ba544c36706ca0232543c3a107460f62542c2d913192a0e07f812c95030154055491b87de246a53fc423083a188a53cc6290a9129ce19a832a88d711042354a7188a60bd2535c4f508ed24762ce825e8f6307dc12a82768ef707dc109825503b11d6610b85e10acd1d5616e875380b2090a394c2e705e913de22384f708cd1b3632c8688850722b453888b114fe0a0c45946ab8f561aac00045ef8f4e1ca2141c42b084e10942d48a710fc2229c45288a10fbe18fc4548441099617bc32786510ea6) (ReplayFast.packedGroup 6 0x16a429b81ed0a9225d43da8652912702ec09746538c7a27f444f44f78f6a19d215bc63d113e194c31f86510c9e224c15b888b0d3e1a8444d88970b52132c53487af0f6a1edc49486bf0e9213dc54f844111292a7e44d8a9f08be0e9457b8899147615cc4f383b5084a0f6254fc0bb01a203344128807036a2a7a27bc63d113e18fc44982b711161a8444b84cb0d3e226c2d48a690f6a25d435f86510ca6115c52883a509ee2dcc41f42b796f618f444f863f11260adc44d869d112e132c32c866f0f6a1afc3288653175622542208457074a2dca5d5c37317560c5c4034bab80b603fc1828307025a0a7c0c0836c96eb1ed44fe4b738f6a1afc31e889f09961164066880700b629dc2128b749607080c5b942b78c7a227c2d483730c9e19444fe87af12520c5c18a8807107e0adc1da8a3b113208645814ba9869e0d444b14a698c7a29a444f4ba78bae17444b14ba5888229762658a5c974711040668a5092bf257c3374b95804600b4120459b8b36098a49ac197126915b62c1856c970f0a8c1b6495d970e1dba057c0af01e11f6e335895d0a35194e5ca889b0d3a225c32983730fb6201c23e863f112611fc44a8b9d81fe28b423b8307053e063c1b64b958c7a227c32983730fb6201c23e864f0b5227f43d78929056e0ed451d8899160608645bdc315107d2c0e2b3830706060a8c07d836c947715cc32285d314750ade2d489fd0f5e25544948659146622543238b0306920c0c10182b711322b762b98adc856f16a44a58565107e17342bc82b716d52c0e571868716062262447c5110d4d194e31e889f11161a7c44d85a90c7a227c44586590d42225c34f889b0fb6201c23e86530c7e224c265847f0cd622543d78a2d15ee25541a48b7a8ca7222c2c088990ca62e745ca47db8fb6223618b888a8fb71a8444b84850c7513de2d4857903c2132c3ed888d111e033406981ed0186201c2a4854f162a1ab435886290c5e14dc1d3872d0e6e19ac44c84ab07721ebc50c84f7141222525d0c4cf15692e7e2e98b6a973b0bdc31e889f0c9616a429b858d107e15c43ed888f173a1ddc4ba89550f2e174c32c835c973b07b42a4465391221f743298305151206fc3c0c05702591b8e1e681bf025906ee25f84a5086e1b8c296818309ea06ec41284d50c7718fc44941bb91221f740dd863b0c460b241628293107e216c2b388990aea196429b8b668c7717342f088990cb2191434287c1125627f20d5c7dd0b4216a444d84370b0e1b8c30d8625035624c22a2c63b05ae1c443a787af05ea11742a286728e2f29041c747158e2e1c543a587c30f011d463a8851c92930c0c183834901d625243454b9b8d7a1b140334b8f8cc22e3a5ccc5d70d152e5e2208466972b03fc44a4b9381d604b25c8c5d315c61a2c33089fa971f198c4b14b8d8cc61a1236ec42b0db92e2e31a854c95ff07b457f478188d218c44eb46018f0218025c4c5ad0bf52e1e49084588f031e042ab4b558c622d8a074c9750f2e279a071c0e3000a03a24c6cb8516aa2a240d4898d071d2e160dc82d9072d2e0e2668b81888211642338b7f92421d6a5bec2d70e112dee57188988ce319c44ac85fe96f304b40958b778366039a5bac4cb0f6a1ee435f877314a2148c05d8191025d2dce3158441088a156c356872d076d2c7e18a8b1e96e310c4209425f8532097a363c1410655097e0eb825e85930b74164406982aa055c0b980690d8e28f25b7c203145d2db61db872f0e6d081e2ac8557040e1b5636a83b694232a241818305044228420bcc5a702f1255e34289570bf12dae4fe8b6992b217ea5b3cb5f0b6e2d9649187b70cd92d8e32384fb0d092d8633689590bf12c163238a1912aa119c582868496bf16dc57d4111890a04425aec5470c6a115a371c69d086e129429a4591863e0c842c8813b0dc61cf25adc5b10562291a4b5c96b0a352d6624084cb0cd61ebc3da87b914321afc3b9811096af219c19e8830930b12044c24b4f890a132c5a7866a92cf1204552419f890a10ac0cf896695ef0eec2b2856b15ee0a841fc85e48223132c220864709f6294423481110a392d56544839096a712145284b51826e05c25a7c7b50d7e117a3c7c29b04c505e629c8afa82db05b40bc851c8bbb1e3c2ee4b4d85de14ec37449418cbe25025a5c7370a761ac25a4c57d168f087c2b34937926e0e325a2c3530d0d2d0e191831f02e604ea5a0c5d10d0d2cfe20a84190a350e761ce839908ad078629d81e08b9f173c2ab4937926e2a22593cb15164e16ac3924b3d91d2004c00480110f192cee2e68a529673170c2e388e1002600240088014966f0d6c1ac8a3c966b0ba439b41e183c21522599c19b0a452b963018ae5085628f2598c4c10a392cbe20a841b0c011ece39e86b705de1eca22dc4270992146a200c4590802116a257c443026e131425784b4965b0e741cc845a895f110c257845882e3110c26084f9096905be0b781710d112cae20d84190d092c3e33284ff161d2b9630185fb084e2b92594c66506aa175c3434b27962a153c1d38724964b215c31e88549647055c22f805f074a00ca58fc849163d2c8639d87c2963f002400980110e412c7633282d696370cfc5844b198c8a242a58bc5d30c8a1a1258ac5a30a721522589c44309821162588c5d10b4617ea587c3570d112c36044808105c5))) (q (ReplayFast.packedGroup 6 0x301646c88d117f22352601c04111d20c444448211042a2fb43c64bfd8d4216341538245047a2f3c5fe8a63840608441098a6298030c4443e8bf911012ffe188887e94c718fc188865910fa220444184cb0c8a174c2d48bc514c619aa5fec6a10bd618fc02980410b1a2ff41d187a30f320e841f58bf9087e1d9c24a83d897fb1a8431f8bf517ef2fdc32c8203062221f444084cb17f221fc24a8103042e16a44418bfb8cd62f8e3228be282070104113808d020626d25fcc65917462d643a785ed0e2d2fde188887a97eb1a8431f80410406085410c8bed0842236446e88d117ea0c1452f8349143a23525fac64501d604145aa88d497db2a245f64bf3862e229a5f8c31717b621ca5f7c3170ed12fb65ea808c97d70c4444242a18c4a188c1508be98b3217a25f3c4cf032e257a5f2c92b13652f8e2e987af12522f125aac4fb0ba62f143c487850e961f0c5aa846881170a9c2c6823d048a2f3c268863f01152f76176835305f9254e32b8809102a206442d869f0c7a205c40d881f0ba619645b18953178b14dc2b9855881171634045859108fa195c2408bdd0c7a2f6c42d869f0622204c40f88171036192432c84cb0b5219ac5e28819077626d40c68472890311f45ef885b1152202424088aa97bf2f7c5f088ed090623aa5f0c485090223da5efc813102e11fc40a4bdd8b1a0104045859108fa195c31e8bd7011a085c5ed885b0d3e0c444098819103e205c40d86490cb216a42658bc50cd52f6e188880897b3216c34f843e811711f402980410b1a084431f808b042a02345ebc3e9083a107c01383d8811718fc5eb808b0ed22024080848509020c1445688ab031e2992045c08b08fa216c5448ac5060a04043b3847f0f312f5e04588a90f462a245eac1010609164623e880510e6216c44084850c7e21f2268c58d054e091411e8bcf02d70dd40298041062e0c34407881110162014108821504321e1c04688190c7e18f4056816b020214dc1828813103e063c0c3836b14be02e431d86650c8a205407182e7088205343cf82d70e76134426187af0e3a16444fe4bd38b1a2f4602d8244979f16345e6c05904892f2e36e85f30b2d2f260c2810a978f0eec4da8aed08e603f41fc850a978b1edc3a487af12aa15cc2e989e70a2a1a125e1c21f060d249e0948023025905ce2b986590c8a174c4fe8b6b0f5e0dd449340f192aa286432c86470a0212d423786cd02e603c25e0c97515a72b4c17a4bbf977e210418b8800977f0c5418c8808977b149c420830d1079149e18a830f10e5009e01383b2809b0eec4da8a5308e615ac576803f08460a84283852707de02341f083d9009a0eca5ddc84b109e11fc4264bb98e1e246449687b515b52ede21c83e2976b13544b3428391560a0c45a4a6185ce29825d9c82f0ffe2e8c4164bb1800a003c0fe41498b060864551863f1296159c183830300860a8c0c5808d0356052407b8055048612ac4ca8a97025d06ae11e80a1048105262c1821912960c0c2b382a31546010c183818b011a11c432b863d176206ac1af8149059e1d4a0a4c34702921d542f2414987f2167419780b7029111c6021830708e20f2c4b082410486001400782cf03fd2ec618e82190606160c2b382a31546252c0218307031602345c383810ea529865d782f50e1e246449687b514c223d447f84cd15492ebe06880c5102524f614a893c975b133c4af4a1782fa285a5d5c8e50b8216ec48e4b7b85360a7c0ec4b75949a19aa5a5c53916952c2e16c82c715120234184c0fb0611295e07b897c8e4f295c4d946ab8d561c9c1d54a6d81f604b2522c12f02fe04aa142c289050a1562502c1e50d6125a60f6854e84c70a0413b85bd04c504f60dc813c9137177c52948958bbe159a448c63b113904f60d4808c80eb04f40b28163082201d204ac1b5072d024e04a80930a4118ee0d58871062218ea3eec5730fb9223635081bd072d216e350865689ef25d427b483f8d1225a428e480796161a1a3eecae30ba62c2a31dc1ab10e218ec187883e8e2f25545b1463b8e2e1f740d588710c7a227c32c866b0f761c4444681ab10e20b94403805b0b1a12ac31d812f01760bd40ed8245059a07c442d463b900e273c0d5887105ca016c2c6838b036a091441281db05ea034431d4717900e12ac0d588710e2e22323eec891112e18f43ee889e9123201c2c684ab035621c432b86a1111b0c3444547dd899618ea38bc63d113e1f7432b85890e2d1f7631e889f0d3e1c5e2d4889a8ca7076c11e45298b5227f20d5c1ab0c750ade2d481ed140909ce0dc81a915121c5a0e3ca450ce906ae0d5889b0ca611f431e889f0b52125425584a5112a201c44b8ba3099629b20ddc583129506ae32981ab0956201a0d5c88d0ca60adc31e889f0376216c2db81f113fa2dd4066847d0f761ed438886bf05ea18e40d5845883772dd4066810f0ca60adc31e889f11221f740e381bb069219642948b09067a209426a866f0f6a1afc4b382728a5318f444f81c5112e2874139c495112906ee16a8395071e027c053862504e609140dd41c785aa2a24182839506060e3c0bf833d011a071c15085290c452dd62c481bb863220fa0d5c63d113e12fc26584d5112e20940d581ba96e7163432b4a9f92ea2dd2534c5870cad194e15b86570ae218f444f85870b02163444d8899107e) (q (ReplayFast.packedGroup 6 0x26045fe8317115a0a0c45484cb17461afc3b884fb16b2109428d45218eda28644fa440182d60c5c1ea865f0b1a195c24f86c7092a129423e816b0116076c153840111a21f9447688eb1152263419e84fb10c626cc2db87af0f7219344aa8773022e2d8c29085cd0be6109431188f08803033417387290e121c3c496840109962ee2200cb2d0cbe1fb446b87eb11ee11044b389850802130c1d4864705ae14e429b87b3120202b410c89608d8f0f542c68657092a129424f847d02d6022c0ed82a70d8e05244af88f711da20c42208317019a1354456845913021d5c31d89ed8e221ca24afc657092a127c0ed82a712be27b431d898117fa1104515c317115127b632b849f092a11f44f686690882298441749ed8cd22984416495f83b60a9c4af88eb11de20b418b864b0a6e2ebc45489810c76197c39482e716f926061af8303060a0e541c781d302fe042c199800503fd257e32b847d12be2ecc419882f0e9e1d5c18b80cd0c96286438888270e5218ec1af84fb15220c124afc4cb15ea1afc3da8ab492bb0d7c1c746c78d8e208c2c68657094a22041ea849f10fa05ac24a887f08822bd435f87b50eae1c4406384cb0116076c4f682f48d8f0c440b543d582d6022c0ed80ec86f32be43ad40ed8b1a195c24a84a5093e11f431e8a650ffa23fc3fd88e711d2232c47a890706220334323844109f622241bc898d066a18ec33282e705ea1c243878a1905ae24b44fa853914562c4c20080ed07521eca1bcc63d09f6110432b847d1072065c266875115e905ae0b58c0e85e316a4240416b87aa05ac402837910361a7c17843798b1a0f54045816b100a0de440f86590c92076c153830d10121a8440b84cb12ba200c0fc81f70f0e16a433587af0f761ed44aa86e512ea120440c86c713ae1a1c59d88148d8f0d241a9863b06660cac363838d02621ffc0c880d102a9257604583d502d620141bc881f061a2024350881709961964324880b0f92203c0ed85b105520ad433587af0f76255438882e505ea034c06187310d5a14ec22847318c922cdc51e84ff0d11114633587b512ea1534228879e890314dc2b9854886f31a54178c30d101105ae283808b0c7e204c1ea88110f96076c153858d0cb22574178881b0b5205ac40b885b10120dd44fe87af12aa2b8c40c8219060e0c0c121856703160164565416b903616a42c683d50c7e204c4ae865905ee08a428884cb135a19ac1b987af063624a438c8731090205ac1bc88148903144440d88130b1a120423f837995ee0edc51d881885e3257432c8a0b0d3e205c40484cb06ea0de450e866f102a1ebc4aa895f05e21aee366868b0c8a1734529881885e31964265866f0f5e255450e881510161f2440784f509f211cc1dd88190c8a14dc34385d913021aec22782f105ad2606229844d07520e9c59a854492bf196433787b90ee61ed44ba87af12aa202c3e4880f054e257c29184f509f213fc212809908e60eec40c86450a6e1a1c2e682890bb2187c4b185a107fe15324aec47d094a125440b8815099605ac40d869f10120dd450e43d5854e163432b847d093e129424a8813102e205422084fb0c7a207c265865902d6206c080c3d502020bc45d2495392ba14722f6c243138e089a17dc64709f628644aa89f505f6275a1eac76d0f5e146c33584250b421892081c4fb088218f440f84cb0cb20b9408087af0cdd04063238b0513020b5a045c58d011604041ea881b0206195c24f84a5092a204c40b88150c7a207c265816a8a0f18f440f44d1861a20120b5c65909f605ac5b185f30bda1f6a0b5c7c10f8e24ac3b9866b0bea146a081c6510202040c1ea881b01160a9c2c6823d040609145e7816b102a16341b986950d42207c40b865909f6134431f88130b521104265850689a32054323858d12a5040e08083d510361634153824500a608f41018bcf092a18fc31e8813103e040c40c84d110121a8440b84cb17f716a432c8bfa9823191456e410390220864109821702061e1a1eac101011616341538245047a2f3c1ea869f02d705ac4044c0f8c7e204a1eaca0b102e163432b849f092a0f544098815088218f440f84cb0c4a1684150865909f6141e3358b050f5d0406045858d054e0914029823d179e18fc283863d0202195c252849507aa303c6018311182229fc6048bff11022d6443e4c1191c230244424c0f97e208641508bd7862e22c2080c63f00a601042c6865118162f5c5328bf1042208545f7808d02020c140c7818706d6297c05c863b17fa02ec32f831714c622c45d28a0b11593036080808c96b319645ac85a10c3e2e8c2e687178e2e1d3a605c0410d3e23841888885042208545f68014980b22b434f890297ab191c32c84fb0996275c41f87c1022e24844b34a6391521a7c47845078b1a0a9c122823d179e298c2838a658c7a0c5c45a45078bd618fc02980410cd2141c5f88bf30422085410c808d17de2f5432c834906d6299431d4bf78b5205ca532c647062e0b9c45488af088214dc5908ae28a0f18fc020858d17ee12945eb8bf1042a02345fe81070a0e29925fec31711552fde2c689ad092a0c5c1414a6381161634153824500a608f45e78a630c7a300a531c63f0b1a0a9c1228053047a2f3c5fe8657094a12545318311180a30245fb876a9813010410a8c07951202341ca817f0609) (ReplayFast.packedGroup 6 0x3b431d835f06a30c0c101821907960d443f6494d84021cee05b8bc8822b29945fe8647022a28aa076c58d0c7a195c24a847d0c7e0bec080808b05421cec10c894b0606010c55180ed05b22a2239dc73b11ea23c446bc2f311dd1cee1a8891111fe05ac4864351819a0d421e5c91111fe2cb44864351974a23ec17988f881db0a842c68657092a11f431f83cb0e76080c3f680ed03b60d42076c58d0cae11f408087eb01d91fb647588f1165a23ba3e5c0cd0996298239dc401153917ce02c8a888543163416d840114fe0a84181875515110a8616d83cb0b1a29fc2008215054210ec6034351979e302217dc3510c7e04042c682fb0be6282c252885b0cae2fcc35d804d043206ec329856706060c1c02183690bca062c4b083ef011a00141d98059176d1aee18b88ae8ca708642b38303060e062c5c345f38c7e163447687ed11b2240418b80cd0432052445685910c7a18ec48385f30ca6301448182db0795194e31f88ed092a23dc220864708fa0b9c06685a913fa19343d787b505ae1afc56c45f3915a18f44838657180a16a4181864d0702194a1a8c1010b1a235c52d8bf085f7040404582fb06a223b22c8c35f066a0c141818215166a0b64046818504010d4631e89070c8a14dc1798317115a033446c87ed0b1a3014481865705b611f424a88f708820d4439d82d70f6a1d3c4b384d5106226344d98b5686a323dc2208317115a1fb4173863b022e17cc41842fb8b1a129442d865714ca0bcc18b8ac885e719142e985a90ae61f742fd83490f2605ce181892904062f12080c58d0202164440b85eb094a216c31e86571012207c18688050cb218fc2d489fd0f5e2554179817310310bce0268219102a0c0c2b3864715290406045810105e60bec32c850685f718fc409881b0a22163417d88190432252c2b383bb0b9a20545ef864709f611044a442fb8c7e204c2b985d30a0e16a426585fb12b219aa179c1011036022c2c688050c9218fc31e8813103e132c32c85a90cd61ebc3db895505f61d2424a8103103215cc4a741038776294c4a68472820316340808805061a2f6c34f865708fa127c24a881302062052080c5070c7e204c2c6865909960bcc40482db0d3e195c23e8495102a13ec220810085e718fc409851110221f2c3e4880f01160bcc5ef835110320eec0dd43518996196433787bb0e461aec23f87b90ee61ed44ba87af12aa24a42f586450a6e176c4e1834906a20c0c56285b5074e0854164854d011a076c5e749c38d9a145c1bd43518c8a0d241bb835116020c0c35e872f04061cfc1db855d085e202e341851e8d77023c0d1837b06920c0c56289c285e718fc40984cb0cb219bc3dc87730f761c8c3d789550f6a0bdc40588110f961f24407808b0b1a08a450e8815092a1aec27a84f909fe11cc23b83b50776041c40c853705e6176c2cb808f034602341bd8215145d165e29b8645125219644b186b50b4a17642cb86eb0aba073c10645db8c8a0d3c2ed868685e725d435f85b5074e1534179845e8d7714741bb86ba943b132c27d8a1d06ee147217dc8150a2218fc31e881317be207c32c82fa94f7132c1798a7a8797163432b821903760f2c1214953833a13344a947dd8cb216a43ee4baf8c8e0452589c58d14b7129442d498586a62bc2206c5a916d5045e06384d51491045627d8441081a045c08a898514a1164640d8a0b102d103624184cb0a3a1db43b78a19124227d40898966850710341d9416b8882192c27d8b2d0ba6080c4a4408b8b220a0c0b5808b03b60a9c18b8a5b15ea2c4c5f98bae96eb24b43da8b74975f19a42f5863f0b1a100435384a5174622bc10c804d0ace090c183830312c20a8c02c8c0c96270a9c52d8af503b62c4c5d1c5a9153e0bc25acc4d517f52cd619a813d07192c4e15386a10b1a100459d8b3511b22c4c4804b3b8c7e163420088d1162623ba59ac65903b6033424284cb0b522a445254af5862e2bd45324b2d8ba6191c5e28b550f0a03ac3e183050692281a57ac63f0d8e163420086950d4223a41ea8af5121a2c4e10c8a9d8486016454e4af591d2163420086450ba6293c1a4835f151218ec02c8aef04861f1410187471789293e2e9864503b60c0c182820303a6293c3c681f910de2f142d687830ef21202527c0eb090a041405b88ff09f611044fa875b0eba24843e18af516c620e43328a4f0c75296e18b8a5b15f32be434f869512212be645886911169296e18b8a5b15931a7435088b094b718fc18b8a63180a132c32c81db14b6132c24280cd16a62a4631c8a6197720bd24c2cb7f13e917c6455869f11f516460b5828317e21a7c5f586a10d2a0c5c2c683110b2222242f8849f092a30045ff45f182d60a0c5f8869f17d61a8446b808b03b618fc4af84cb090a0c44066865917f221fc2d4866b0f5e1ed44aa86bf12ea2d4c178862b0c6a220c2a483bb0be22b224c0c38d054a04f23f2c58d07be0f6402c8bd88d8f22a434a88f48d271da434f801487ab1a4c48342838b1a0a9c200816b0116076c32b847d093e129424a83d50d8e0a0c3f2863b08fa235c3f5895f862221f246bc31111011fae26580cd17721ca23f2cbf1066a17cc5c2838f11a226622f9c335170a0e3c1a4899911aa2f5446c4401807a0104121428387aa19a42c68657092a129424f847d02d6022c15384010c76)))) (q (q (ReplayFast.packedGroup 6 0x19de34e86568beb17d45e54115867a24da082c7e5022a0c6408288548be70b645e645ab81c21dd22d1c35f0605144e320891288bf07e456b4105862e22cc082845f1216174c2b985130eee1fb443685a311fa16ac183810f08be242c2e985730c8a144c3bb87ed10da168c39d876d11fa120c2f987af0a6e080444e866505ce2d8c3e086e9088223cc3208529122517ce19e833f106e24d448945ab890619142e9857304061a345aa878501d61f0c3428665138a22722d1c90b0c8a23943fc85f304221a343c287c30d0a0f2c345866512260d2444e833f0fd608044e280b70eea19dc52d4513925225543468a2f0d15117e47287f9043216141818a8900b20b64121410591c61fdc27d84ff11fa168c08285f310da117c4ad890a88bf174c2b987ed01d21ddc4ba842b12521e5c51d8a2b0da9041627d88fd09ea23943fc82030432084448586450ba615cc5e2878312521de4495879309021fb42fc85fb03b621b428982a70cea244c19f81050eea014c52d824507920bfc33b838e8793294c23d4105820a117c52f8477079209122d1c4fb11fa13fc27c88e50ff2238c46385a10b5216b42d585a3122621b4521873d067e256c4858a3b0f0a17cc10a821114b61f0c3ba864511ca1fe447187f7020a2fb44e2808f113a2ca435c4a5b842a0b340fc828100d6259a529c3c908ed17ce16688e50ff228d42f9877500a62b022f9c7390be627ba527c101047a07dc3ba495b843216144ad4a4389f613e45b64a2b8b5a0aa42fd4a1d8b5219aa4e9c7850f862bba4e8c63d121903a62d680e90fd9270e3bc82f092c30a844b0496795122b140464959842a0da41814907868213b433f41158fca235c28885eb0632241c42885810c7a215c31f884b022a2134492c49515ed241e2e986450632241c4948955178a080c492894d8c7a215a492c659145e2b8a483c3190bd61ebc31e88570f5a27f246bc10f01151fb60f885ad09011fae19f8a668fcb043c3e5c67101161b0618888868d770e3c1c882c7027919c618883191079164610985668a872f943e044d1801e290a22fc10508f51036183818b060510065f9881087ab2fc4268880887971964342439d8b5a07c4492848086f307c417a42a1807e0104183411b8b522d941784101847a009412140ed83f20912045c08b0cb2040418b8311023618fc15080ed13462c4c17dc63d120d0a8631e88f48237022c32c811681db040404586590cca18ec07686310c4e29942888be106be18f418287fd11d223fc075859109f627d41bc883881db0c4418b858d092a18fc32b863d14ca1a7c363888916260d7c1ea8ac50541022e080808b0b1a0bec0768bf10622046c43f84950c7e18f432b895f11121a7c06684cb17d616a433587af0f6a255435f8b530c56040c0f1c883034315cc2e9840c82370c4431f895f022a045e31e8888822b120c5d740ed8116040417d80ed022a18fc515811714ca0c5c3f0863f14561444334811b0d4e18ec1a885eb03e225fa08dc63f145612145f985110cd22ebc3538bfd03420b2208bc58d08022fcc31f8511090a045c31d8a650cd22ebc3538bfd092a046c0298245048600c410a83e3087602340d0c36b1589067e5488a48823710045f9811b020a041c5f789c7042201644e983028237274423b830506d60234285805908760fb4558411794ca0c74242858d099619bc3d787bb0f6a24a439186bf0ca60e7435d86450a6e045c3ef82e7019a0d442a2845f03b607942a181f5160608f208bc34b03420dea08ac0ed05f6040404581170236067c31e869f079619c434f858d0c7a04540f1823c8ce3163431e869f0796100424284cb175e19bc3da86bf019a0d4422f81db074a08f45e782450422302c5fa876707460fac24a87e487971634029824503b6078c1a8c4850fd5078e57a8910833f1a7c31e8373059a0b641638381033e0b1c16c84850b1a18f428881e3175e0c0c1828041042208d41a8810511aa2fb21a8c3a307d60e8421f83dc83c7300c181419f890a18fc001819f11d202345628350833f12142c6819f12fe0b9c0f887ca833f1214265866f0f721dcc59f87af12aa24a45d78053033e078c32285d3161e2ca417380cd0f9629240ed86350482080c2ae803b0da9078e0298017099619bc3dc8773033e121459f87b50d7e0e743d7895505ce03343e58a4903b618ac2228241161e2ca410c87ef10d21ad40f186b0823718f431f837314c623d408d838105e62cea08dc63d0c7e23d4181821911ad045e31e837301da18fc17d8101011618ec1af83030432045c24288f511ae298a08bc63b06be0c0c076869f0b1a18f41b9863f05f60404045811b092a2b141e5811711ea2cec1798a628797085416c8235131e2afa08bc2a106be0c0c10a804107960bcc4708591011a045c41a43cb86be0c0c10a8219008223742c8808d1066045e5e7811703b618e43e542a186be0c0c10a8219008218f44748911121a023452782d9179d046e1af830501d60c0c10c8041040603b434f858d0c7a0dcc31f82fb0202022c1de82a1066a0ccc3f683cb09962ebc33785f111f2219441787bb019a174c2d881970d822d3c338811b074a109402283dc8fdb23d4475882d09f62f9a150c35f129a0c1208ac69f0c7a24446018af5179d03b631f82fb0202022c2c6865708fa125431e81150542) (q (ReplayFast.packedGroup 6 0x7661868888828710344ac808c80e3095c19c800d04aa01c40a1821d0fd209d45ea81d884fb2b9c2404275858a171413e41d9867201c412a821d0fd224f40a183ef0b7e00342f1827f04ea0ce40ed827703da076213ac66916a60c5413a427f86be09fa13ac8af138622c210ec14307de16fc19c800d04aa01c410e87bf0f6209f413b85a10b8a076c2f1827f069209d4274888484eb0c3c13a427f84aa0ce4038800d0f7e09dc0e9898084eb2d44428883d10a6196432285370ba612043bb892912aa156417c8686843b050c2df8339001a09540388527043a09d44ca8bbd03ee24f413f813f179d09d612a87b104fa171413a421d8a4e050c2df86690672003412a8071065a04fc49e8841107a0d340ec827d04ee171414b41d9854e0b143ee4143867200340a1825500e2004c567832f027e087413e859f058a0a542f3821d04aa0ce4197813f03b2276210ec33900e20954006832f027e24f456783490b7e0b8c1e285c710821efc10e827710a2076c4e145c783da0f141718339159e0d242df85c704ae270c45745c7878a0ce456783490b7e08741af830f09d3270c44143c585c6050c00985bd067201c412a832f027e24f456788b110a60d7c44643bf953e2bfa171c143002616f419c807104aa0cbc09f893d159e16fc18a825704eb19a413a829783b62d4a13ac34904aa09dc15387dc83df15e40f783a9064d09c6386891912461ed450d4257843a1dec5de81d9843a1dec19c800d04aa1fa410f8643058a076442a8aab0b020a5c2b582e307762f220ecc33904aa1fa40068643058a087c0ec82710b8e243c2df8275067200340a1825500e2087c0ec864304e2171c3f482c5054e076c12b8013178a2d1c2b783bf07760f1420984e911e623f435e89048c870ce40a18255043e1dec03887a704fa16fc3348275100e190a5e5c21f0605087619c821d06be2b3a446c30f1109087612a8339001a1dec3df821d1796223442a4bcb86720c3c44688869767221453cc30f10a5087653c800d04aa0ce403887bf028616fc334877b0f4e09f410e83970d4a0e343cd864f0acd2c365d3885494f30ce4006813d06c22b3a403c581137a159a2e3c339001a095403885bf04fa1efc2e38b0d04aa076c13e8bb3054e095c5e28581168d095e2bc85a904ae167c1a485cd0bf619643ca88070ef229e25d9c3151161276612a8071067209f400689d8961b09540068071067209f43df81f70b8e2c344ecc9d9159d16fe19c814304aa01c45d985bf17b21ec413b885703a62f2c2d18bdb861e22225e5c33900e22f643d88143176616fc5e5885697b30ce4006814304aa01c45d985bf0f7e2f2c42b893d027e0cba5e7c40f02cd2ece5d98bce97ab0d245674ac79252255451d8b17076a2b1a5e7c33900e2095413f827d001a07dc42b87bf17970c5445a4bc9814202a412a8339065209d40068007001e27645e283ef07660f8c2558960978b0a5c2f24bb384aa0034038833904fa1efc5d9863d11652ece19c825500e209fc0fb8baf8c7a2e1e18a88548da3033440e40af81a6030c36880ae84eb09d43bd8b8713aa18fc18a88b306be2e9e1878886974b190431f8912970f0ce45674b6585ca221a038c33900e22b3a4eac63f10a924f600687b1059e275213ac339159e01c419c800d04ea061c5b2893d0f612d9631f8b6503da21525bdc1ed10a52d962e3863f16c92db648785a912252d9632083491226243c48589c38cb22b8c4e187c08fbb214c3ee885096ab0f8c1ed858107791e964aa865915c5171e12a833906520cbc0c38071001a050c16285c70f4d0dbe32c89d684eb095419c832e80e309540068143067201c4036801313320cbc0c387a506de2dec15182750b3d171e12a800d067207dc45c832f16f6061c04645bf8b8e16fc00947a784fa17143d34b5390ae214c5d1885093b30a544ec4b5196a215d42bc890896a3214c2b9885093b31efc1b743278b52153a10ec1d303ae087445c832682870ce40a189d8969f0d841964ad989962b6259ec2e706f12cee2db81e90dfd2ce62dd867e965b1a24147868496070d8412d832895ef1af443f4af58952195a575c63f110d07ae0f5888895b316dc0f8865f0e5224bc33941eb8c7a221a0efc1eb03be1ac256bc63f11e92b162e285bd16792b0625486d494870154093416b88fe05aa07ac00b01e91cfe1cd8a428d7b132c32c866f0f5e25545b1847f1432110432384fb08ce1ed435f84570f721dcc4eb828f13ea05dc20d80370a3a146c04b86b50e5e0ee41ff86bd0e7e174c21747b387321eca1aecb2b06b90136247804c8beb10542fa40f1888e03c24a4c64712912afe3258b5484e70cf4139470788362e9a36ec4150db9199e20c8706895f199c25749fb8c8e2baa4cec41913f5263e4c7899c948710645214a9d80162fb22bbc47f17490ade2bb82b68d570e643554327866a0c9a4c9c2a113252a4624b8a0889a300342684a678cce2d42157c2ef055d117e167845e94cb19245ee41718cc605c2042c0810109297e5648c0494b70c6442a489b8afa226a529c5bf167127fe34c89fe923b239448e47a180861e821dec0430779173e22184450d6e173a39ec1d70449173e399873d076e173a515c253065124de25b850e926b02cc096489d85ae1dda3f2ca45021914ae02d812f07c214ac09546d58b12) (ReplayFast.packedGroup 6 0x160c24c86570776016c4f1860d07c11b5632286491105178e324864710fd0f2632488048377045c1e481bb103a1914323890b0bc623f230fc04f124e04ac36a802d047506ee30f8759095206ec07f82a112c3287c10a86511525178e10c8a1e837712a4560893f0b0608640a481bb0c7e06dc02188e90606103402d82a3011a26dc09785e50bc600b44a7c3ef076629da3acc117127a256c1e6461f822e1d64045849901fe11e4021858d0c7e26b450f830508ee085410c818f0a16023416483f908762f4c2f48a7700620a0c30f4759927e0f34255869d8432160c0dd89ad0eb2010c206875501190f261e48527970e22ca1e4c3c9177e12a429386570d3a191432388af0ac222aa34ec3c9177e12a42938657095219143238967129e158650f85611465149e1e4869d12c2191432388af0a4e22aa4b0c64512c2259e18a885092c30f2434e86470a4e253a1e6c64710290f264b08bbf079226044c58966879318fc49f849901fe195c23c8043143e0c141e483cd053e08940c7800f000e2de4046498b9302191c4a74981893203fc50f86570ac211e24b3c6471155258608b8961127a24fc24c80ff08f2010c31f8a1f060a11dc14f818f044a0234007800700ae2de24b0c63d0d4e2efc4b084991411258632385eb0be2253e18a884c927f191432388f8927b191440c492595a21dd2474c56f0f42159a2d5c0d90b5523961a0880691c3137c276891c91bb23f4325890a91b3085404648d586760caa217c42f0a35234600880130741179e31485e6914f1704218861a914700fc02184788fd30134353427384e61fa212ac8650c9621a2088c11104a9050e088814280e30444038487b82222a123d3c1110f4d0456088811490ef044459a48618222285a42dc111161521260888a9c902304444b3480782222632139c11104e504f6088813c8fd3044458447dd82222842164c11105911efe0888b1a8013044400440118222004207ac11101e91ec60888a408e2b044445140138222004a385c11110ed1bae0888a888dab04444ca46bb82222a1a354c11115411a4608889928cef04445064651822224fa321c11113310236088808c8c4f058c0b484b90295179e0f685a90a91134622f89dd0ee912460f889de822f045c18c88550c8a242c32388fd0c92256c443448b83b60bd2238c57f16d906ae1d783d8822f192423881170c9211c40d5864710fe122c43e80cd0922220423e84d088e306ac23e86470c8a11c447c848b092223bc48080cd13a21346315862714b911c60d584a5022206ac08784d10b0608644a5856705420c0c2068471159506ae18c86490c8a043c0d58883107a160c2f3885b07a9179e324863f035621f4066862b0c4e2204242863d14ba22220d5c645063206ac46b8850835706ac2f386430b06216c36a8bd68c87179c0d5831910a618862bd86768bcf235c268c3190c7e18f431586271096213c42b80cd090a29720d5c10f0c8e0c640d585eb0a4e13422f1c0a30152090a268c5eb021e191c18c85c70357044442681bb0b060864268804312c22aac181840d000a0a8c04681ab00b207fc16782428b970e0c18245c78b0224922d7c6290b5d16fe2bc85488b5f16b42bc8afa8adb027c02e45278b02124432b85810c7e0132274c02f07b50bee17d890488eb18fc47844238c7e23ba210c67f0c7a1aa220fc305110d107631e8ad68803190447943f392161624484411182222392159c4fb0e29044608882b287e31de43f643bf8dd62c0213fc42b166509d60da884482e702f406486b68223239413f8173114e044458988d8822309d41f8827f083e107432c85d307e623545b187c10b1a1de408888d1093e0f641d285a90a6e15cc2a341118cb209d41f885d307e623545b187c70ee61d2c3e0892104fe1074220847f0996044422b83bf10210fce20f8421092a11ca1f8c27f083e108c46e85830ac909fe13f884882e70fc41a4834d10f60fcc46e864504ea174c2d489fd02e61eba1f9c8e504fe212410c858315450fc6186887b04ea16a432c827504fe212420f842313fa1ebc4aa8ae311ba08642b688e484ff09fc47241df8b5e077a1f4c20915b90f160da838c84ff09fc187887a84ff09fc1e283e884ff09fc46a42c58c622c5a13fc2b304fe0c54453427f84fe1a8416288d8878b107c210849908e9077e0ef8736852f1c2c335427f862a229c18c830f102221ec13f83c511b20a5c46a43e9863220421e2c41f0842126423942978c7e234413a89bf0b0205ac46e427f895209fa13ac8e5056623944708423083a09d414b88a70d3e186c2bd88dd0a6e188416a88610b1221242b8865916cd0a5e1f983f107d2238447282970b122c7a14bc37311ca09d447083f107e610741f484230c3e186c34888e908022c7c18682d110f6218414b85b703e226cc46e87b50a6e25d42a683bf874a29da14bc219052d0b8e0fc8029050109d613a88e484ff070c55b427587e60fa413a863d0b9509d613f88e1083e0fc42118a53158a0b8c13a88dc85c716841df427f91c20fc4424827f14a62b1416888e50b1229fc34e88d9083e108416288d50ca211ca162c6bd0c7e2342159c63d11d109fe13f83f307d2172a14bc57f154509fe31e88e484eb15ec2b242578b5a1fb42b9898a84ab0cd45c289990d7508763f689750f2e15cc2d682b3129d))) (q (q (ReplayFast.packedGroup 6 0x484443440382422ef21e0c34d069621c21b6c42516a9096623f88f2844b05ac487415d8c7e23b2090c121044a057434e8258867716244dc4259844a016c0ae863f04b208940ae812106760ef44e7858d14aa14ac0178406867703fc096858d0d2211dc04080a5014e142c1228a7707da00c41d94259844a016c0ae863f0242089450883bd02ba0a8412c858d107a26b2162c5891509096629383bd0256269c06d83a114a905760ae890483670b14234415d9166057411281210ff2244c32c81b30432187c18388fd01f61af44eb88f30f8224ac4fe8ab5174212fc41b80dd08c223a412c87a10782090c498812e84b311c42b541b3922619644858259077a23f427d81b3106e06745d084cf0f5e1ee44aa8773162e147c02d890f084a162c1f041b392261af447980dd1576244c19d80fb01ee1af447987f9036602344ac889115fa1f0449589fd127a2db219dc6bd067623ca12cc0ff1422096441b8ba1141a1eba19dc0dd0252096c348415d9166089409084030542187c0ae86410a290576090822508060a8430f821911d2103418182a3011a0db402a81b30676263409789bd0bca10842ce815d065d187e10c80ff146628d436a89a70c3e0e8a201c2250242190442d88370a2a23cc06884cd033a242c29b82a101fe027c519847704b20c1418383b509ea063c28587810406085402d808d07da04b404780a7014a100c12283e3005a0eca42dc64111e6242c1508a11077a23f40b5890f00b6162c42d883d907a101a42dc85b0259284604f80d5142124f602d858b0592283c49e4a858592090a535c0df0ee924f64e3899e8a2b23f427d88f308fe24f2201c7f7118e15c42c5855b121e1e2c3c189290f0a174c39189210f261f0c343868b06f618c43308515055a11744ce840313cd284607f809f1466269c504c0db0745149e07b80d50255089650885270c7e282453588b5115208945488a1e844b282453588b5115204841128a1f8d7a22aa504c5270c7e29ac50f8121141229ac0908225143f0c54542422581fe027c5198043143e0c1423b829f031e2604112808d025a003c0038b769547003c5614a6b8c7a149a0bbc17708d1286e29b857516bd28364aa8a6b0d99027e07f812b0252027c348493d927a20da4d2c4f9166126660fb823b05820b3c046483d81f6016c1648243048a0bfc41e843b0d5104862558120929303445c1412182422412470c0db01aa1e62090c8b3024225da46cc3490609096e02a81b3024d048609089130d7a25ba12cc349145904862258a1b129211f402d88d901d600fc07b80fb02420494485896f09f624f44fa883714321d743b687c315fa224419d8999011a08541b4832904b20a4412d87750476238456f499989f61fdc46388e3011e20344878a07162e116c4cc480d80b6162c164880d138e269412249998cc2198c5d448d99436016c225847d12de13ec49e8837060e28341088998907f2af446c83008f0313340ce883f0c621e0250dca1b095622ca50dca1b175e2a8a552c30715e60c12551caa3062a2154251884a9547112c18a885510ae126450b4aa18c7a100254fc32906062a7614c873c951318f44854a8785320ca24c0c03d1301189e0058141156602320c3c627030e058a542ca1710ad28be26680d11549275e10c8a2f13ad29fe27d8b9694bb105c570446b806e00ec23587e68f4703743d14195832a1472520c94713e9252652084a10432287c25588f3120a12ac47e844109f6086423e894914a717344744a418956149a50dc315109d285e42686bd10952846427831511591cd659687350d092836092885a93bb035406d878c92a718f447f476781aa036c3b347a381aa036c3d1493f8cb22eb249ec8f308821e0242dc1b30d2120f6012803107b91e0606889528dc721bc19e88388dab086418045e7866a22420e3c5b1038d16ce2d9806504d506ee16f8624822f06ec08b8b188b97086442d8242822f06ec08b881d0c8e23f424b85ca8bc728b447e45cb8376045c40e8649110e191c50488fc8b8b1c441e6c1ed05e90f260df81ad011906ee0dd811707920f3449e893f0daa126407f865705420c1451986e30dd515860da8830879b0f3424a83cd0cae18f42b885830af617142b085cb0c9222122e5c63d0b96195c2b886490bce20f22e5c6491111171608b881b141a207a1e6c117079a12ac31e86570ae2160c2bd85c50c8e23ea2e2c64713ba17121e4c1bb022e0f2449e893f0daa126407f84790086171e18285cb0f021baa1e4c11703761a7c35085c70bc612641e445e389560f322e3c1bb0bc6045c34f86a10c9e2f1c1e4c5c70791283608b85e7100118b607f89c48bc71a845068695022e0f342f1863f0c9e0a8431687dc941b191c47b462d8b8a191c31649df80ae04ba316c117079a06fc315862d11d6132c55a87bb0f6a015c38886bf025e02ec17a845903b607b42f98bba93bb21342f3c5e70b522a7a2e2c64711fd16f643685c50b7a24724edc0f90255276624c8656938704a409780fd00aa02324ccc127132b036c4c9c0d50ee9263616485d488bf117c16789db0ee9262e10f856a8fd3015c3f4498180ae02323f4c1b3025d1d665b4866c837706ec3ac8649110d1d6636a85e3022e0f2424c8bbd0b0618fc32b863d0eb22b043f447598daa2ef42c181170792178c24c89ad0c1b) (ReplayFast.packedGroup 6 0x29d208ec11f00b60902034c34d09521f64334834906e601a4118811d025e04ac32881b705320cc419480b710e20d1a08ec23103a600b4035876b07f602d41984069869a01a408e411f8b06078a08ecac1110a12a43ec811f023a01540d08883042e084c328808d15521daa08ecac1110a12a43ec811c823f2b0444284a90fb2013c08ec12f0ca2085c0f14069869a19641a4837300d2016c1a68ac1110a12a40f1806b8fb2085c1098651126a1daa034c0bb0cd2036c011882309aa19bc3dd86e502aa04c42c6824506560cc41368346804b148c012834b06922e1c55e8377085e01a41818211042a19442248775009e129c0974069912201ac18180bb170e08444ca8abd170e08543288a2d11fa110432c883709aa19bc52487bb08fa016c372812d14da055c07b8329011a056c02f825f059e0472012c349157a19a41ba842f095201a4182830303b603dc0e9811f005a0094227812f0ca2088418a8a0b16a5047e1fb83eb07ea2c7c56082f280d72af451688fd0606110405d8b870cb20854328806b01ee035441b84d5149211f4549406b970e08543288211088202ec32c877501b6008c035808d14da11f452484d5106d01ae5c3866908960dcc1a380e7059e01ac08ec439150101a61a4834b085e18ec2548305060603dc034811d089e0c5408f8721043e2a7a08fc4a9157a0c0c08f8051025d047e5438650823b0d2c31d8349060a03ec07b8303157a0dd418a811d0ab20c1407b834f0e41047608f811d095219a406d8029005e0ca414c808d0a562b040ad825f059e0a0454084350b9114ae14c873d0b022eda1a7cbcb153d056e1fc879080d30d2c31d8349060a03ec07b80ff060610bc2548abd0cb20ddc1a7852b02b6113c18a883b0fa2211c42683390882208426a80d10cde1eec3da86e50d7e055c22e805f074a006c2028069011e023410d86d50e41056e1a4834b0c760c1407d80f701fe10bc2548abd0cb219a41bb844b06e602ec08f815b068e039c01783150bb61c545e945db9042135433787bb16aa1b9421c8155011a04c412983308a570d2418280fb01ee0c0c21784a90cd20dcc1328347036e056c227812f062a0144390821b1301056e1a5863b06920c1407b830306ea036c0ad852b0ab32b0439c82f38432005417987608a570c5439081d70661148e1b98bbf0a2f022c40e451583d216b413e44538a6e15d457d444f957a1aa402a81c1025d112607b8304885f0dcc1624421848e09a21ccc39f07321532162c121058a0f02201c6b9133a1d14217428d851a15621e0cbbf011622ca1a1c2e908920b5a162c2c50242022c5df432f8992109c29142c582420c5c40e426f8cc613e434441598c7e2412090c1590242220418688ac847f07dc109823e82b309bc537815884df056431f84208347080c532415982b222a40908195861a21f20acc52b0a2a056445a86bd1156100c2658ab50f761c4432c812110e60b944e7805b0d4e183445785370f3e0654227837905ea21740ed833a832b17ac24c88b50fb60cec0ed81f703f2298434980bb13b5056628a81a30a5604840ac81950d7a0676186887e832b14ac09081d882b30c340908403095607642658ab50f721dcc3da86bf0f761c8c3d78955139e1a9c306805b110606540ac83490782067442c833b10e209bc55389f70661067629b84cb156a1ee43b987b512ea1ebc494858d00b6273c0f885b70a9a0e9453b8a55084a18641da83770486147c10186830ab9056625588a30c1a163402d86cd09ea145c553847706f603f415382c517a6271c1fd88710ed6089c1a3834301b60a7c097815906610656201858d00b612ac09081951046067406888c8839304ac0758a6483470cbc3f081210806145429585db034611fc45589cf00b61634353860d08a60cec16881f903ee090c4cf822701f204ac0418089025a03540e4445388fe22ac30688af0a6e22d442e89b30efa114a0d1c52b065e22d450f84030a561454197812110e60b9445a84cb034603445dc8a6106f2076c42e89cf00b60cec35341a3865e100c2958515024221cc2ed82e5116a132c32c8827139e016c2c686a70c1a22bc29b87db05a20cec4e381f903461da23edc8b510ba07c42db845114c1176e45a8499143d165e02d8892865f14ac28a812113920c3420181211112132c55a87bb0f6a1ee438886e50d7e25d43b985970d7a208c43f819d01a222f409889cf00b61634353860d110614dc464845310b20b4419d824303b60fec394832f0c75165e09088890996100c55a87b512ea26f40ca89cf00b61a9c30688830a6e114c2cb885888a7163402d89cf03e216dc2a683a508a629dc56c86190c76271c12183fb044e0a7c19441958242100c4de888909962ad43d787b50f721dcc0ca8859139e016c3538597867621c40d1c0d513b50656265819512aa196443c88750fae08a40f885b713ae0e941d3858d14ee29545018425076a220c3ed85230bb613e40d1859693af25d435f8b8b08ad272624c830d137b2bdc44449ad916626361868886832b13fc0ca493d8836106434549318ba6095a438c1f903ee1daa42dc5a90af219ac3be8968907b076c24047a18e0e2e3c3434781818627aa36ac05100651a764958ba08c3f18f441c459d92562872295c63d0a29149e32c89c88a2b10844594471880e00c41ef4421861a)) (q (ReplayFast.packedGroup 6 0x1a2629b82908d0b16dc4d5466786de1a743e043ad87620eb446846278756094437d872a880b16e413584050a9d06ce3238a1912aa06ca22ac66516890f0631383c081e318842d485791116197c0f682290fbe2294450831910122ef4187811b0cda19343d787b50176034c061897509560c9c0f08549074e115435b86ad07361ccc36c809f077203c445543c19162161c4df83c08663076c0f8897f048909b6195826d066119464cd82f48c771df450d462b832e24fa313cac90395188631f88a88c331af452f42ab85720aac4b145ef8bde1d02306c92112562b6a2ffc43b0c45176e2bc87588bab0d84515417586ae0c840ba86888b9f0a7c11d4253867204f41298b4e8b9319642d486db04e22f043da455986aa0c7c14586868a8b0bd44ba86370b7d14ae494895518222dbc57145238d0a1a2c1438b8e8a2f0094436869510b914563f2812a89d303dc094410b82fe042a261c1d30605129e0e083c90241117e0fa8a04889f24e404643f7884a17e2063c0c717690dde21d8a2486d7121428e431780b20f720eec1dd040a0aba164c2c9062d0d1e595865911cd0bbe17788c0862f016405542f380e21d82168c47b12a212f2162c4c308862922148c1f101e9072e08b82c4832b080c60840e181b203843cc4025862e009207ac5b70e4d00960ca8025121e03d40ed881d03da07c442a886d00b6162c4dc415581ae29aa012c0250c8203d40ed8195103a244c0aa885500b6072c485830d0b0a26dc443415583da03d60128641032a26340ca881d07ee016c489811706e60484012849d089e0ddc07a889105ce0bcc4fe89b316da21b40aa82d10baa2e741de40f5889e065440e805b022e0dcc0908025093a1fe41b583690ca2023407a812d101a03fc1a38291121d0dde0ca891306ee0fda179c195103a0fdc02d89130cb2045c1b98121004a12743d787bb12aa1c4434382f50b9a02ec09580ff05e60d1a1bbc195103a08a408b837306ee0482227c195103a08a408b837302420d241bbc377146e243c0e5890a87ef06545c34377894e016c5168a3706ed00960ca88f3022e00920cac63f032908764aa8b2c83b3037c00a419587ee045c0ec8195022e07641b9812108be0874227445f822e07641b981210c7a23d4477845f04522b040e588f088bf045c0ec844f862a212a224c4a9086b045c09043f7822e076460741cb8c8a072a01dc5750a6e152c3be866e807300ec01c855a81cb050419280e5005a22e2119c44107ed0676119819c877f0ac41df437b822e0dea217c47f145d0d3623f834c869716141a54403967e100a1fbc62b0b9d0fa649e87a087ab045c2a2419d8432067213ec57304f90efe2ba851487370e7c5a5437b88fe25221bac3390c4d050e150814281d315cc074434d8c8e29fa1a5c49714050aee32283e8855b00ec52e422f837e290a106c6a115e9041e01f81070119072e2b985d30b5219644fe8ba303422d843d782bb055a1054494895515ba1a1c01c81cb069a0832107c1cf041d08361df820c83c7014454541d9862e00920cec215045e066631186250b7617a2098c58b059201ac10a823c80d7162c1648bcd0119013639c8924804b04c44c6842f004a04c41a5837b089612a4310863d03c6160c32b837503b2016c026819d061a19642d4842f0fae21d43ec89fd0f5e1eec3da89550e461afc36686870b9a17442eb8567042e194409780bb00d6066406d882286f70dcc1ea434b82620d2c4c64377877a05521a7c0fd02590d2e1a581e3026210bc5608375069e0c344414375861a22121a7c13117ee18f40ec434b8a2e078e09883731779056e02a812e8263078c291842f089604c410c82a1094e161402d895b060e090c07d82c905e626bc2f2815b011a0fbc5ca843915610bce10c88e88523086432c85a913fa1ebc4aa8a530d0d0876150821909522b040a48583036e016c555812f0ca6090c5e28b95028602a44a7413183c6148c012842f08960a4402d842f094e242c3fc82f301fe03dc07d88fd077a11040aa890f069619944488959026208444cc821d10d90d2e2b985d30a6e1fe457187c10f8a1de437487470fda0b9c346886d1122117c0a1434780b6129c48580ff077a05545fb890e85e71fe4183812d042a1942148c2a105220ef4254858d00b62954238840717a60904017829302b50a4625480ff12c1097e4c9883683c7148c012842f170e12a431e82a103c6196412f8621062a1f4442187ad0b02214c4fe87af0f761ed454889550e461afc42686870d9a17342e885d715562d1c2b2822102b602ec0cc882101aa28220ccc44109aa11741d3866703320aec1bd425f92ce2e1c217863d03c62e1c18a8a0b17ee214a0f1c31510ad056e2538651025204bc07d898082ab162c4bd411f87360e7c2ab4025869a00940f58025069204741818349023e2e1c5168abd085e084410c8215077a04c63288b87094e016c536812f025a0234059843909d21dd208fc42f09520c14181863d01fe03dc18a88570e72113c10c878d077a00bc52a411d903e01a631e881c804b0d2c448837506ee0d341a4842f06e619a401283d50fb22ef44438ac109522214034811f023a016c121812f0ca206dc14882c1068e0ca208ec11d03b6047c05d85a9034227f444187bb0f6a1edc38889750e920bd431b85670a9a17341d285ff084a) (ReplayFast.packedGroup 6 0x2c0788022839b00943f080f1038f1f4c187802881e31fe42c48041007a25c2051c00d0016000c011402985421f62011c0250ed1005e1d2804506d90006544872b1216243401288af094603c4480820d0ae2008c21281c71132197c00b8001054e185c48485a9148d005e32f8761004a22bc336894110660cf42db88688003009445780f11202128c0e18253072a0d240e388990cbe0b9c2128761041a15c42258603117e1fbc3d787bb0e261c6c3888321063e091c0008869067a20cc06881350e52076c0e680a3134204bc05980e7002e00a413d85a10c2624245b08a470512093a051c025115e128c078890107ae0832000c34905ce128c01288af01e224040e18117117e1fc43f7824904962cf405d80d3018604a4097800101d6028c37686eb11060bf4187820e838f1d8425180f112020094457820d04a6070c19a8333106621a426a80d1038e0e5432c835f0cde220c3dd82e50921071e2128571054e185c0e38908804724343b084a301e2240401288af041a094c2258603038614d429984bf09ea1dac0118335066620cc068821b072a0f3411c80a10112161c170421b822e0d2429340238ed6094c07889010946009445781c30c0614d429984b709ea12fc4868761022e22644d887af0f76255438880230252063410d8a990729086e2518025115e1fc43d8887b068a2144187821b1105008e44c84a3004a22bc12980f11202070c05d802302c21ca4073891b09e60d140ed800f081e10443c782cd03da21423c7c3950f1e09ea3b5c25301e224042518025115e070c30185350a6612dc48687610fe22684097818d0166058407384f3005a00a4207876b068a1ec41ca80ab04f60a6c046476b81e224042518025115e070c301812f0176094c29989a1031a1fc41e683950156190a1e6c025115e1d84199886904a603c448084a30386180c29a8533096e12fc3f8887b0cee24242d883cd08c6143a3b0c4a3004a22bc129860301e224040e187f1072e0e4414a876b10d21d8443d808d0cee02840548909025e14d429985b1017612fc1e68463126d1d860e183910ec208323b5c1c307220e5c10687b10ec3063c0c5853307ae2682301c4a301e22404254890a8b8b0cdc366839105b2190a129c0f112021a8412944a390320c64485808b10a110d602d80ff0bda26441e4442394b209c417a42eb867e1c2c4f083c8858b10ac15c860281e31dac48580f10845077e27d8a1912aa11a41b780eb11b103c648589d1121610d42e280f109961e4444184a310a212ac10d883301a2077c17582c484371fc40da87e9025e04a4375805101ee03ec3b0821b011919762d1835f06662a7419444a38f22220c07884350cba128a3c8c4351216132c2e282e5061e21443c8883301a229840ed87a110d20b345e947a1899617141728791106603445dc83788f2303c421a830f10a21e4425144358a2210d238ac4cb13611716078847d0f42206438a88ef08fe23e42e288af062a0c34428888300b628e22e2c71511de11fc47c87a11032242c23e80f10c7a027c4868883061e21443c8883301a2171210dc21b06051e86485848508451e460da805b092e04ba092c3c9024a264232ec7f101fe08bc4d3899107922124093804f0ec103c6078890a8cb7117c39b45ed892e2a0a078c0f10ed50bce1cb839105a6190a078c2f30e2a23bc05d85ed0c7a243435e84cb01e224242d483cd91f2126442886750f761c4432b857103da29641e645ed939e0bce38a88ef0176144408b876b0f22243417984a30b8b016c2c684cb01e2242428885a90cea1eec38885c5113210d431688830bda0b941bc88688bdb0ccc16685d50bd9171607889090b522b64326886903b62f4c166825285e723bc08b85110f22243426580bb10a20bcc44c82e7136217143dd42f390a2045c2888791121a23bc26580bb01e2242432d82f310d216c40f386750f761c4417a863305ca0c542bb8883115e18b447c465b91de045c2888791121a1af4551885111f20c3c44180ff1549077e26580f11212236c45f87ef03be292431c82c583da29820efc2c5099618cc318865b14c2077c53d42f381aa036c17942c58cba0b123c8c69502411dae40c80f1020a24222edc35f065103c601288af0bb603c2227c33d0c86175422743f387220fcc1cb413f8c86023409f88d487e70b7c32140f181e20fcc428472b91de1c5631f890a87e70c6440c8587121503c639585eb12160fcc32b871513b223e431e80f08eb310ec041858b0c462fa41bb4745866e257239ec33506be0f121a1c11706851cae01285db115d1c9e2d888c48e4719944b247158116242a364c4cd147d176e34f890a8b930e5c1c8836710f5128e35e88f886730c844a2866c84a7009445741678672094c0b3431d8956016c522421d8cb22ad410e87ae81e3243404584a30d7a23ba00cc8b50cb20f043ef88a103ce0ac42d8866d0dfe1eec3da870112ea09a42bc85c90bb62c540f0840501e22d6c00c85d7063a024412886f70df21ac436480bf00cd1bee2be85df0c391b6602d8585048112ee1e088b2831312ec0c446d5822e0b9c58e447981f211e2342c68514351b361cb838f037e190a099c665064227cc099813511991ade34e84748d4f2af434f8657060a049407d867707291a7634f85868d1b0c3c43e45878b0e26fa2a1c54306dd))))) (q (q (q (ReplayFast.packedGroup 6 0x7b43944187920603844278905062a22b4187888106ce0d9417d8319102e039418b889703da16a432680bb130212ac097416781c2213c1878881062a22b418c881701ca13cc07d8367060903860708904822b184408a40e18116059c41880e504ca0b3c0c38881061a241445689f116ae0e5c1c680e11572069c470825b053e0c7403f425b82ce20c407282cf030e220418689f104ca22b45ab8397120a0be41de8a7c834f059c41880e5059e061c440830d13e209944568b57072e24140fb81a7047a0be41de41a781ca059c41882cf030e220418689f104ca22b45ab8397120a0be41094187822e04840b3883101ca045c0d3825b059e09945ab81b50e7a0e340c381c70f32084456a425b81ee035412d807f107e0d9409041a7859e059c41880e5022e09940d3812116ae2732167c0e5022e0b3409041678b92045c0b3812085830b3c160807e82cf059c2e480e5059a0cec1e485d5132207dc0fc80f70f310cee48281670b92039419d81f703f21e6407b8307046212ac096433b81ca24140b385c90b2e240c2c486a70ef60cea2cbc90501ca0b342cb815c8bab0f2410a8a271321059e48288810b92039418688ad059a18fc47681670b2f0bec2e485970b52171c00542f985f6196417c45c9811624122cbc90502ba0bec23e814d0896135406889050b2e2f7c55a88f7088203943dd87b50e221afc22e83a514aa07340a48881061a0b9445682f5059a171e0ed8bd28b2f0bec26a8b7305f6045c3df85a90cea1ebc32c82928b0b0ccc2ea4187800a036c037818687ff162c5e843ab87fe0eac2f7842c82b706fc0ad456186da040a277c1bf0ac50396072890486eb0db402d858481cb0dd407289030f7e161a072c86701ca22041ba8117024212ac0f882fb0b62045c32c8ba313fa0a843d787b512aa25d410f85c686eb1c84482436384321d540e385de864b102c20483e282cf1efc4e740e590ce0c341888817120a0bec45682e50c7e23b425589b30f761c441bc859701a21582070c2fb0cb220c404681b906be0d8c1b08349066a19a4038806d01c212fc072816306ea0c9448a84b90f3222e42d0879b09de07e411187a70b921a94335857f0f4a1eba072c83100e20d7c44088e10622205a070c831011a01b403881b9066a05a40b388e101c203923e9c4d50ce90be617d87bf0db61ebc494895515c60be4608429785622e7a063c4d5052e031a3dfc02514bd1e3e3c787b1835a028a3a2c3bb08f11976246809e84030cdc3a2835f04020e44163865c8b3f0fec2cf47ad85de04ca3d0c055025904260848393831605fc1c94791811a0caa3c7c761071e0d941e44787866e1b323bdc055038d1dae0e383948ec30e441cb82df038d1d661c083090d511cae07d807e87e30fc43c145c78db61edc3a487af0fda045c32b82930e42171c2b180f700ae06fc3cc812f0b0a00bc4278b550af210943934721902e0c64045884e843f087c2938a950605165e172830f06f2165c427429392aa125456382a1020502961c8829302fe029403f470b95f2294452f46fb85e61b340d684f28ddb0b64540462b89f618aa35bc90f0d6e206a2e4c63f121d0216046807f010a0e32001c0030b911bae00188e48b8b000c2e24435800610d2175c00305d50496001812485e7000c1794273800609ca227c003089d0fce00183f2827f000c09f41678006059a253c003094d0eb600183ac8d9b000c36642c980060b22035c00300d504c600181308b8f000c2e343c980060f2236cc0031385161600185848223000c08846a9800621ea08ac003022919de00188768cbb000c430465380062042321c003100d04f6001813c8ac7000c2b1463980061efa279c0030f610e8600183a087eb000c1fa443f8006267a1f5c00307d50c5e001870a838f000c375416f80061aa2051c0030ced0236001864280ff000c04640438526088a020c21304a500fe2d488f0807b13fc0b7851c8053122423940238b1610ec18b400d879a13ca005c4d501a2002c17a870f12322dd2005c6330c72292a001c1c70ff216340058029000601fc0e38023087e1fe4021803d09560f82005c1c701161fe2001c041001a002c00187f9007e00f405189a10f0e0c6439045518aa2197230bc5510eb1000637d80008c271b640004603942600020ccc551033116462c88000847f08fc00045e9978600022f0c55111b9177e51b800084ab154412a45cb931600021a5c34b000116162e580008b0723a4000458193c600022bfcaab000115f64f280008af71dec0004103820600022b7c653000105260a480008ad72bb40004569913600022b3c8950001159658280008ac71f74000455f96920002293cb47000113ce4a58000894726d400042218442000210bc217000112462b180008427084c000421f843e00021ddc3bb0001103e2f0800087f7177c0004219843200021f7c55f00010f362bf8000877b160c000436d8b0a0002150c58100010a262be800084f715441fd42278aa2089a129c569000108e62b38000843715ac000420f8aca00020e6c551077903c62a885e8810f15ec00040298006021c01487d3039a1fe403f8043007a16344c784ab0115021e01487d300831fe40128b130fc100a60e687f507de021c02180410bca00a42b787f0805300a41048c110f061de43fc863d056e1ff2011c00d0006) (q (ReplayFast.packedGroup 6 0x4944bb83950d5203ec35e8997024e244c4ca85c5106e224421786650e2d06ce1ba805b01ae06fc16c871f04760bfc096816b12ed035e2aa87590406084410a872b06ea035c17d820d03961eb44ca8913121e2d6441b40d78aaa1d641018211042a1cac1e487a10fae0dd427d80d70d321a540aa87ad132a243c12c8837085e1d3c02d8b930365035e2aa87590406084410a872b07921e843eb837506e6035c4898af902d62b5a06bc3750aaa1d641018211042a1cac1e487a10fae192c3ed80d70d7a1eb206bc0bb06e61a7c06b8a6308fe110438581df0e9d1f6e2aa8759042a0f242f584e100b62f4c3ecca6d0d511f5e1ba837311fa1d9c34a85f1041a20bc47f84cf17f51e8607f87a10e491cae1e4815b0e5604a23acc759047601540e3816e8f7f0bec487455580b615543ac823a8aab25dc4b78375095610d42f0897900b6049423e8203042a155407580fb00d62afc4874555842211041ba8127132a20dc217874f0aaa1b543d9c9c511211eb60aa88f28aef25dc44888fd1226197c2bb47a79122244c5b6864c8f4b08642c1479b8476175402a876a8f3307040d7807e83b3070420c80e080f7084c03d40d781ae0762397c1a7082e126a20ac3ed082a12940c7850e8d0325e455d451d812e069428e459392aa164c1dc8b630e5a19842ce45938d020b5c2aa859307721cbc2ac462f858e0f2204bc0970a3915564aa8a1909f618d4233862f0aaa2d8a3c7c05b094204ba04bc0970a351dee17d81c307291d160e580030e4606c4354838e8e6f0b6c39b82fb071d1cde17d87228e6302ec1bc41458f22051403f4725838e2a6c32944a78bda03fc25386908e0f085c4e046a192421de45ae449d8ba62c5c2fc84f5084a1272341c2dd0c2d131e2c582db13f104ce2c681670cad006e4aa871b0cb216b40f482b10af22d6c5b38b3b0b5e05e40f084050a9e2dac31b863501222ca400d81750e0e1a84099829b098e1a0c25a4723838e0714001429b826a04dc35c409d850209e404e81810535136e0d881c500fd04fe19b8b3909b62c0c09f4721882e0f822ccc69d0e0503c631186250b3203c238cc33d04e51c0e409808b0632212a14dc29b00fd142e2c5850a8df7009445446ed81fe070c096850580ae071c5164493882e0eb2219c417051210cc1dd83ad0926126c1f08a8f004d0eb617d81c503621412014c3bb00520a241d646e78d62155a32dc025116501e603c865a8da301e43d642ab80f20aaa291c0790a4504ce03c81328d7301e448f46b580f22e3a1cdc0790735069603c81a4846701e411946b380f21c0a353c07915d11a9603c87308d4701e45c846a180f22e6a103c079040d1a6e03c8ae48d2f01e459b467580f2258a308c0790f6517be03c8b2687cf01e41f345c980f21aca2cec0790e49165e03c86b88b1301e451e407d80f201f22acc0790e6d155e03c86b48a6b1b444794533882a126a286c1cb0a1914c60e281c68a5f1e3c3b0452d87220e5c1b384f28a4b009442e4511836201fa249c3bb08660f621d6c417034e124c1dd8569075a0f62286c33b0cfd142e20b86248a0b01fc051840f0c4513c64bc81c309350ce632f833889d719942ac41758cca05d2159c64705650b2604082c8830f162c0c344e7892e1d12272c1bf0dd91156324845489c7192439144a78106129a043c699010d138628886a4895b144425644db8a2213c226cc5110a15135e288850c81c314cc07044a98a5e0382252c53101c1127629680e0893714d407041c1838203820e2c1c501c106be0d780e0836306c407044938a0a0382247c4db01c110f626c80e08873135c07041c38386038221bc49301c110ce24780e0883710f407044198872038220bc43701c1105621980e0868f1384070433b89ce038218ec4e501c106de0db80e0863713ac070430d8a4a038217dc6a301c10be624e80e0859f138c07042bd8952038212dc69701c1083635080e0837b06f407041cb8d3603820d3c49b01c104861fd8a14810f1a5c0e5407b8776086a03cc8e300f6211c03c8319101d01e612d80790242237c043863f119e0094452869f041a195c07086bd0932234a090c07b108e045c2d485790832106c20a865912ad01ee12d8079077a045c03d880f0242195c31f88cf061a059e25280e082430be4070863f119e121417c80e10cd2132c59f876d12aa0d1a03dc9cf0c7e233c334811705f2038426581210cb20d1c34f87c10b3a237a03cc1a7059e238c20b811700f221e418788470d3a237c51d87830f0a1de43e187ed10be106420d83cb11ce24f434a83490fd501e629b88e30832106c08b8079108e15d40b387850f860f2c12d407991c60bdc1b982cf021e01ec03c841704521a7418d88df0e3215cc51d86e70f0624a43bc87930fda0af459742cf859e203c17d80e111c60c74186c4190836105408b848509960c3218ec63f119d0c3632c896a85f7203c4718025114a0c64589884685f3238c35081a6859f238c12dc63d11cd069e01288a4830f0b6c53e4167882e106c2ab415d86661bea072c1ed17450386070884f120a0c6418a8817115a1a74482815d05f603844278319102e0c5407289f11062240c0acc4d501a207b42d48579084503960b380e1109e0c3c4408315115a0c6440b80e504ca0bec18b8897030e0e345ab815911da250406887bb0e22) (ReplayFast.packedGroup 6 0x21bc4e7811701b3132c43680250cb2217434f886b0b5219ac3d7829310ca0336220847f09f61592064c86d057a195c05ec20d0a4901de31e886c80b31a7c292401b8a521ebc3dd87b50e0225d400d404b8e522242015c85500ee0b64194865b01b2012c40e802b019901361f18489039900ae47980590a260854101804d00560bec26d83948057013405e802b106d01360e3837f0d0500ae08588fd0b1603c434185f3087601341c4802a817b14dc3fb88c7066a0cf4448886d136616dc0f887af0f6a1934157811902261b544ba80c9017a05cc1be854d0da60f9435540f182161c9447e40598bd623cc108821506e61cdc320891301e2162c02c8837018a042c0cb8ba111fa1eec24487110dca261c02f80f7071a013402983b106620f8c39480a7010a224207bc1c7070610ec1644059827a0e341b381c70262016421d802b126607fa078c19d071d033642a807705b20ca432d80d9009623cc1018513121e02765f1852880970854101881d013a244c025890f01e2136c0808b59106e0cf443685e7019a03da080c38d022a1c8a078c105121d012e04e8913103a03c417d804b06ce0d7c448835103b604c2025c09d122603c417d84cb103a121406682150d7a2ad40cf88fd0f761ed40ed804d0dca1afc0258837027a19dc1c68891067a2b64436404b89961214066844b029a065c0718b2300961c92078c09d12262074066844b042a040424284cb033a0e540c8813d0d7a2ad4306819f106e038c47e87bb0f6a1dbc0ed804d0dca1afc3648b23084a08dc078410189b606741ca409d842a070404e822502010276043820111220274436858b0dd620dc10a822503320e54053807f02fe060c17381f102be23f423d83c308ed0896043819d8d06071a04ec33f0fd6170c31c81c7013a029c0ce41c1903a085448781c111220d7c08281008383207406682248203072c08085110729036632d832905b201dc40e885501b214d4181835f112207041808225921e03dc436833f020a1d120e0c35f038e023c112875500b215c4487823b16da076c0e041a783e2194206cc0d90a2504060e281cb0729036642a865b06520b6403b810106060d240e3835f05ae03640e281150832069c24d41158cb20d7c448866905f6243c58387c112562db433640d990da19a411e84cf106e0cf413981b900da13840b480d90b56293c0fb8114847b22441738659047a21b216bc35f11220b9c32c886d038e0d2425f82d7047b26c43d7871b12aa0c7c5788247047a23f216bc4bf0cb20d7c44881c70692045c1a38439123a26c43d78955160e1a1c48785cd05f6106c556423d946a1342085c4830c5504062258117103a1fdc46385370b6e042c2d1889105ce197c08087770efe25d438d82d70e221ed459e8673018a032405e84b106861b4c36f817304962d0a080c1f10a6e09942a48571047a040411284c303fd042e085837506050df62db8537022e13ec14889fd0f5e28644aa846d0aa60f2a1bac3490a85042e0f8837508c609945d1890f02160c063aa81c682170c041ca810b02fe001400781ff02610dd617d8ba3121d0ca632d82a705b2215416d82cd121e24c44364309830a12f216cc65b10aa08641b685df044b0d9c0e386a90ea5070644882e7022e17ac3fb88c7122607044fe87a70a761ebc06480bd0e36255435884eb02ea155a0e0c5eb12262db42a4877d122d057e21780d1128502ae2c58224805f00bc097407790aa000c32d405583820154055812f00ee057c24d42358b9a1e92112c05b12f21c820efc023006201aa076c0ed022e016c25340ed80060094455404f809e03b20eac41b093500ae01587ce836720bc35e8838833f19640cf416f86ce0c2207bc2e7073901de03b849a800703dc001837500b610d42c6863f0956073423840f781ee06d40b780dd0f1d05be07b800306ea14dc21a88fd11e611040b7899503a607dc0c3886d121e1fb43bb81b306be1b5444841b381ee23cc0b78739132905be07b81b506ea000c29b84350bc223f402d81db03be1a0407d86a90e7a224417381b3078a05bc1a0833d122621b4265865f0b6e11420d9c1c705fe1d54112416f81ee016c0ef80fb0d521cf40da812f0d0210d41e283410aed03de00183750a6e10d447e81db106e03dc448816f11e6110406887290daa1c220b7c00305ce0dd4225816f01761eb40e981f7030e21b41ce890e82df1284395815b06ca05ba07bc0f7000606cc3ba81d5005a12844ac872a83ab000c07b835f106e016c54b81d503bf26441e4812683ab10d447e88f308820dd42f080eb03aa096427d842f16fe11a20eac05b038625e40ef41b386be000c0ed837503aa074c1948187066e06ca07bc43511fa016c00181db14ae03dc47989910792049409380bb01aa20dc21787570e221ca43d941df800603ec35481db06ea077c3bd81cb041a06ce4878ba31225035e27d8b8080070b640d980d7025a25bc16c81b30006049206bc55505b2035c02a82350ed5049602d89790259000e1ba80d705b2000c09289cf06fa0e5416d890e86fb071c1be8617121d06ce2aa821501ae06ca2aac0d705b2000c3cd86a906fa0c220d9c0fb05fe1c7c03f412581ae273c16c80d7024a0e540d981c6824b0b6435480fb01ae000c1be8301046a29b41ba85d302490b6631785d483bf1f641ca412580b6))) (q (ReplayFast.packedGroup 6 0x63c16b426582ce08f202cc32900b1013e027805884670994119405584ca0152108c21100b10f9638c805882bb057402c426d84da0162160c2c100b10f5e2968058847f08fc02c43d58af601621e5c44f00b10bae1758058878b154402c42f385e601621e1c58500b101c6038805885c70b8c02c426384c601621a2c84500b10cf62798058862f27fc02c42e1862e0162169c9ef00b10b36132898880db01b402c42c385860162037c06f00b10a06166805880e70994039427984ca0b8212ec26504b907ee13281fa83ff09940ff426184ca098213ac27900b10806140805883f309941a241f783f20162099c1f700b10446169805881630cf402c40958cb2132c00a88530b6e19ac31d82a0802b243c1998373012a235c40d8015009620d203ac20d0265005635b8015066a22441a089111036000c442814d06e601d4058820c80eb273c40d401590360dcc03a801515f2273a03ac20d139d005632c809500ea206c001888505ca06d40a68373099602c444880150d7a19bc47d87bb09321c441bc80bb0712056c354808d07190056088837300b225fc0388275002a023406d804f0caa056a058c65905ca206c08b88c30fe60d4c38a86bd0f5e1eec389871b12aa1c4419082af02ea09bc0588a65039e080456c82f512fe171a100c0c30d5d025631f833e80eb00141008b850786206c04a81b501aa0b3403a86a8878708043218bea84030dcc57c820d0d7a23ec10088d7103508060da80d5093203e4094404b9162034448783c500962214172820107861eec388830f05ea214c0ed837912fe2f4a100c3c5121e080421788fb0932195c2c68a7884031afc3da8ba104010f0e5d08af8809722c40018853078a034448781ed07862be45d086bd0f7623ec388862d00950f0e001885303da0f1448780d107861d5c3888729112218b40ae88fb00b218f423f89110b6e002a1e2c90f01a208341e580030c7a214c48884d507890f2e4878885041a273c53c43c5921e0af432b81c30dda0a8447d85370882196434283d500b20b9c18b88908787045c21782c911f50ec648785b704010eb61f88c10873b274c6084389811206b436c42ed899a13ec176417f82fe1e1a079c1e503ea03ca11dc05b047509de13b8058865f19845a0410d917604340408790816704b4059812e834b0694197437f85622e221bec5ad11890dd60e3838e80f318d42268445088601e4328435d882e0a241d641a785ce069a167c417059d0d4616488fc86870c9c25b80e0867f16644784333804a0f02194c34906a60e3c1998890864f105c2784325928e1a3a180c013001200441d142ef83e2057a176c751085d0b6629b8b21162d089e4e3822685af0af409680e107ae195a16ac40b064a0fbc1ed417789fa05da167c79901c10b2607f8305094e015c0e342b989f6255450c8b6304121a2c31986310b26119a157c2ed06a627ca14ecb2d012e162205ec53d01790a3e31c8058851b132c335428785aa0162053c33300b100be1f0840707be029c01742738d5a1a5a12ac3f909b108f634f8a68846f0e441cb8ab903160a5403f42258b52197c1b982290a6e15cc11286db0f5e1edc49489550e92174c3228687165200e41ab80988233083408c4233853a097414c8238844b15cc34442158ba60262056c0ad106d06ce19f8058815b02b430f413b8a6e0e9c11940ad8cbe16a43348117122e02b43d78573029218fc411882d06221ffc4e7820d052606ca056c5a90cd20b9c48b87bb0f6a1c444ba80ad00b21fb40ca837902920e9405d882306221ffc31f882d00b60d2c0d9813c815b0dcc16682650b52245c3db87490f6a25d43d789550e36197c173811710521f341148175165202642e685d30ba205241de88230b220d4c2718311064212cc3ff863f009e20b43a680ad02761b7c370845f0b920e9c193421186660cfc44f420989f22e32103c28f0519080631e891083b3199419082ef05350706388877915a506c615a8a00833f296c40e419d8d8220720ccc02b110d06560f8854e82ff18bc2e24173842e29f209ec979038604ba098c699059e124c39740998bf602642fc4119837a0e5a08ac9810bd9040617d839102020e3a085c1c312f21bb41c8839706ce071c05481d9126e126a052c0a5071d04060d880a281ef0bec28540d986ba17ec2fc82870133026435940c98bbe0654181407b86da01ea03bc4f90cc626945968097007a069202cc07700b2043c045886c817b08144dd407790760c6402cc86d020202f407b886302020324265886d0cb2016443585a90cd61ed44ba880300ee20ec327811715fe0362080c86d0c7a200c436810b057a009442e81130a6e040443785a9100601dc41d857910da042c15e80f710c61f541b9811510b21bb4432825508820adc3bb897512aa1e5c32c85d30daa0d7208ac2090b5215e432c82bb17f624a43c284bf0f261f0c24e410b900621b4255810b02270a8432b410b9006040443780f710c6132c03b883b10de16a427b8afe820321ac4368587100503de31f886c81e3196436d87af12aa24a42e986450a6e06845b18b0f0572081a064c51710dd016602c886c80ef21b42c6886d0c7a21b4064807710de009442e80f10c7e218a078c0f10d3a21aa078c4cb0cb216a45fd866b0406016c3da824112ea20f203bc86d077a032431f886300ee) (q (ReplayFast.packedGroup 6 0x7419a85da802f006401f811703be232c01785ad03e203640b58857056215e425582a1030a23fc0c785cd0afe083c10183b5069a1d8c3ad875f0de21de43a4822d032a005c1be418f88fe13ec2bc837f0f261e7415c877308b506161dd84a30ad611cc07e825482d7036401288b50006222408b84ab139e016c0768381070e0e2c354812d030a03ac07e832b11fe224427d847f14822612076c05b09560ef41668bd3000a00b4018834b0a2903662e983ad077e095c1018857054e163453e402f805e03642c68025116a0a04001888900b6090c1bb8203078622441a9839c81b3009445a8281077a013c255805b14fa08fc10b82190f1900be01288b5003200fc08b844b01da12ac08c80d9088213ec23f816b0ac609940df8057112200bc33283b506f627ec00e85cd0a4e277208ccbdb10ad03b642b8025116a03b44488119061e0994444411990ae009445a83c517b503b601f801910ae009445a81170cca0b9c150830f1112036422084fb05b1036616488fe803300fc01282bd0032036445a820d0cae057444880ed0542215c0f682e70cca070c08b8537061e22241eb86ed0dc623fc068844116fa1ca2076c02501b201d445a40d980320af406c820d0cae05744488225041a057444882e70b52245c3d7871b022e25540ba8b290f6e1d2415e8657038600fc076801d07ca02c408c8143872208dc0c740ed8ae216a401281e703da0a843e8821481b300fc00c85a90cb20af408b80250fbe14a43d787bb0f6a1edc4aa871112ea1d240f5887301b221042bc81ed06660adc0f386370542007417a821f036e078c05d84e90ed103664aa85a90cb2045c01f8025028603b429b85730ba62c5c57184410daa140c06c41eb8a521eec38882bd007e0094172830f1082163402d81af03b604cc0fb82f5087e034416b80b2835f163402d85290f5e1c4c0128bd304820b0410181af024a03ac0c5818514ca09b4445401983d600fc29487bb0e2207c45d182bd004a0aec00c88410286016c43982e505ea02ec068812f05af06dc00e42bb83e22e8c106811283d70af401288b5041a195c15082bd004a22d410685ad0cae15c42e987ed12ea1e5c3bb8929075a080c0e1858d10ae0ac415d85fd03d6109408586ed0b4605bc070849b03f2123c287426784ce13fc2fa419389f611fc2e9842f05da066c3a786bf032625543b88b63140e116c1ac86b4852f077c0bdc6bd11f500fe01f841c821b0a040d98396807f12ac012803f0c4102660bd8098807f18fc086803f041a273c425410d807e083432b810d01e109c624d893701c1043607282a081e3077c23a403f8c7e00fc0ef802511e222a432b810d112203c44258225844a0ef2078c03f021a224432b82a10ae2077c47887e301e1043601288a90cae15c40ef88f102ba16c44fe87b512ea0434425829705ad04360ef88f10fda0ef201fc66903be223c31f827111220c740128a63000621f411481170fc6077c32c803f0a521ebc3da87b7125225544ba874906d2000c2c6805b0ac223ac5b185cd0afe164410b83c9025e02cc09687a3152e04341c38bd286d3174c2b98537162e1fb410584ff01310c7631f802514c6212c07282d79096045c0ef8659007e07b42bc85290f5e1ed450c895512ea15241508635052623ac27d836f16c60d242e6820f076a11bc07583050d1909c631f866903be223c138800310fa045c0128a630cb200fc29489cb0f5e13ec16b42718c7e212c012863f14c619642d4857903da09c41878729066621f405d809f073d037606e801c862b1cc409742918162007211ec071003901ee24b807a84330f240594149863a00720a1c0ed08c6000c0ef863f043205241de83030b0606dc2b783690d02050c2f280db0832253a0f3c4d501a2108a0e2c2b103ce16ca0dec1bd003b007441b410185f60714080407b86da016c03d84e7087d02b617d8326810b06cc14783c906ca0b0c1c7401d8c3e077c41a85a9015a021441085790f52196411e8291062a0ccc1388637003a0bd218ac08510420c3c41142918ffe021418c8820847b077c41a8659010a1ea408d40ad904e021418a8820810b0fcc03a858d0c3e021431f882d0996077c41a85a9022e196411e866a810b077c30f858d106a02b4412863f105a132c2b9853705222fec14080a70786080c3a9808487e70094413439f8cbe19a40ef888f0c6e18d429b82a1001623c4475803f0a5213ec3d787bb13961594388887d090607b417a8813003b02ec0df400b8c6e19a40ef888f06e61c543dd87b50e2225d4005847f0be216a42bc896903da29c2005c7150f721dcc3da86bf0f5e255450c84cb0a7614e41cf86350c52197c33481df111e0dcc524846b08ae14fc2a0801d074e0c64005878100ee1ae2199c5a90db61df42df426589de0b820dfc4ab0ac606fc4ef423d8f5e0a4c066882e838b02340e283f283bf10d42f58025078208f424f826503be0ccc21c83190116285a21cc5eb004a0f0411e849f067e09940ef843506661af440a42658bd6009413283c0886b10d4199863d0116215a21ac3330632141a1f8c3f10d9a0b7c04643f187221ec436643338bd61a741994377844e090a0efc4950479008e04083770046077c14143ef811600aa194c01510a5030622280c108b10b5e14988ea82770ea409d40cb8752032c518418f867a) (ReplayFast.packedGroup 6 0x5a20fcc20103fa19fa0d7c2890bfd058e06e814908c102662e987af0f6e24a44aa874904162c5c04c8ae28193032431f86fa819307e40648319108103264d180c903be19a444789cf0115032608b83c10c7a22d42d4816310e6196406487af13f903264948955052603241a4868715c608d20b1c3c10c7a22d42d4858d05ca022c0b180d10fa61eec388837905ea076c0d7416380b622d416b86810176058c4e382a70a5206843dd82130e22122c30941f9801620220b1c0db01aa1da20a6c14d03f1039e0a680e680e7053403940e3829a038a00ec163003905960b2801c840f0c6c00e41a983520072036c06d003901be037801c81b7036c00e416182c200720dcc1b9003906d60da801c840b0cd400e42018682007206ac0d5003907f6276801c8283050400e403d807a0a7209fc13f003d008e16e802281e7191416c40af83e203ca01bc037015d044623f82ec805300a408841f78af20dfa0f5c979059d02f632280bc83cf102416a41e38702173a07bc2db01ed07664bc86ec83a30f3438341bf814e0bca0ddc1df0b7906de2dd859e835b0094363419583be2eaa0c7c33f0df50616145824e82f71fdc0ef87f282d320740ef881a82a7231c0ef88c2828702a44bc841703860d0a09bc46300b625bc5e886a9035a0d3a04ac2db05f60252098c1fd04ee166c100411582d20072088c2fb0865040e114819e820315e440d40ed887606ea026c04d07b903661148a5a8197137c00e40c589ba0072055c1790d7102a60ef82fb0cb5007e00f808300d100fe13082a4803f096c00f843d064e00fa041c1df033e0c6404140a18e7612f203cc3cd082e02ac02d86230922090a00fc1df003e196a023c799086e1b6200fc25b03be2eac05081df1756007c2b8825b10aa15d420b813106ba02a42198625123a028c19d8327094a1054034818d0622107a00fc079008e007c00e40a984b602a204ac1c3072d011e12d831b06822ce200fc25b00f216ec0ef8095003e028442a401f8b7619040ef88f301a2045c3fb88c70b1e07b406288910cca0b9c39487090e1e1c3438d892d1246032c31a85370a76167c123831f06460d541ab8137026a036422e84d302a60a6c33a8047003d03661d383a90c21032e36a844d0a95025604a8891018b0cdc08040a9882e0a24090409580f216ec04a80a8816300ac0ce40a983be096c0cf80a185b6142a04ac0790c82070c2c7825b012a06cc1438396812b0b9c0ef88f301a21fdc46381f105ea1c24387870d125a248c20b8979064e12bc51884bf098e0e9c1d480c108b221542ac86b10736110412581d111fa0814219407984b6077c5d5891d06760c9c0ef825b0676143419b889105ce0c5c0f88907003a0ff43fb88c700d2031417a87090e1e1c3438d892d1246020432088f300f2032c0ec8353110e0c64015407986760c5c0ef825b03e20b9c17a870d1246020438483fd0fee231c23e80790a661b5429b835c81070fbc36040818a72169c2a440718e021d8a01fc1df0cb500be42a801983be0ca200bc00b10010056051877a8017077c012803f00160ca400a8b7b022e18f44888659002e297c2658019005e0ec404a828d0c321a143d785f112de2554081402f804a077c458804b003a06d419480b100e20cf4017838c80e312ac0ef80250096007431e891114be132c539807101fa05ea038c02503be22c40da8129124e02ec3498ab500e21eec4f68890803300fc00580170102020c01281df1162012c00e863d122206d400a86190be204545d9401783be002c01f80251162012c00e863d122206d400a8b7b002e195c00c80d901420e5c1ca80b1066a02543768ab8814300940ef88b10096007431e8911002e195c2b881b50222028405483b1012a04bc24d80bb097e108a06cc02503be002c4588019007e012c00e81b5002a03640768279052a28b45d940ed807e002c0ef80251162012c00e801507ca2eca00cc02503be002c458803f0096007431e8911036a0a5c00c80d901da057405883e5028503b601f800b004a077c458804b003a06d431e8911002e195c00c80d911f6110432c8117002a0ca41d88279052a0e4419a889105ce0a8429b889d08a5036601281df11620ca41ca802f838e223200cc03f001600940ef88b10096007431e8911052e005c0da8081083209c200bc499052e0af2005c63d007e009408b8019002e19642d4828d0f5e1ed43db892912aa25d43a4800b0a6e15cc2e987ed056e00e458b8ae313ce17ec27f820708561aca005c019002e16a401f8659051a1ee43b987b50d7e1ebc4aa8a190996036401782a1001500be08b8025021e11f44b7846b007a13ec2178b2d0a39002e01f8019002e19642d4828d0f5e03640c287b5005e03b44ba8657019a21342bc81ed0b7e002c0f38891003a01c41e587670fd1061601f802511560a8406640ed83be0ef40c2844901d906161de8281009e12ac0b5c05b14fa08fc10b8219087d036600c80170b5200fc32c828d0f5e255415080d881db223c32b40d989320362017c019002e16a401f8659051a1ebc4aa86bd12de00bc15080d98cb2045c081402f8d7a25bc2d48659051a1ed44ba81f107321eec38087110896009445582a10cae00bc50b800300b603b443f838b05ca0c52017c7e7004a22ac0f885a9056215e400d830f04d2079c448887f048e)))) (q (q (ReplayFast.packedGroup 6 0xde405c80a311e502e605d86590b6e132c22886bd0a6e25bc05c41098032009425d8329005e0b6c0158699040208540ce410792561de451040fd80da1392076c36d17a1038e14882810429037e1cd854881b7244c0ef89108173016c1b680b9025d035e1b6878f07920b1c00840cb9096000c43e40c980b60db44bb878f017329143548010814b001406f87aa814703743c740a193d20dda04fc0db04bd025e0b684fd13e901fe1d386a080f3221c0ef888480bb01744fa4073868e14ca035c41909e1012e0ac804b02d101a6013880480bb1d8c0e0875a80ab0a2411c4053804a014606488b2801b0be400640158a5e00540a680fb1389009e148802680870f0c03f403f82920be406e8163025e04a40b283cf016e0624254403386e60d240e3808f034a0fa2011c3d70a62008a018c1b5022a049c00e80cb1445009e1eb81a903720cf41ba4023871e0e4416184da804322ec00e4013812e100a008c173079100363bd814d011a106c02a40078022182c3038605001a001c0ef819d135a1dec151818700b6089c03c4011801a001c0ef89ad0b16105c17d896c801b001c11481df0055002617d852f0386007c0e383670836038425b850f013e058455782f903860bec0e38367083603840ec850e800f077c32d81df10aa001c18780a903be221c004836503d6007c004835f06ce02a429784b7061a06ec287809f029a0582004c01f03be244c25f877b050e0b7c32c86850ac5001e0ef819e80031a641448001066e06cc00488a7000e00340ca897300610036144855f001a0c04107400d846606da003c009000206cc19b82890d320fe400380a3035e188c03f800d051200c410b8253078e0742006c2210abe0d9401f4007800e004c0038a8d001a077c028400d8d32077c1b1893b03390026003828903be0fec207800d087610c4307807f00120c041e38491151a004c1858243161900260038699001a103c21d807f0c1e10c41fd801100122a34010818307290086003840f001a10ec03f843107f600440048699151a183c25e817d0729004e0c683088023001c006840f087601fc307843107f6000410081b30512077c3208021002600440a384bd031a02e2009c1df003e0a240008201000e0fec006843b0862103c03f81b30c1e19040108023004e0fd4009821b080e084c02e402783be2472011c023123a158c1fa821b04262c32011c011028e2b32010c0e301ce158c00781ff17a22c32006c0010cf60032009c07f095a142401182d0801b103c144801f0d32077c07681fd00fe1904009800d004e00842568653161900862b18b0c80271a6414480010366080400380ed03fa19043128385081e01fc00f81df0bd60034009802100e62dc401983e1092e215418c816880670f4402e847901fa039c0944021875e104c01083dc80272c342b188490b9612b40d583ea801b124400940078cfa000600082890d32077c00380ed0cfe12e43c8800d05b6028c58687610d2200cc206400d8c3a0e5c1c7840f0302071c1b84007800e1a6402182db0019010e33c800105121a64021823900a60e5c1c781af03020a7c0e3808d06e1014e34c81df01462a340528051860a2c32021c679000e0eec000801f0d32103c248860b072e0e3c1e4818109ae02841838030801b0e5c1c781810512010c31183c703a20032021c40f09221d5403f403183be2c32009c40d1619003621d8615135201fa003c289041e103c00383c9001a1a640ef839705b62c32003c00d0512083c207821b0002190434c800705b6004c11889a900d5004e32082890002083c00986090436003400382db07ba0a0c018824480270a2410d86410002083c006800704260b6c207869903be007c10c867f01c612e425b8013017211ec1fa84ad00a611c41224007881e0fb434c8289003e077c111800f000e0ecc02180ed0cfe017425b83df07ba12b430781090af9010e3058609072e15b41ee400d8d32077c297800d00d100ce17f80a4804f0f6401383e08047041c2be401385b6008c1c9807e80030a2434c8013006600140008603002210c42e088a701da19fc0fe840f08160f7402e852f0446086a000c0130c820a2434c80430922229c18085bb036e03b4000813f04660a1a021c01300660a242b380110d3210c414485c10c361894165828703fa03b40fc8641003e077c0a280430c66075a009c6410d320a2400f81df00a2035c2b38013086217040fc81fd0c4a0a1c0908b6503af0eec47982ef11f9035e14481d7092206dc453801280a30a2410782890b961a640ef83fb002610c42e081fd1619010e2e68641003e077c1da83bb00a100ce3208289046a08dc021856700660022028c12111e623f444888870c8e13ec1a68353064900ce21882890d32170431282870cfe104425f861b03fa0ebc0ef8641003e07ec10d83b50242045c120805103ce00cc23e80bb11e6035c4b7424183be17ac42a81690626221a090c69903be14bc034404385121a64021843b086200241fd85bb036e04fc30e829904ba0a1a021c289003e1a640ef8121001217041d781fd0c4a186c02184910a5e12b41ec42378d32077c14485690776002421885c1075e0f740fe805100d3296c034423583be1dd2112c6ad0bb9087e17282f484330804065867e842b06d41cb41fd879a28a2041c6990bd6224419b83f10106) (q (ReplayFast.packedGroup 6 0x7c068806b0dfa09a4123857912261fdc463802500a20174448830f066e176c443406b9232151202ec0d1022e0b9c39487090e1a1c6c4aa8a670e9205d4594869a8053144c479802b03322154489801f004a014400681f105ca034417a87090e1a1c4c49187ed06da00a40e5819d038625e402d817f0d020494059889101ce03ac0d18b9480532154006801f03320b940f888f301a20bd438689230fda0db40af88fd020a015a00fc02500a2003400f865900520174033c20d02ce07c408d811280bb0094028800d00ce112c02e8067004a014401586c10061019e47987f7118e00940288029037a003400f86590b5a07c436d87bb0f6a1edc388870112ea1d2403582b10af207bc0f081790e4e07dc00d86ff04d210142eb809100ce094437986c480d721540cc80b105ca1cc43404029805218fc014801f00d6002c006857905620efc2d68b6b06321c0c2e686bd0b022052035c02900cb00340208105002d0106005808a8053003401280510082112c014805d877e08a40cf8145174d00a6020802500a200a4018404d8c921edc3a487b512ea1ebc4aa8929001a19642d685d30a6e15cc1788b17041617ec2fc820904cd010600685ad003e1964479828d0f6a25d401280510fda1af447e804102422e9a020c3bb10aa02c41b6804c803f0094028801f037a010431e8167004a014403a820d0226045c00688570af20ac40128051041a16b42e98aff02321ddc4ba892912aa1e5c60885fd040610942d1830301c222441a484f50cca1a3a020c01f12260104114802500a208040cf802500a2072c0858b0c808300940288913003e072c1038201037a2154015819d00a201ac35d8124803f2e9400f403190aa20740da80a2803f007c014c1050019007e08e800d004a014400f80410052005c15881f1022e16b4005891311e6019447e84fb04b20c3c443805d028606d409380eb13ea1d8c3808201006210842ed4031840206d4093803101d6017c4fa807104d501760f881170176027c2f480eb00b9019601280510016045c2318351174d00a600683bf005101062bc8017802e215200fc11d04520094028806500520db402b81f1022e0034001800b036a016c3fb891311e6066447e825904020b9402082f509f607c408b800d0b5a02ec06180d3024e03ac45d89f502ca1d6c50c875d097e1de400f876d0f8601dc06f402983e2045c006802500a216b407485d30a6e1204498842b084e1ddc15382a9143224a44aa8a3b0072047c10486a300f20edc27d8b630a4618c4332835b02ee22440cc847f040a06b401440798e5a1ccc2ce85970cc213fc58b4065801a15c42b98057023a00342b98571045207c408b802500a216b4001800b036a016c48988f3033223f410082e509f6010423f811705ea02ec09380eb117627d40b2801d0ec6286425f805f0e021db428d85f704d5010623f84fb118e009402881b50e121c3c50c8773069a27d422d83b501d60ae409385cd0082027a02bc3bb023a0136231802500a225bc09b805b08e1001e056800701ed00a61cb838f0372023200fc4c90b7201fa00ac2010d3214ba006c00d01f60062006c00d0452067c01284bb121e00a400f800d009a19a45d382fb0a5e00541af814c809b013448785b703e2009425d8ba1099e1ed44ba8319061e207403c812100ca18dc52c85630a9a15c402b843b074a25dc1f14065804a12ec0268ba10f761c441878079024223cc18c881d0f6a25d438087af099e19642db81f1022e05ec0a983790176033c05f80650cba23f2032c95509f62d8c5968065045607840bc822480cb2554134826b0b2a01940a88735088e12d2026c90f0cb2009425d8685097e133c18c80ad10390036015819d009a00a400f865903320b9401688f3004a12ec487802f05b619a400680250976196401688f317421eec38883790176035a026c029003e0664015802f121e009425d80b10cb20b9401688f305b619a4026800d85f6003404a404d8a6e1964172802d11e60b6c2db81f1022e2e8426780f50f5e1eec3da87b90ae21c4c494871112ea1dcc4bb805b030e0ddc1bc854d059a080c04480bb074a283c052812b009a0ed40c880eb084a157440582fc805b16dc0688983125e0de200fc0db0c7a007c20080da803f036c31e802902f6054c01284bb121e007c000802d010615d429b80d103e21ca40d387090e1a0e9c1d481dd0daa299c4918445015500b6487801f0052009425d80d103e200bc0cc802b05ca087c0af870911fa1c4c01687cb02d100b62c582db0d3205fc4b7805b030e04dc44882cd040600b40e44029805203c401480b9015208a40cf89b3061e01e43da89751436009425d814591e603740da8977025e050e02b8562827f0c3c03c4029805202a407dc319001605a2014c0b9015208a401284bb121e0c3c03c8121027e067c0de82fb0ec202b44bc8029082e050c0b0812901c203ec287413f804a12ec48780a901720c3c03c81210cb208a434284bf015a067a090c1170d7a0c641a8881c817302e431e80da817302e403c80250976036c10080a90452243c34c852f033d04260c788f28173036c31e80a905ee2e9a054c025097602e40de8329003200bc015819d0d0202a40de82db072e06740b080ac8173042406d801903320b9401284bb005e00ac0f88117136606743dd81b50e22) (ReplayFast.packedGroup 6 0x2c40818007804a014400681c3000e244c0e5828f005e2c32003c7f7118e009402880390332215401080d10052224401e8007065100f61a982e5022e16a429483390f5e1eec38d89550e220abc275832f006900a6006802101a20094028803910aa0a040cc82e50cb2070c05381bf068a00f41a486db0f5e1eec4aa871115c60bd40ed80ec8043003401c88550cd2009402881c30522038c1a28095007a0d245b680211122245c3d7895515de016c4bc80288043070c42a8291068a00ac11e8361011a027c023806d004208ba01cc00d004a01440e1810f174e00e4013804b050e1dec0e38367083625e40ec827080730034012805103862e9c17081ed0cb219a417d803d0f4e046c05d81430279008e1408396802f083401140118442103c02a400980a6003401c82f9038600240a4829101ba005c01f40098072002c0e182f9002200345d28041007a243c14380730012004401c8ba5038604fc020c659001a045c00587f7118e07b45d185a90a520ccc3d787b50c6e14ec5d3871b12aa01ac17080cf017e22442b186b1165205d40478556807b08343df4039802208a431f819e806b1ca409a80ae802f08f401a401193aa004401c800b0cb6016c005800d03861a045d28155002e0b4c101809c8073014c03a80b0806b0454230816500de05041d0402f83960432016c63f00550046008802e80131dec0e3800903a9004600c865b0652001c00c80b080030004008802f020a2002008c0010116004200dc0110032000431e8105103d004605880018022002c000802511e600b40cc8051001a0a04334801b06da17ac02784e100f6038c02c866711f900b60cc87f7003614dc32c800d0b5215cc04c828c8037016c006819905ca132c02882810652061c2c583ff03a61af455a804f06621dd44b787bb01661c4400d81b4805306d4097809f002f084c16940018002004600588548003003400f8029004a01441408001002e045c087805b06da002c0278a7d00ae08fc00881991226080c47e877505ca06cc27d838d069200b407580ef024e0354088842f06f6066c3a782ad12aa2e62016c2b305f900a6012805100060034140800100b600a4255896f118e1fdc0cc8913088213ec0c982e5036603cc0da8665071a2244050808d07a603f2014c05b004a0144001800d0502000401480d1006a18f42c68bd30ff6232c444804f080e076c0c9802d039900d601280510052133400680d10502000400b88c70fee06640c988fd005a076c0fa81e50476080c60887830f121e1449087730f862934060827f04e62b8a00bc01f021e11fc592801706da002c02b88fc802f11fc012847d00520344266802500a211f40148017001a000401a802d12a623f201ac003001a0a040ed8bd30476244c101827b0366304413a82770f1624a42d0805f0dca1e4c4f3851902ad00b602d802500a200a400680010ba6005c08b802d0b4200d42c68199122606cc01c8891007a0e240ad8042807b057414082e301ce20ac1c180b280731ca43de8454806b016c012805100060034140804f014229f420389c7040609ec1d18c1101f21e2c0958711016a1ca44488211065900b629b85d3090209f43bb8975125225543cb8a3b023e00e4142820913ce0edc213842b00f100a60288003001a0a0414881b501c60d1402d812f025a02840c5858d013e04cc0f1823d06e1005e0068001021e15c42b980170502013c0b5400180320ca401780db00560a1c2c581b30d32000402d80a1071d007e55088f48037034417a400d8052007c00685ad005a196436d87af0f761ed43db87b912aa1c0437889750e921dcc02082a1009a07a4158857916b601842d781e102f207dc1348399080a153c21285cd0bae0e942bf8203045a00d4022801b07c6094423e81670dea133c4ce803c809b0034016865900520094028806700ca00a2020c659001a1b6c3da89750fd900b6014802500a201041068167022600a4020800d005a15e415881e9003e16b42e985370c8a114c3bb877f12ea24a438887010f2e00e408f85fd083a0ac406881c500c209ac17a842d00c60ba43a040418052107400f84cd00520034016800b0af20ac40f485ad01a201ac3b887970dfa17ec0d88b11038a175c31e87fb1196207c4ce819706d500b60148041129900a600f800d0b5a231c3fb80290cb21b6c3dd87b50f6e1c044ba8749005a112c02681e9056215e400d81e103ee2cec13481790a9e10142eb80630c4d0136016844b0052013402e8659001a1b6c3da89750b5a174c29b8573023606845b0854703e60ad41d5404d833200a432c800d0db61fdc463804d00bb00a442a8199005600b42258659001a1b6c3dd8711004a01440ce82e50e620322016c0290cb2003400f86db0f6e1d243da89750f761c043d787f7118e16b4479802d03d20ac42bc801b16b601840f781e103ee09a420280810bae094437b86f90d621d0c03e83e7027205c4216402d803e00a4479865903320b940164029974a007c0068029056207a4489802500a216b447980d100d61bf4134824700ba0c3c4438071003e231c3fb80d1001a16b40f482b100d61bf4135806304d201840e2871d0cca0b9c3948249049a092c36887090e1e1c4414d8357125a19d42cb8443098a12bc36b876506321404243407191220cdc2ed405d801a00a415881e90b5a))) (q (q (ReplayFast.packedGroup 5 0x374132800b09c20a1c1c68365038e0d9c0368115003a0314511814b0bd22ec413140238012005e00b8812803f19043348009003d006e00d8007000200540038001001600c2010c7f700161f2200dc30f0035006600480188037221c00588048033204c00ac63f103900260048019000d002600a863d002a0024005881e8033112c00483190035005600380150896002406c801a802b003400a80d1000e112c004801b03da20744638913004a014400c82eb010a224404386650e52243c384870d0af2286453389230bde1cb429580328033001c2258009174e006a00ac81d08960094028800d022e001c004801b03da244c3fb88c7174e0bac00a8891121e1994173857900321de458a80230042130426486a70bde1cb401787c70f8a1d2c3a380330a6e00a42a54033822e20740128051000e0d441dc834c805f15e4332881d022e1fdc463800716522c3c2cb82ab0dba023c2b185370ba62c5c39f8600804706d412c88fd0a0a17b2010c00d000e112c004801b118e006440e802500a2244c5d382eb11220c3c08b80210f8e1d2c3b98351012e008a014c5790a6e02f409d86e8804724843328117000e110427d89f5169a00dc22c4021801a001c225800900361fdc4638019122620740128051174e0bac4488015121e0c3c08b8b29161e0d444908665022e0094003844109f62d3422c851d006e148200cc009103a112c0128051000e006c5d381170042001c00c84c909820024489881d001a112c012805100362e9c1758891022e1f045878015121e2ca43ca876f0dde15e40da81ed03661fdc4638033071a0a9c19e8b1102de19d4101822d06a213ec04940198012112c003801b174e2074225802500a2045c0038019004309641a840198012244c40e800d004a01441758891022e001c3e08b0f002a243c594876f0fee231c03b851d006613ec2f1400980320c6400c800903da077c00384cb0cb200840b481010b52216c1468107074a1ebc3da879512ea0adc15080cd102a12542c083bb0b9a0fdc1ec402180160026004881d01b20062004c019004a0024459401988960004003400983da001c26586590d7a19bc47e896f0f761c4418788870c5a03fc4488729017603440da8128800f001c00488f3004a014400c807510950066004800700320c6440940198012001c00bc00b11e5001e0128051001a001c0108019023a01d418c88570ce206cc00b4019800e00940288075000e00a400c800d004a014401080230b5219644c187af022e200406382931099008e1068291037a009c0118671100100a6010800d000e0094028820d03be0c3c18c804b00d100860058007800e) (ReplayFast.packedGroup 4 0xb40f68117000e2e843d787bb0f6e1c6c4aa87110e9213ac58782f5019e02fc0088579066616a429d82c50dcd0046005800f103a243c0068053005a07b4001826511220b9c0038ba10f761c4417a80bb001225dc0a1812f00220f22007c00b063200b2005c009001621f4003830f0001002e575863f061e19040018913000e2e843dd8711062220743d789550e361ee417284cf022e196400585370f3e21543fb802500120034007889106a613ac1578af108aa2b8c190826f0bb204d436586cf006a1b0c38286a50b92033c0a7815100920afc214809a801f016c029800d0502001c05386cd09c2162c0c3804f0142271c13d8775065a02dc4be400b95d6045c5d282e50006001c006865917421ebc3dd87130e362554388830f0622008431f881d10aa002c448835309d60abc4c2845509c60c842ca88fd09ea04d401a848d08ee033c0758185039e0bf2005c053001a00241ea81550191001600484008007014c00580030056001c31f80008007000c0028aeb0622000a005c31900050016004895e8007007c00c801b001a0a440038027036a000c1708015001603742708287071a0d940e3836700da045400e80c5029600140078130802b006c17b80150012032c00488f501ca042200ac01f0036008c00a800d0522001c01381b50006)) (q (ReplayFast.packedGroup 2 0x1c0018ba10f6a25d457f85b50b4a1ee43b987af12aa24a40f684cf0cb200ec1d2853706661fdc2ba8117059223f40e684fb0cce08741a4801106060b8410188910ab62c3c36a8465002500460048977000e064428f842507b6048c182400f8c7e2e9400680530016000c007881d04ca224417386650fee) (ReplayFast.packedGroup 1 0x12000445b863f118d00060048003000e000418c8016800718fc00180051225000e029800b001a00b418c881d001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296213 : (runProg 6 (evenMask 217) (s2296213,get4 s2296213 0) p2296213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h26 h28 h30 h50 h60 h63 h64 h100 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296213 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3940,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z916 u90 90) u114 114),(R u37 Z1910 37),(R Z2884 u64 64)⟩,⟨⟨(R u71 Z320 71),Z4043,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1128,Z2227,(R u63 Z3226 63)⟩,⟨⟨Z531,Z4148,Z531,Z531⟩,(R (R Z1388 u89 89) u92 92),(R u63 Z2394 63),Z3534⟩,⟨(R u71 Z739 71),Z1641,(R u100 Z2681 100),Z3784⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3960,(R u65 Z62 65),(R u65 Z62 65)⟩,Z961,(R u101 (R u71 Z1999 71) 101),Z2909⟩,⟨⟨(R u71 Z366 71),Z4065,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1174 71),(R u100 Z2264 100),Z3309⟩,⟨Z576,(R Z1470 u30 30),(R Z2460 u64 64),Z3613⟩,⟨Z777,(R u101 (R u65 Z1692 65) 101),Z2753,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3984,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1020 u92 92),(R u57 Z2067 57),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z447,Z4094,Z447,Z447⟩,Z1209,Z2330,Z3339⟩,⟨Z631,Z1542,(R u50 Z2551 50),Z3691⟩,⟨Z802,(R u100 Z1848 100),Z2793,Z3882⟩⟩,⟨⟨⟨Z261,Z4007,Z261,Z261⟩,(R Z1074 u69 69),(R Z2165 u105 105),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z484,Z4125,Z484,Z484⟩,Z1231,Z2366,Z3446⟩,⟨Z697,Z1581,Z2630,Z3722⟩,⟨(R u50 Z868 50),(R u100 Z1869 100),Z2839,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3945,(R u65 Z23 65),(R u65 Z23 65)⟩,Z926,(R u101 Z1933 101),Z2888⟩,⟨⟨(R u71 Z330 71),Z4048,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1139 7),(R u100 Z2251 100),(R (R u63 Z3234 63) u64 64)⟩,⟨⟨Z540,Z4158,Z540,Z540⟩,(R (R Z1392 u92 92) u123 123),Z2421,Z3563⟩,⟨(R u71 Z746 71),Z1648,Z2691,Z3791⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3966,(R u65 Z66 65),(R u65 Z66 65)⟩,Z970,Z2026,(R u57 Z2920 57)⟩,⟨⟨(R u71 Z370 71),Z4070,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1186,Z2268,(R Z3315 u127 127)⟩,⟨(R Z595 u92 92),(R (R Z1495 u89 89) u125 125),Z2479,Z3635⟩,⟨Z787,(R u50 Z1732 50),(R u50 Z2764 50),Z3861⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3989,(R Z165 u36 36),(R Z165 u36 36)⟩,Z1025,Z2086,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨(R u26 Z454 26),(R Z4098 u60 60),(R u26 Z454 26),(R u26 Z454 26)⟩,Z1215,Z2340,Z3378⟩,⟨(R Z647 u69 69),Z1553,(R (R u50 Z2563 50) u58 58),Z3701⟩,⟨Z808,(R u100 Z1852 100),(R Z2800 u114 114),Z3895⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4012,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1098 u30 30),Z2193,Z3158⟩,⟨⟨(R Z492 u90 90),Z4129,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u57 (R u26 Z1244 26) 57),Z2370,Z3477⟩,⟨Z704,Z1590,(R Z2643 u113 113),Z3741⟩,⟨(R u50 Z877 50),(R u101 Z1889 101),(R Z2858 u127 127),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3950,(R u65 Z32 65),(R u65 Z32 65)⟩,Z945,(R u101 Z1940 101),Z2896⟩,⟨⟨(R u7 Z338 7),Z4055,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1158 71),Z2255,Z3301⟩,⟨⟨Z547,Z4163,Z547,Z547⟩,(R u28 (R u26 Z1397 26) 28),Z2435,Z3570⟩,⟨Z758,(R Z1655 u92 92),(R u37 Z2710 37),Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3973,(R u65 Z71 65),(R u65 Z71 65)⟩,Z999,(R u100 Z2049 100),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z398 1),Z4075,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1195,(R u37 Z2281 37),Z3322⟩,⟨Z599,(R (R Z1499 u89 89) u125 125),Z2485,Z3647⟩,⟨Z794,(R u100 Z1753 100),Z2768,Z3874⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3994,(R u100 Z182 100),(R u100 Z182 100)⟩,(R Z1049 u5 5),Z2126,(R u122 Z3090 122)⟩,⟨⟨(R u26 Z459 26),Z4115,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1221,Z2346,Z3386⟩,⟨Z657,(R u63 Z1563 63),Z2594,Z3708⟩,⟨Z833,(R u100 Z1859 100),(R u63 Z2808 63),Z3899⟩⟩,⟨⟨⟨Z293,Z4034,Z293,Z293⟩,Z1115,Z2205,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z514,Z4136,Z514,Z514⟩,(R u28 (R u26 Z1291 26) 28),Z2377,Z3515⟩,⟨(R u7 Z714 7),(R Z1605 u127 127),Z2647,Z3760⟩,⟨(R u50 (R u26 Z882 26) 50),(R u101 Z1895 101),Z2866,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3955,(R u1 Z40 1),(R u1 Z40 1)⟩,Z952,(R u37 (R u7 Z1973 7) 37),Z2905⟩,⟨⟨(R u7 Z344 7),Z4060,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1167 71),Z2259,Z3305⟩,⟨(R u28 Z562 28),(R u28 (R u26 Z1408 26) 28),Z2453,Z3585⟩,⟨Z772,(R u37 (R u1 Z1666 1) 37),(R u101 Z2729 101),Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3978,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1015,(R u100 Z2055 100),(R u57 Z2928 57)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4086,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1201,(R u101 Z2311 101),Z3328⟩,⟨Z612,Z1534,(R u57 (R u50 Z2493 50) 57),Z3666⟩,⟨Z798,(R Z1788 u36 36),(R u50 Z2772 50),Z3878⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4000,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1060,(R Z2140 u58 58),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z473,Z4119,Z473,Z473⟩,Z1225,Z2358,Z3424⟩,⟨Z681,(R u63 Z1571 63),Z2616,Z3716⟩,⟨(R (R Z859 u89 89) u113 113),(R u100 Z1865 100),(R u63 Z2817 63),Z3906⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4039,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1124,(R (R Z2220 u105 105) u123 123),(R u122 Z3201 122)⟩,⟨⟨Z523,Z4142,Z523,Z523⟩,(R u28 Z1346 28),(R u63 Z2385 63),Z3524⟩,⟨(R u7 Z723 7),(R u28 Z1623 28),(R u50 Z2660 50),Z3776⟩,⟨Z902,(R u101 Z1901 101),(R Z2880 u64 64),(R Z3934 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3941,(R u65 Z19 65),(R u65 Z19 65)⟩,Z917,(R u37 Z1911 37),(R Z2885 u64 64)⟩,⟨⟨(R u71 Z321 71),Z4045,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1129,Z2230,(R u63 Z3231 63)⟩,⟨⟨Z532,Z4149,Z532,Z532⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u63 Z2401 63),Z3545⟩,⟨(R u71 Z740 71),Z1642,Z2682,Z3786⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3963,(R u65 Z63 65),(R u65 Z63 65)⟩,Z964,(R u101 (R u71 Z2000 71) 101),Z2910⟩,⟨⟨(R u71 Z367 71),Z4066,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1175 71),Z2265,Z3310⟩,⟨Z577,(R Z1472 u30 30),(R Z2461 u64 64),Z3619⟩,⟨Z778,(R u101 (R u65 Z1698 65) 101),(R u50 Z2754 50),Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3985,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1021 u92 92),(R u57 Z2070 57),(R u122 (R (R Z2998 u90 90) u114 114) 122)⟩,⟨⟨(R u26 Z450 26),Z4095,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1210,Z2335,Z3352⟩,⟨Z635,(R Z1548 u90 90),(R u50 Z2557 50),Z3694⟩,⟨Z803,(R u100 Z1849 100),Z2794,Z3883⟩⟩,⟨⟨⟨Z264,Z4008,Z264,Z264⟩,(R Z1075 u69 69),Z2170,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z489 u90 90),(R Z4126 u60 60),(R Z489 u90 90),(R Z489 u90 90)⟩,Z1233,Z2367,Z3449⟩,⟨Z699,Z1582,Z2639,Z3724⟩,⟨(R u26 Z869 26),(R u100 Z1870 100),(R Z2853 u127 127),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3946,(R u65 Z25 65),(R u65 Z25 65)⟩,Z935,(R u101 Z1936 101),Z2889⟩,⟨⟨(R u71 Z331 71),Z4050,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1145 7),Z2252,(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z541,(R Z4159 u60 60),Z541,Z541⟩,(R (R Z1393 u89 89) u123 123),(R Z2432 u127 127),Z3566⟩,⟨(R u71 Z748 71),Z1652,(R u100 Z2692 100),Z3792⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3967,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u28 Z988 28),Z2031,(R u57 Z2921 57)⟩,⟨⟨Z386,Z4071,Z386,Z386⟩,Z1189,(R u100 Z2269 100),Z3317⟩,⟨(R Z596 u92 92),(R (R Z1496 u89 89) u125 125),Z2481,Z3641⟩,⟨Z788,(R Z1734 u36 36),(R u50 Z2765 50),Z3866⟩⟩,⟨⟨⟨Z179,Z3990,Z179,Z179⟩,Z1028,Z2117,(R u57 Z3013 57)⟩,⟨⟨Z455,Z4099,Z455,Z455⟩,Z1217,Z2341,Z3382⟩,⟨(R Z651 u69 69),(R u63 Z1557 63),(R (R u50 Z2565 50) u58 58),Z3703⟩,⟨(R u1 Z814 1),(R u100 Z1853 100),(R Z2804 u114 114),Z3896⟩⟩,⟨⟨⟨Z285,Z4013,Z285,Z285⟩,(R Z1102 u30 30),Z2194,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z493,Z4132,Z493,Z493⟩,(R u57 (R u26 Z1245 26) 57),Z2371,Z3501⟩,⟨Z705,Z1591,(R (R Z2644 u113 113) u123 123),Z3756⟩,⟨(R u26 Z878 26),(R u101 Z1890 101),Z2859,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3951,(R u65 Z33 65),(R u65 Z33 65)⟩,Z947,Z1957,Z2897⟩,⟨⟨(R u7 Z339 7),Z4056,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1161 71),Z2256,Z3302⟩,⟨⟨(R u28 Z549 28),(R Z4165 u60 60),(R u28 Z549 28),(R u28 Z549 28)⟩,(R u28 Z1402 28),Z2437,Z3572⟩,⟨Z762,Z1656,(R u37 Z2712 37),Z3826⟩⟩,⟨⟨⟨Z87,Z3975,Z87,Z87⟩,Z1000,Z2051,(R u57 Z2925 57)⟩,⟨⟨(R u65 Z415 65),(R Z4076 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1197,(R u37 Z2291 37),Z3324⟩,⟨Z602,Z1528,Z2486,Z3651⟩,⟨Z795,(R Z1763 u114 114),Z2769,Z3875⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3995,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1051,Z2132,(R u122 Z3092 122)⟩,⟨⟨(R u26 Z460 26),Z4116,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1222,Z2347,Z3388⟩,⟨Z661,(R u63 Z1566 63),Z2600,Z3710⟩,⟨(R u65 Z840 65),(R u100 Z1861 100),(R u63 Z2811 63),Z3900⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4035,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1120,(R (R Z2217 u105 105) u123 123),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z515,(R Z4137 u60 60),Z515,Z515⟩,(R u28 (R u26 Z1302 26) 28),Z2380,Z3517⟩,⟨(R u7 Z719 7),Z1606,(R u50 Z2648 50),Z3762⟩,⟨(R u50 Z883 50),(R u101 Z1896 101),Z2869,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3956,(R u1 Z42 1),(R u1 Z42 1)⟩,Z954,(R u37 (R u7 Z1974 7) 37),Z2906⟩,⟨⟨Z360,Z4061,Z360,Z360⟩,(R u71 Z1169 71),(R u100 Z2260 100),Z3306⟩,⟨Z568,(R (R u28 Z1419 28) u60 60),(R Z2456 u64 64),Z3589⟩,⟨Z773,(R u37 (R u1 Z1672 1) 37),(R u101 Z2736 101),Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3980,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1017 u92 92),(R u100 Z2056 100),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z440,Z4088,Z440,Z440⟩,Z1202,(R u101 Z2317 101),Z3333⟩,⟨(R Z621 u5 5),Z1536,(R u57 (R u50 Z2497 50) 57),Z3668⟩,⟨Z799,(R u100 Z1799 100),Z2781,Z3879⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4001,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1064,(R Z2141 u58 58),(R u57 Z3110 57)⟩,⟨⟨Z477,Z4122,Z477,Z477⟩,Z1226,Z2359,Z3439⟩,⟨Z684,(R u63 Z1572 63),Z2618,Z3718⟩,⟨Z864,(R u100 Z1866 100),(R u63 Z2824 63),Z3907⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4040,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1125,(R (R Z2222 u105 105) u123 123),(R u122 Z3202 122)⟩,⟨⟨Z525,Z4143,Z525,Z525⟩,(R u28 Z1347 28),(R u63 Z2388 63),Z3525⟩,⟨(R u7 Z725 7),(R (R Z1630 u30 30) u64 64),Z2678,Z3778⟩,⟨(R (R Z912 u90 90) u114 114),(R u101 (R Z1904 u69 69) 101),(R Z2881 u64 64),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3943,(R u65 Z21 65),(R u65 Z21 65)⟩,Z921,(R u37 Z1912 37),Z2886⟩,⟨⟨(R u71 Z327 71),Z4046,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1135 7),Z2236,(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z535,(R Z4150 u60 60),Z535,Z535⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2409,Z3546⟩,⟨(R u71 Z742 71),Z1646,(R u100 Z2683 100),Z3787⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3964,(R u65 Z64 65),(R u65 Z64 65)⟩,Z966,Z2011,Z2911⟩,⟨⟨(R u71 Z368 71),Z4068,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1177,(R u100 Z2266 100),(R Z3311 u127 127)⟩,⟨Z579,Z1487,Z2462,Z3620⟩,⟨Z779,Z1712,(R u50 Z2758 50),Z3841⟩⟩,⟨⟨⟨Z141,Z3986,Z141,Z141⟩,(R Z1022 u92 92),(R u57 Z2074 57),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R u26 Z452 26),Z4096,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1212,Z2336,Z3372⟩,⟨Z637,(R Z1551 u90 90),(R u50 Z2560 50),Z3696⟩,⟨Z804,(R u100 Z1850 100),Z2795,Z3884⟩⟩,⟨⟨⟨Z267,Z4009,Z267,Z267⟩,Z1076,Z2172,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R Z490 u90 90),(R Z4127 u60 60),(R Z490 u90 90),(R Z490 u90 90)⟩,(R u57 (R u26 Z1239 26) 57),Z2368,Z3458⟩,⟨Z701,Z1584,(R (R Z2641 u113 113) u123 123),Z3732⟩,⟨(R u50 (R u26 Z873 26) 50),(R u37 Z1875 37),(R Z2856 u127 127),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3947,(R u65 Z26 65),(R u65 Z26 65)⟩,Z938,(R u101 Z1937 101),Z2893⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4051,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1146 7),Z2253,(R (R u63 Z3236 63) u64 64)⟩,⟨⟨Z545,Z4160,Z545,Z545⟩,(R u28 (R u26 Z1395 26) 28),(R Z2433 u127 127),Z3568⟩,⟨(R u71 Z749 71),(R Z1653 u92 92),(R u100 Z2693 100),Z3801⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3971,(R u65 Z69 65),(R u65 Z69 65)⟩,Z993,(R Z2033 u36 36),(R u57 Z2922 57)⟩,⟨⟨Z387,Z4072,Z387,Z387⟩,Z1191,Z2272,Z3319⟩,⟨(R Z597 u92 92),(R Z1497 u125 125),Z2482,Z3644⟩,⟨Z790,(R u100 Z1749 100),(R u50 Z2766 50),Z3868⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3991,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1032,Z2119,(R u57 Z3014 57)⟩,⟨⟨(R u26 Z456 26),Z4100,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1219,Z2342,Z3384⟩,⟨Z652,(R u63 Z1560 63),(R (R u50 Z2566 50) u58 58),Z3706⟩,⟨(R u1 Z817 1),(R u100 Z1854 100),Z2806,Z3897⟩⟩,⟨⟨⟨Z287,(R Z4014 u60 60),Z287,Z287⟩,Z1104,Z2195,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z497,Z4133,Z497,Z497⟩,(R u57 Z1248 57),Z2375,Z3505⟩,⟨(R u7 Z710 7),(R Z1603 u127 127),(R Z2645 u123 123),Z3758⟩,⟨(R u50 (R u26 Z879 26) 50),(R u101 Z1891 101),Z2863,Z3926⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3952,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z948,(R u37 (R u7 Z1962 7) 37),Z2901⟩,⟨⟨(R u7 Z341 7),Z4057,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1163 71),(R u100 Z2257 100),Z3303⟩,⟨(R u28 Z552 28),(R u28 (R u26 Z1405 26) 28),Z2440,Z3575⟩,⟨Z768,(R Z1657 u92 92),(R u37 Z2716 37),Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3976,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1002,Z2052,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z418 65),Z4077,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1198,Z2299,Z3325⟩,⟨Z605,Z1529,Z2487,Z3663⟩,⟨Z796,Z1765,(R u50 Z2770 50),Z3876⟩⟩,⟨⟨⟨Z184,(R Z3996 u60 60),Z184,Z184⟩,Z1054,Z2135,Z3095⟩,⟨⟨Z467,Z4117,Z467,Z467⟩,Z1223,Z2348,Z3390⟩,⟨(R Z675 u30 30),(R u63 Z1568 63),Z2606,Z3713⟩,⟨(R u65 Z843 65),(R u100 Z1862 100),Z2813,Z3901⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4036,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1121,(R Z2218 u105 105),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z520,Z4138,Z520,Z520⟩,(R (R (R u26 Z1313 26) u30 30) u58 58),Z2382,Z3519⟩,⟨(R u7 Z720 7),(R u28 Z1611 28),(R u50 Z2651 50),Z3763⟩,⟨(R u50 (R u26 Z884 26) 50),(R u101 Z1898 101),Z2875,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3957 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,Z956,(R u101 (R u71 Z1988 71) 101),Z2907⟩,⟨⟨(R u71 Z362 71),(R Z4062 u60 60),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1171 71),Z2262,Z3307⟩,⟨Z573,Z1447,(R Z2458 u64 64),Z3593⟩,⟨Z774,(R u37 (R u1 Z1677 1) 37),(R u101 Z2742 101),Z3831⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3982,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1018 u92 92),Z2057,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u26 Z443 26),Z4090,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1203,(R (R Z2325 u105 105) u125 125),Z3334⟩,⟨Z626,Z1540,(R u57 Z2503 57),Z3670⟩,⟨Z800,Z1817,Z2783,Z3880⟩⟩,⟨⟨⟨Z188,Z4002,Z188,Z188⟩,(R Z1070 u69 69),(R Z2142 u58 58),(R u57 Z3111 57)⟩,⟨⟨Z479,Z4123,Z479,Z479⟩,Z1227,Z2362,Z3443⟩,⟨Z685,Z1574,Z2620,Z3719⟩,⟨Z865,(R u100 Z1867 100),Z2829,Z3908⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4041,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1126,Z2223,(R u122 Z3203 122)⟩,⟨⟨Z526,(R Z4144 u60 60),Z526,Z526⟩,Z1367,Z2389,Z3530⟩,⟨(R u71 Z733 71),Z1634,(R u100 Z2679 100),Z3780⟩,⟨(R (R Z914 u90 90) u114 114),Z1905,Z2882,Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3944,(R u65 Z22 65),(R u65 Z22 65)⟩,Z924,(R u101 Z1932 101),Z2887⟩,⟨⟨(R u71 Z328 71),(R Z4047 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1137 7),(R (R Z2248 u36 36) u60 60),(R (R u63 Z3233 63) u64 64)⟩,⟨⟨Z538,Z4151,Z538,Z538⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2415,Z3548⟩,⟨(R u71 Z745 71),Z1647,(R u100 Z2690 100),Z3789⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3965,(R u65 Z65 65),(R u65 Z65 65)⟩,Z969,Z2025,(R u57 Z2919 57)⟩,⟨⟨(R u71 Z369 71),Z4069,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1182,(R u100 Z2267 100),(R Z3314 u127 127)⟩,⟨(R Z593 u92 92),(R Z1494 u89 89),Z2469,Z3632⟩,⟨Z785,(R u50 Z1729 50),(R u50 Z2760 50),Z3854⟩⟩,⟨⟨⟨Z153,Z3988,Z153,Z153⟩,Z1023,(R u57 Z2076 57),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z453,(R Z4097 u60 60),Z453,Z453⟩,Z1213,Z2339,Z3373⟩,⟨Z638,(R Z1552 u90 90),(R (R u50 Z2562 50) u58 58),Z3699⟩,⟨Z806,(R u100 Z1851 100),Z2799,Z3885⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4010,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1077,Z2191,(R u57 Z3124 57)⟩,⟨⟨(R Z491 u90 90),Z4128,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u57 (R u26 Z1242 26) 57),Z2369,Z3469⟩,⟨Z702,Z1585,(R (R Z2642 u113 113) u123 123),Z3733⟩,⟨(R u26 Z875 26),(R u37 (R Z1888 u5 5) 37),(R Z2857 u127 127),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3949,(R u65 Z31 65),(R u65 Z31 65)⟩,Z940,(R u101 Z1939 101),Z2895⟩,⟨⟨Z334,Z4054,Z334,Z334⟩,(R u7 Z1149 7),(R u100 Z2254 100),(R u63 Z3237 63)⟩,⟨⟨Z546,(R Z4162 u60 60),Z546,Z546⟩,(R u28 (R u26 Z1396 26) 28),(R Z2434 u127 127),Z3569⟩,⟨(R u71 Z751 71),(R Z1654 u92 92),Z2700,Z3820⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3972,(R u65 Z70 65),(R u65 Z70 65)⟩,Z997,(R Z2034 u36 36),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z389 1),Z4074,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1194,(R u37 Z2278 37),Z3321⟩,⟨(R Z598 u92 92),(R (R Z1498 u89 89) u125 125),Z2483,Z3645⟩,⟨Z791,(R u100 Z1751 100),Z2767,Z3873⟩⟩,⟨⟨⟨Z181,Z3992,Z181,Z181⟩,(R Z1046 u5 5),Z2121,(R u122 Z3089 122)⟩,⟨⟨(R u26 Z457 26),Z4114,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1220,Z2345,Z3385⟩,⟨Z653,(R u63 Z1562 63),(R (R u50 Z2567 50) u58 58),Z3707⟩,⟨(R u1 Z823 1),(R u100 Z1857 100),Z2807,Z3898⟩⟩,⟨⟨⟨Z290,Z4015,Z290,Z290⟩,Z1107,Z2196,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z512,Z4135,Z512,Z512⟩,(R u57 Z1253 57),Z2376,Z3509⟩,⟨(R u7 Z713 7),(R Z1604 u127 127),(R (R Z2646 u113 113) u123 123),Z3759⟩,⟨(R u50 Z880 50),(R u101 Z1892 101),Z2865,Z3929⟩⟩⟩,⟨⟨⟨⟨Z35,Z3953,Z35,Z35⟩,Z950,(R u37 (R u7 Z1971 7) 37),Z2904⟩,⟨⟨(R u7 Z343 7),Z4058,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1165 71),(R u100 Z2258 100),Z3304⟩,⟨(R u28 Z558 28),(R u28 (R u26 Z1406 26) 28),Z2442,Z3578⟩,⟨Z771,(R Z1658 u92 92),Z2722,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3977 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1006,(R u100 Z2054 100),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z424 65),Z4085,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1200,(R u101 Z2304 101),Z3327⟩,⟨Z609,Z1530,(R u57 (R u50 Z2490 50) 57),Z3665⟩,⟨Z797,(R Z1787 u36 36),(R u50 Z2771 50),Z3877⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3997,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1058,(R Z2138 u58 58),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z470,Z4118,Z470,Z470⟩,Z1224,Z2356,Z3397⟩,⟨(R Z678 u30 30),(R u63 Z1569 63),Z2615,Z3715⟩,⟨(R u65 Z849 65),(R u100 Z1863 100),(R u63 Z2815 63),Z3905⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4037,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1123,(R (R Z2219 u105 105) u123 123),(R u122 Z3195 122)⟩,⟨⟨Z522,Z4140,Z522,Z522⟩,Z1341,Z2383,Z3521⟩,⟨(R u7 Z722 7),(R u28 Z1612 28),Z2654,Z3775⟩,⟨Z891,(R u101 Z1899 101),Z2878,(R Z3933 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z61,Z3958,Z61,Z61⟩,Z958,(R u101 (R u71 Z1997 71) 101),Z2908⟩,⟨⟨(R u71 Z365 71),Z4063,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1172 71),(R u100 Z2263 100),Z3308⟩,⟨Z574,(R Z1469 u30 30),(R Z2459 u64 64),Z3610⟩,⟨Z776,(R u37 (R u1 Z1678 1) 37),(R (R Z2748 u113 113) u125 125),Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3983,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1019,Z2061,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u26 Z446 26),Z4093,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1204,Z2329,Z3337⟩,⟨Z628,Z1541,(R u50 Z2547 50),Z3689⟩,⟨Z801,(R u100 Z1847 100),Z2788,Z3881⟩⟩,⟨⟨⟨Z247,Z4006,Z247,Z247⟩,(R Z1072 u69 69),(R Z2143 u58 58),(R u57 Z3112 57)⟩,⟨⟨Z481,Z4124,Z481,Z481⟩,Z1228,Z2365,Z3445⟩,⟨Z696,Z1580,Z2626,Z3721⟩,⟨(R u26 Z866 26),(R u100 Z1868 100),Z2833,Z3909⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4042,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1127,Z2224,(R Z3208 u125 125)⟩,⟨⟨Z529,Z4145,Z529,Z529⟩,Z1384,(R u63 Z2392 63),Z3531⟩,⟨(R u71 Z736 71),Z1636,Z2680,Z3783⟩,⟨(R (R Z915 u90 90) u114 114),(R u37 Z1906 37),(R Z2883 u64 64),Z3939⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296213 ok2296213)
