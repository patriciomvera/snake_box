import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2383842 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244351) (lf 57349) (lf 57349)) (node (lf 123705863938201) (lf 17047249022) (lf 123705863938201) (lf 123705863938201)) (lf 1153027620096835744) (lf 131407277777063)) (node (node (lf 9887797121270329483268) (lf 3506545) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127555161342088) (lf 1925315) (lf 139104127639725)) (node (node (lf 117108257235091) (lf 10201194520) (lf 117108257235091) (lf 117108257235091)) (lf 12953460911) (lf 999917878962077846) (lf 991319)) (node (node (lf 102815008792731) (lf 139650057355316) (lf 102815008792731) (lf 102815008792731)) (lf 33539064504349) (lf 9298167940976811344076) (lf 3326211))) (node (node (node (lf 1597603) (lf 3424585) (lf 1597603) (lf 1597603)) (node (lf 11208532131) (lf 15034081376) (lf 11208532131) (lf 11208532131)) (lf 117111747322053) (lf 66528037642341)) (node (node (lf 1187975) (lf 3473789) (lf 1187975) (lf 1187975)) (lf 1053944579064422562) (lf 8707854109071898083468) (lf 132507192090855)) (node (node (lf 30238247673875) (lf 10469531676) (lf 30238247673875) (lf 30238247673875)) (lf 31339638464533) (lf 123709622493337) (lf 140754200363224)) (node (node (lf 86322065875085) (lf 139650191573046) (lf 86322065875085) (lf 86322065875085)) (lf 106115557187757) (lf 140202833862815) (lf 3244303))) (node (node (node (lf 13221666949) (lf 3490133) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565667) (lf 131955623329876) (lf 125905692565667) (lf 125905692565667)) (lf 57729796874311) (lf 16712016101)) (node (node (lf 11879456909) (lf 12885426183) (lf 11879456909) (lf 11879456909)) (lf 103915728511141) (lf 101553310987325458780586000) (lf 13577312605488510992432)) (node (node (lf 118209782210711) (lf 102266124582956) (lf 118209782210711) (lf 118209782210711)) (lf 1499302) (lf 14832853147) (lf 140754603065566)) (node (node (lf 4228112411) (lf 13087801408) (lf 4228112411) (lf 4228112411)) (lf 9298023808194401632412) (lf 123710025212065) (lf 3195163))) (node (node (node (lf 9740205138888510980100) (lf 3457381) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282355879) (lf 139653010145376) (lf 12282355879) (lf 12282355879)) (lf 8560226109437932765320) (lf 68726792478821)) (node (node (lf 1220629) (lf 15436144742) (lf 1220629) (lf 1220629)) (lf 11745452199) (lf 51132995510293) (lf 9445818464107209818288)) (node (node (lf 84122774184073) (lf 100067638165556) (lf 84122774184073) (lf 84122774184073)) (lf 1414164371881812010) (lf 123709890978005) (lf 141304224686305)) (node (node (lf 35736342732825) (lf 14228676692) (lf 35736342732825) (lf 35736342732825)) (lf 35738356162593) (lf 59930430971973) (lf 3178801)))) (node (node (node (node (lf 286727) (lf 3408193) (lf 286727) (lf 286727)) (node (lf 106113677861009) (lf 123158724870216) (lf 106113677861009) (lf 106113677861009)) (lf 1614019) (lf 130857454854310)) (node (node (lf 112710479126669) (lf 3408249) (lf 112710479126669) (lf 112710479126669)) (lf 32438747504683) (lf 5436448837) (lf 139104396091565)) (node (node (lf 117108525703317) (lf 123155503644696) (lf 117108525703317) (lf 117108525703317)) (lf 11879686289) (lf 123709622509781) (lf 1040439)) (node (node (lf 120409073885339) (lf 13087719478) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860061) (lf 1826911) (lf 3514795))) (node (node (node (lf 1409359877) (lf 3195211) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 16107044943) (lf 1351717) (lf 1351717)) (lf 117111747289221) (lf 13282160193960349040712)) (node (node (lf 1433759) (lf 3383707) (lf 1433759) (lf 1433759)) (lf 59926672416805) (lf 909391) (lf 140203907735727)) (node (node (lf 47832447000599) (lf 13892812828) (lf 47832447000599) (lf 47832447000599)) (lf 1387139475112755220) (lf 136904298930377) (lf 208915598639164)) (node (node (lf 121508719730837) (lf 109963645616186) (lf 121508719730837) (lf 121508719730837)) (lf 139100906021045) (lf 8265145767599913156766) (lf 3358995))) (node (node (node (lf 73735) (lf 3162463) (lf 73735) (lf 73735)) (node (lf 12148056197) (lf 123159664394326) (lf 12148056197) (lf 12148056197)) (lf 57729259970569) (lf 16712016073)) (node (node (lf 14026940553) (lf 1105987) (lf 14026940553) (lf 14026940553)) (lf 8707709976289488486564) (lf 114912724066449) (lf 132507192107241)) (node (node (lf 1253401) (lf 109962706092076) (lf 1253401) (lf 1253401)) (lf 12282282134) (lf 53332555817045) (lf 141304359002353)) (node (node (lf 6375858207) (lf 116561118134336) (lf 6375858207) (lf 6375858207)) (lf 35738356244511) (lf 141302345474257) (lf 3178785))) (node (node (node (lf 10268778629) (lf 3228009) (lf 10268778629) (lf 10268778629)) (node (lf 127005875364007) (lf 138553766936676) (lf 127005875364007) (lf 127005875364007)) (lf 647245) (lf 62129722662989)) (node (node (lf 46732801122323) (lf 16912449543) (lf 46732801122323) (lf 46732801122323)) (lf 1450033) (lf 1531274456545656852) (lf 2040037)) (node (node (lf 119307280507017) (lf 13087703092) (lf 119307280507017) (lf 119307280507017)) (lf 103366643761306) (lf 121510733455517) (lf 141303419248833)) (node (node (lf 53328528744465) (lf 15033983072) (lf 53328528744465) (lf 53328528744465)) (lf 96716463925156082222497824) (lf 1603340847951945796) (lf 3375413)))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 1106053) (lf 1106053)) (node (lf 7084274890716363292816) (lf 136352864600136) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 55531042054213) (lf 130857387475110)) (node (node (lf 253969) (lf 3506553) (lf 253969) (lf 253969)) (lf 96218878664867) (lf 7315628109) (lf 9298240007368016167116)) (node (node (lf 117108525670533) (lf 136349643374616) (lf 117108525670533) (lf 117108525670533)) (lf 132503030833297) (lf 123709622509769) (lf 13798732086665336766518)) (node (node (lf 1286173) (lf 116560447045686) (lf 1286173) (lf 1286173)) (lf 35738221912093) (lf 53332690001951) (lf 3227913))) (node (node (node (lf 4630618117) (lf 3342667) (lf 4630618117) (lf 4630618117)) (node (lf 55528894341157) (lf 16912449615) (lf 55528894341157) (lf 55528894341157)) (lf 1630279) (lf 136905372803303)) (node (node (lf 2214731785) (lf 11543085063) (lf 2214731785) (lf 2214731785)) (lf 90673421238057828838834188) (lf 1958095) (lf 9372026984762365821102)) (node (node (lf 100615582834835) (lf 125354795368476) (lf 100615582834835) (lf 100615582834835)) (lf 12685058197) (lf 9150593986187843240136) (lf 17249050813)) (node (node (lf 8117414157133615939724) (lf 117660227125306) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557138605) (lf 12986944728738600452128) (lf 3227927))) (node (node (node (lf 1122439) (lf 3342687) (lf 1122439) (lf 1122439)) (node (lf 125905692565637) (lf 136353804124246) (lf 125905692565637) (lf 125905692565637)) (lf 12101532530700077006856) (lf 1630363545496281130)) (node (node (lf 7674638256168252833928) (lf 14228185172) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488437388) (lf 132506252353737) (lf 132507192074417)) (node (node (lf 31337759285257) (lf 117659287601196) (lf 31337759285257) (lf 31337759285257)) (lf 35737953558553) (lf 53332555767885) (lf 141304358969569)) (node (node (lf 10671579287) (lf 126456722931776) (lf 10671579287) (lf 10671579287)) (lf 34638576148527) (lf 141302345375905) (lf 3178789))) (node (node (node (lf 110511187435657) (lf 3211631) (lf 110511187435657) (lf 110511187435657)) (node (lf 15637733541) (lf 138553901154406) (lf 15637733541) (lf 15637733541)) (lf 876623) (lf 68726792429645)) (node (node (lf 29138736029701) (lf 85772107743256) (lf 29138736029701) (lf 29138736029701)) (lf 35737416605713) (lf 1761367) (lf 2072789)) (node (node (lf 972865490711134344) (lf 116560312827956) (lf 972865490711134344) (lf 972865490711134344)) (lf 103366643761306) (lf 123709890928797) (lf 3162371)) (node (node (lf 88521357631641) (lf 15436636262) (lf 88521357631641) (lf 88521357631641)) (lf 11806208975238511067168) (lf 13134568226422339960868) (lf 3506485)))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 14228774996) (lf 1335331) (lf 1335331)) (lf 46734412128261) (lf 57731273498697)) (node (node (lf 385031) (lf 3375485) (lf 385031) (lf 385031)) (lf 129205167038635) (lf 15906513101) (lf 62129856929895)) (node (node (lf 7822230220957683957892) (lf 98966515908636) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 132504104607889) (lf 119311441666201) (lf 17249018089)) (node (node (lf 85837127663781805736230924) (lf 126456051843126) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570810909) (lf 123710025195735) (lf 3244301))) (node (node (node (lf 11074084997) (lf 3342673) (lf 11074084997) (lf 11074084997)) (node (lf 11611185315) (lf 117661971955796) (lf 11611185315) (lf 11611185315)) (lf 7896134315035445444742) (lf 16712016103)) (node (node (lf 5436088337) (lf 12214255623) (lf 5436088337) (lf 5436088337)) (lf 103915460059301) (lf 62128917192777) (lf 62129722695729)) (node (node (lf 118209782161559) (lf 138548935098396) (lf 118209782161559) (lf 118209782161559)) (lf 4228325431) (lf 6376104027) (lf 141304358887647)) (node (node (lf 2214846491) (lf 131953878499386) (lf 2214846491) (lf 2214846491)) (lf 139101174472861) (lf 1585320401323032608) (lf 3408153))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 10846928735012479320070) (lf 126458870415456) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 119310502125705) (lf 130857723322538)) (node (node (lf 10134659219) (lf 15033491552) (lf 10134659219) (lf 10134659219)) (lf 4228243499) (lf 8265082710607389065360) (lf 141303419117745)) (node (node (lf 10330428900450345598996) (lf 131952938975276) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 66524816023605) (lf 53332555702301) (lf 141304358772929)) (node (node (lf 1318945) (lf 139650862661696) (lf 1318945) (lf 1318945)) (lf 35738356260921) (lf 9445746397716005126304) (lf 3326251))) (node (node (node (lf 1155085) (lf 3408241) (lf 1155085) (lf 1155085)) (node (lf 96768164659336) (lf 139654083887216) (lf 96768164659336) (lf 96768164659336)) (lf 1794253) (lf 132507057873125)) (node (node (lf 46732801187861) (lf 102264782405656) (lf 46732801187861) (lf 46732801187861)) (lf 11216124826914795126800) (lf 122610110881943) (lf 1745077)) (node (node (lf 32437539397651) (lf 126455917625396) (lf 32437539397651) (lf 32437539397651)) (lf 35738222026797) (lf 139103053717709) (lf 3252619)) (node (node (lf 123705863954585) (lf 16644595832) (lf 123705863954585) (lf 123705863954585)) (lf 140750441906352) (lf 7449944167) (lf 3440955))))) (node (node (node (node (node (lf 286725) (lf 3277119) (lf 286725) (lf 286725)) (node (lf 106113677893777) (lf 13422420040) (lf 106113677893777) (lf 106113677893777)) (lf 1597507) (lf 128108608413863)) (node (node (lf 86321394720901) (lf 3252619) (lf 86321394720901) (lf 86321394720901)) (lf 127555161325704) (lf 1925339) (lf 132507057823949)) (node (node (lf 99516339626131) (lf 13892780056) (lf 99516339626131) (lf 99516339626131)) (lf 16174686383) (lf 122060287959190) (lf 991287)) (node (node (lf 120407194837147) (lf 102266795671606) (lf 120407194837147) (lf 120407194837147)) (lf 68723570860085) (lf 9298167940976811344028) (lf 3350935))) (node (node (node (lf 873787397950718084) (lf 3457353) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11476967587) (lf 15301640271) (lf 11476967587) (lf 11476967587)) (lf 112713432342661) (lf 62129454227529)) (node (node (lf 1302673) (lf 3506557) (lf 1302673) (lf 1302673)) (lf 1417261) (lf 663631) (lf 140203907735787)) (node (node (lf 47830433718291) (lf 13087506460) (lf 47830433718291) (lf 47830433718291)) (lf 33538661720085) (lf 136903762026697) (lf 2072701)) (node (node (lf 121506572230797) (lf 105565599039546) (lf 121506572230797) (lf 121506572230797)) (lf 106115557187741) (lf 140202699612375) (lf 3260687))) (node (node (node (lf 13221798021) (lf 3539285) (lf 13221798021) (lf 13221798021)) (node (lf 12148121765) (lf 136353669906516) (lf 12148121765) (lf 12148121765)) (lf 44535120453641) (lf 136905372803273)) (node (node (lf 14026940557) (lf 12886007872) (lf 14026940557) (lf 14026940557)) (lf 97318390243469) (lf 101553901283135817486237712) (lf 13577312605488510795824)) (node (node (lf 6715326495144419672198) (lf 105564659515436) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1499286) (lf 14967070875) (lf 140754603065566)) (node (node (lf 6375596059) (lf 109964048269376) (lf 6375596059) (lf 6375596059)) (lf 9298023808193998979228) (lf 123710025179297) (lf 3391773))) (node (node (node (lf 84122371432581) (lf 3506533) (lf 84122371432581) (lf 84122371432581)) (node (lf 15503581351) (lf 126459138850916) (lf 15503581351) (lf 15503581351)) (lf 8560262138234951729288) (lf 59930565189677)) (node (node (lf 15944596496403) (lf 16107233392) (lf 15944596496403) (lf 15944596496403)) (lf 16040452267) (lf 186923151433796) (lf 9445818464106941382832)) (node (node (lf 119307280507029) (lf 102266661453876) (lf 119307280507029) (lf 119307280507029)) (lf 1414164371881811994) (lf 139103322218715) (lf 141303956250849)) (node (node (lf 53328528777241) (lf 14362001475) (lf 53328528777241) (lf 53328528777241)) (lf 35738222010417) (lf 59930430971941) (lf 3211569)))) (node (node (node (node (lf 286739) (lf 3440961) (lf 286739) (lf 286739)) (node (lf 123705863905425) (lf 125357748158536) (lf 123705863905425) (lf 123705863905425)) (lf 1630403) (lf 1071984270166769830)) (node (node (lf 95118293049477) (lf 3424633) (lf 95118293049477) (lf 95118293049477)) (lf 32438613270563) (lf 6241787981) (lf 132507057627309)) (node (node (lf 99516071190661) (lf 125354526933016) (lf 99516071190661) (lf 99516071190661)) (lf 16174686381) (lf 119311441764553) (lf 843863)) (node (node (lf 120409073901723) (lf 109963377180726) (lf 120409073901723) (lf 120409073901723)) (lf 35738221977645) (lf 53332690034775) (lf 3547567))) (node (node (node (lf 2483101701) (lf 3244363) (lf 2483101701) (lf 2483101701)) (node (lf 29140078338083) (lf 16107823216) (lf 29140078338083) (lf 29140078338083)) (lf 125907840311429) (lf 132506789404901)) (node (node (lf 927837191354318982) (lf 10201653272) (lf 927837191354318982) (lf 927837191354318982)) (lf 59926672416781) (lf 1712335) (lf 140203773485287)) (node (node (lf 84023517438318590189256710) (lf 116558702215196) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1387141674136010772) (lf 123709622395033) (lf 1711436585126035516)) (node (node (lf 6936696433977169445004) (lf 12482895930) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103916399599773) (lf 9371954918371161129118) (lf 3391763))) (node (node (node (lf 188423) (lf 3244383) (lf 188423) (lf 188423)) (node (lf 15369412773) (lf 125358687682646) (lf 15369412773) (lf 15369412773)) (lf 12101532530700077023300) (lf 9150666052579048063176)) (node (node (lf 11879587985) (lf 13422878792) (lf 11879587985) (lf 11879587985)) (lf 8707655931444491223180) (lf 132506252353741) (lf 141303419363565)) (node (node (lf 18143619768341) (lf 11543371820) (lf 18143619768341) (lf 18143619768341)) (lf 35737953558581) (lf 68725987057755) (lf 141304359002337)) (node (node (lf 10805829787) (lf 117660629778496) (lf 10805829787) (lf 10805829787)) (lf 35738356211759) (lf 123709890896033) (lf 3359011))) (node (node (node (lf 110511187370117) (lf 3309929) (lf 110511187370117) (lf 110511187370117)) (node (lf 8486322024707295297670) (lf 139653278580836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 745549) (lf 62129722662957)) (node (node (lf 15944596496389) (lf 16912539772) (lf 15944596496389) (lf 15944596496389)) (lf 35737416622125) (lf 1531274456545656852) (lf 2040021)) (node (node (lf 720660063086346376) (lf 109963242962996) (lf 720660063086346376) (lf 720660063086346376)) (lf 12617998506) (lf 139103053766813) (lf 9482770506747171700960)) (node (node (lf 53330676293657) (lf 15301640259) (lf 53330676293657) (lf 53330676293657)) (lf 11806208975238779568176) (lf 1603340847951945764) (lf 3391797)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 8264866511433774596240) (lf 138551887888456) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 46734143692805) (lf 1908841)) (node (node (lf 385041) (lf 3539321) (lf 385041) (lf 385041)) (lf 102816082665643) (lf 100344827939109294114897932) (lf 9298240007368015970476)) (node (node (lf 7822122132367603810436) (lf 138548666662936) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12953460881) (lf 136904298930391) (lf 2039929)) (node (node (lf 85837127537679366701088780) (lf 117659958689846) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 68723839311917) (lf 105785658228184424664121374) (lf 3326217))) (node (node (node (lf 2483200005) (lf 3457357) (lf 2483200005) (lf 2483200005)) (node (lf 55528894275589) (lf 16913129596) (lf 55528894275589) (lf 55528894275589)) (lf 98530627489893313900199942) (lf 132506789404873)) (node (node (lf 3288473609) (lf 11543830572) (lf 3288473609) (lf 3288473609)) (lf 90673421238059478307602444) (lf 1712209) (lf 9372022478413690945710)) (node (node (lf 118207768879251) (lf 126454307012636) (lf 118207768879251) (lf 118207768879251)) (lf 12148056213) (lf 8265118743802991411352) (lf 1153060608667254972)) (node (node (lf 8117414155484147122316) (lf 123157785346106) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557138589) (lf 1585320401457348640) (lf 3277079))) (node (node (node (lf 1237127) (lf 3408225) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 138552827412566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 114912455614661) (lf 16040960235)) (node (node (lf 1204243) (lf 14362001415) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 123709085524113) (lf 141303419363537)) (node (node (lf 31338296188937) (lf 123156845821996) (lf 31338296188937) (lf 31338296188937)) (lf 66524816023607) (lf 68725987057749) (lf 141304358969537)) (node (node (lf 14966579355) (lf 131954281152576) (lf 14966579355) (lf 14966579355)) (lf 34638576148511) (lf 9445746397716005191888) (lf 3309861))) (node (node (node (lf 13490069641) (lf 3285391) (lf 13490069641) (lf 13490069641)) (node (lf 11879637129) (lf 139653412798566) (lf 11879637129) (lf 11879637129)) (lf 12175328519692063703106) (lf 68726792429613)) (node (node (lf 46730922074117) (lf 94568200896536) (lf 46730922074117) (lf 46730922074117)) (lf 62126769446957) (lf 6376054807) (lf 2072757)) (node (node (lf 972865490711117960) (lf 117659824472116) (lf 972865490711117960) (lf 972865490711117960)) (lf 12550750362) (lf 139103322218701) (lf 3187075)) (node (node (lf 106113677910173) (lf 16107044931) (lf 106113677910173) (lf 106113677910173)) (lf 11806208974138999439392) (lf 15906676933) (lf 3522869)))) (node (node (node (node (lf 1335431) (lf 3227975) (lf 1335431) (lf 1335431)) (node (lf 2617548835) (lf 14362001487) (lf 2617548835) (lf 2617548835)) (lf 55531042021381) (lf 66528037642343)) (node (node (lf 647199) (lf 3391869) (lf 647199) (lf 647199)) (lf 102816082649251) (lf 14832738501) (lf 69826572574823)) (node (node (lf 7822230220957885309060) (lf 100066027552796) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1482805) (lf 136903762043033) (lf 17249018073)) (node (node (lf 88521223397525) (lf 131953610063926) (lf 88521223397525) (lf 88521223397525)) (lf 68723570745373) (lf 140202833862875) (lf 3326221))) (node (node (node (lf 13221568645) (lf 3391829) (lf 13221568645) (lf 13221568645)) (node (lf 12148056227) (lf 123159530176596) (lf 12148056227) (lf 12148056227)) (lf 8486430125394151096454) (lf 15638257865)) (node (node (lf 5436219409) (lf 12214919222) (lf 5436219409) (lf 5436219409)) (lf 95119232770189) (lf 53331750363153) (lf 62129722499121)) (node (node (lf 100615985488019) (lf 139648446742556) (lf 100615985488019) (lf 100615985488019)) (lf 4228309015) (lf 6376087579) (lf 140754603065566)) (node (node (lf 2214846487) (lf 136351925076026) (lf 2214846487) (lf 2214846487)) (lf 103915996946589) (lf 123710025212121) (lf 3424537))) (node (node (node (lf 40133852209157) (lf 3539297) (lf 40133852209157) (lf 40133852209157)) (node (lf 10847144912193109417990) (lf 131956428636256) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 119311039013001) (lf 1941613)) (node (node (lf 10403094675) (lf 15301640199) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 8855378520966094717072) (lf 9445818464107210014928)) (node (node (lf 10330428896601853558792) (lf 136350985551916) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 66524279119897) (lf 68725987057693) (lf 141304224751857)) (node (node (lf 35736342749209) (lf 13423370312) (lf 35736342749209) (lf 35736342749209)) (lf 35738356260913) (lf 9445746397715736690848) (lf 3440941))) (node (node (node (lf 24740957888517) (lf 3441009) (lf 24740957888517) (lf 24740957888517)) (node (lf 127555161342116) (lf 138555109113976) (lf 127555161342116) (lf 127555161342116)) (lf 1925325) (lf 139104396091627)) (node (node (lf 46732801122309) (lf 105563317338136) (lf 46732801122309) (lf 46732801122309)) (lf 11879702701) (lf 119311441649815) (lf 1135043460841767092)) (node (node (lf 50031738724379) (lf 131953475846196) (lf 50031738724379) (lf 50031738724379)) (lf 35738222026781) (lf 121510330736797) (lf 3260675)) (node (node (lf 123708011454623) (lf 16912449603) (lf 123708011454623) (lf 123708011454623)) (lf 140750441906336) (lf 7449927751) (lf 3473723))))) (node (node (node (node (node (lf 548869) (lf 3326271) (lf 548869) (lf 548869)) (node (lf 123705863938193) (lf 116561655005256) (lf 123705863938193) (lf 123705863938193)) (lf 565315) (lf 131407143297191)) (node (node (lf 95117487743109) (lf 3342711) (lf 95117487743109) (lf 95117487743109)) (lf 1400875) (lf 1053962173398220994) (lf 132507057823917)) (node (node (lf 86321931657349) (lf 116558433779736) (lf 86321931657349) (lf 86321931657349)) (lf 132504104607919) (lf 118761685827734) (lf 1040487)) (node (node (lf 102814874558611) (lf 105565330604086) (lf 102814874558611) (lf 102814874558611)) (lf 33539064438813) (lf 9298154428528259072156) (lf 3416479))) (node (node (node (lf 1089541) (lf 3490121) (lf 1089541) (lf 1089541)) (node (lf 11476983971) (lf 15435874383) (lf 11476983971) (lf 11476983971)) (lf 117111478853765) (lf 66527500738633)) (node (node (lf 1433745) (lf 3539325) (lf 1433745) (lf 1433745)) (lf 26941055131661) (lf 647239) (lf 140203907735783)) (node (node (lf 30238650343447) (lf 109961632350236) (lf 30238650343447) (lf 30238650343447)) (lf 1387141674337476644) (lf 119311307448473) (lf 208915598770268)) (node (node (lf 121508719730843) (lf 12482797626) (lf 121508719730843) (lf 121508719730843)) (lf 103916399665325) (lf 140202699612319) (lf 3293455))) (node (node (node (lf 7231862348606289805445) (lf 3359063) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611185285) (lf 138552693194836) (lf 11611185285) (lf 11611185285)) (lf 57729796874309) (lf 16712081641)) (node (node (lf 10805715081) (lf 548871) (lf 10805715081) (lf 10805715081)) (lf 130304812884133) (lf 101553901350691461298487312) (lf 13577312605488242360368)) (node (node (lf 7895918115861830975622) (lf 11543273516) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12282282134) (lf 122060556427418) (lf 17114710238)) (node (node (lf 4228112407) (lf 12885549120) (lf 4228112407) (lf 4228112407)) (lf 35738356244535) (lf 141302345490641) (lf 3490077))) (node (node (node (lf 9731907717) (lf 3539301) (lf 9731907717) (lf 9731907717)) (node (lf 15503646887) (lf 131956697071716) (lf 15503646887) (lf 15503646887)) (lf 8560262142083443769480) (lf 68726792478765)) (node (node (lf 29138736029715) (lf 16643981319) (lf 29138736029715) (lf 29138736029715)) (lf 16040452263) (lf 186923151433748) (lf 9445818463007429755056)) (node (node (lf 88520954929289) (lf 105565196386356) (lf 88520954929289) (lf 88520954929289)) (lf 1414163272302936090) (lf 123709890977949) (lf 141303956250817)) (node (node (lf 53330676293661) (lf 14362894422) (lf 53330676293661) (lf 53330676293661)) (lf 35738221944865) (lf 57731139018789) (lf 3309873)))) (node (node (node (node (lf 548883) (lf 3473729) (lf 548883) (lf 548883)) (node (lf 123708011454617) (lf 126457259802696) (lf 123708011454617) (lf 123708011454617)) (lf 1613893) (lf 127558852591782)) (node (node (lf 112711552835717) (lf 3449251) (lf 112711552835717) (lf 112711552835717)) (lf 58827831877675) (lf 5436448781) (lf 130307497500845)) (node (node (lf 117108257235077) (lf 126454038577176) (lf 117108257235077) (lf 117108257235077)) (lf 106114751766673) (lf 136903762043093) (lf 843831)) (node (node (lf 981871590655615122) (lf 12214460470) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738221977629) (lf 53332690034719) (lf 3178761))) (node (node (node (lf 4630585349) (lf 3260747) (lf 4630585349) (lf 4630585349)) (node (lf 55528357404707) (lf 16643981391) (lf 55528357404707) (lf 55528357404707)) (lf 8412670172896167502018) (lf 128108608659657)) (node (node (lf 1187857) (lf 10469212167) (lf 1187857) (lf 1187857)) (lf 90673421238059478307651620) (lf 1695943) (lf 140203773452463)) (node (node (lf 84023517546408279781031942) (lf 117658213859356) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11363464596172608667668) (lf 136904298930329) (lf 1711436585126035516)) (node (node (lf 8117288054694580748428) (lf 13893058618) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100906021037) (lf 1843297) (lf 3162391))) (node (node (node (lf 319495) (lf 3277151) (lf 319495) (lf 319495)) (node (lf 15369281669) (lf 126458199326806) (lf 15369281669) (lf 15369281669)) (lf 12101532526851584983048) (lf 1925227)) (node (node (lf 14027071633) (lf 1105999) (lf 14027071633) (lf 14027071633)) (lf 8707709976289488486540) (lf 123709085556881) (lf 132507192107217)) (node (node (lf 18143619751945) (lf 13892943916) (lf 18143619751945) (lf 18143619751945)) (lf 31339772813337) (lf 53332555816989) (lf 141304359002305)) (node (node (lf 10805829783) (lf 123158187999296) (lf 10805829783) (lf 10805829783)) (lf 35738356211743) (lf 141302345474209) (lf 3424547))) (node (node (node (lf 13490004101) (lf 3359083) (lf 13490004101) (lf 13490004101)) (node (lf 11879637157) (lf 131956831289446) (lf 11879637157) (lf 11879637157)) (lf 876621) (lf 68727060930637)) (node (node (lf 29139004497941) (lf 17046683655) (lf 29139004497941) (lf 29139004497941)) (lf 62125695688749) (lf 14832803989) (lf 2039989)) (node (node (lf 972865490711134356) (lf 12080242740) (lf 972865490711134356) (lf 972865490711134356)) (lf 12617998490) (lf 123709890928845) (lf 9482770506746634698944)) (node (node (lf 53330676293649) (lf 15302418532) (lf 53330676293649) (lf 53330676293649)) (lf 11806208975238779568160) (lf 1603338648727093284) (lf 3424565)))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1335429) (lf 1335429)) (node (lf 8265006124671624773776) (lf 139651399532616) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 55530236715013) (lf 62129454243941)) (node (node (lf 647185) (lf 3187075) (lf 647185) (lf 647185)) (lf 102815948431523) (lf 14027432133) (lf 9298226494919463764140)) (node (node (lf 7822230220957885309074) (lf 139648178307096) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 16174817457) (lf 123709622509721) (lf 8121032761)) (node (node (lf 85837127663781805736280084) (lf 123157516910646) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723839311901) (lf 105785658228184424395685918) (lf 3178765))) (node (node (node (lf 4630814725) (lf 3178833) (lf 4630814725) (lf 4630814725)) (node (lf 10773132750418740527108) (lf 17046683727) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 98531217821735768159698950) (lf 16175145191)) (node (node (lf 5435957257) (lf 12080021511) (lf 5435957257) (lf 5435957257)) (lf 97318390292645) (lf 53331750395977) (lf 1974385)) (node (node (lf 100615985504407) (lf 131951865233436) (lf 100615985504407) (lf 100615985504407)) (lf 103366241058964) (lf 9150593986187708924056) (lf 2089087)) (node (node (lf 8117414157133615890572) (lf 125356808634426) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557073053) (lf 12986944728738600452128) (lf 3326231))) (node (node (node (lf 1368199) (lf 3440993) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 139652339056726) (lf 1368103) (lf 1368103)) (lf 128107132035271) (lf 15906726059)) (node (node (lf 1812127763) (lf 14362402902) (lf 1812127763) (lf 1812127763)) (lf 4228259887) (lf 132505178546321) (lf 141303419363505)) (node (node (lf 84626873552489231146975240) (lf 125355869110316) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 66524279136281) (lf 53332555767837) (lf 141304358904033)) (node (node (lf 14966579351) (lf 136352327729216) (lf 14966579351) (lf 14966579351)) (lf 96114251522628260181950494) (lf 8302034753247350751392) (lf 3309863))) (node (node (node (lf 13490135177) (lf 3309935) (lf 13490135177) (lf 13490135177)) (node (lf 15637815463) (lf 136355548954736) (lf 15637815463) (lf 15637815463)) (lf 1695949) (lf 59930162339885)) (node (node (lf 46732801155093) (lf 98966247473176) (lf 46732801155093) (lf 46732801155093)) (lf 62126769446929) (lf 1540282755446259734) (lf 1876181)) (node (node (lf 1269787) (lf 123157382692916) (lf 1269787) (lf 1269787)) (lf 1548349) (lf 123709890863261) (lf 3195139)) (node (node (lf 123705863954589) (lf 16107724912) (lf 123705863954589) (lf 123705863954589)) (lf 141300197630113) (lf 1062977070777794724) (lf 3359031)))) (node (node (node (node (lf 1335443) (lf 3342663) (lf 1335443) (lf 1335443)) (node (lf 2885984291) (lf 14362992726) (lf 2885984291) (lf 2885984291)) (lf 97926090784102505085681668) (lf 62129454243913)) (node (node (lf 647215) (lf 3416479) (lf 647215) (lf 647215)) (lf 129205167022243) (lf 15906480325) (lf 110621361578709332299202606)) (node (node (lf 1237015) (lf 102265050841116) (lf 1237015) (lf 1237015)) (lf 33538930286629) (lf 123709622493385) (lf 16712016089)) (node (node (lf 88521223397517) (lf 136351656640566) (lf 88521223397517) (lf 88521223397517)) (lf 95509714816837451367415836) (lf 140202833862871) (lf 3162383))) (node (node (node (lf 10000375941) (lf 3424597) (lf 10000375941) (lf 10000375941)) (node (lf 15369281699) (lf 125358553464916) (lf 15369281699) (lf 15369281699)) (lf 8486466157489704943750) (lf 132506789388489)) (node (node (lf 9731940489) (lf 12482723847) (lf 9731940489) (lf 9731940489)) (lf 130303739125925) (lf 62127843385361) (lf 62129454063665)) (node (node (lf 118208171532435) (lf 98967589650476) (lf 118208171532435) (lf 118208171532435)) (lf 11437260579666835849238) (lf 1558297154291458074) (lf 17181958382)) (node (node (lf 4228128799) (lf 138550948364346) (lf 4228128799) (lf 4228128799)) (lf 139100905971869) (lf 123710025212113) (lf 3490073))) (node (node (node (lf 40133852274697) (lf 3391845) (lf 40133852274697) (lf 40133852274697)) (node (lf 12282290339) (lf 136354475212896) (lf 12282290339) (lf 12282290339)) (lf 8560262142083443769540) (lf 62129722712165)) (node (node (lf 10403111059) (lf 15301927012) (lf 10403111059) (lf 10403111059)) (lf 11879702695) (lf 8855446076609906966672) (lf 9445818464107210014896)) (node (node (lf 10330428900450345598984) (lf 138550008840236) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 66524816023577) (lf 68725718556749) (lf 141304224751841)) (node (node (lf 53328528793625) (lf 1597519) (lf 53328528793625) (lf 53328528793625)) (lf 35738356260897) (lf 9445746396616225063072) (lf 3457325))) (node (node (node (lf 42334217805837) (lf 3457393) (lf 42334217805837) (lf 42334217805837)) (node (lf 1044931881714614408) (lf 139654620758136) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 1794255) (lf 132507057873069)) (node (node (lf 86321931657363) (lf 13087473688) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783085) (lf 122609976533143) (lf 1040505)) (node (node (lf 10404368998033204142098) (lf 136351522422836) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723839311931) (lf 139103053717661) (lf 3285391)) (node (node (lf 88521223381137) (lf 16913031292) (lf 88521223381137) (lf 88521223381137)) (lf 1153027620096835744) (lf 13208364209916567142438) (lf 3326269))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 155655) (lf 155655)) (node (lf 123708011454621) (lf 117661166649416) (lf 123708011454621) (lf 123708011454621)) (lf 581699) (lf 130857454854342)) (node (node (lf 95118293082253) (lf 3375481) (lf 95118293082253) (lf 95118293082253)) (lf 25841543503907) (lf 1679437) (lf 139104396091597)) (node (node (lf 99516339658901) (lf 117657945423896) (lf 99516339658901) (lf 99516339658901)) (lf 12953460909) (lf 122060220711062) (lf 1040471)) (node (node (lf 120407060603027) (lf 12214362166) (lf 120407060603027) (lf 120407060603027)) (lf 68723570860077) (lf 9298167940976408625308) (lf 3449251))) (node (node (node (lf 872488965) (lf 3162443) (lf 872488965) (lf 872488965)) (node (lf 93469629776035) (lf 15436734566) (lf 93469629776035) (lf 93469629776035)) (lf 125907571875973) (lf 66528037642313)) (node (node (lf 1433735) (lf 3359103) (lf 1433735) (lf 1433735)) (lf 26941055082509) (lf 778319) (lf 132507192058031)) (node (node (lf 47830836387863) (lf 10469629980) (lf 47830836387863) (lf 47830836387863)) (lf 1387141674337476628) (lf 136903762026649) (lf 208915598770236)) (node (node (lf 121508719763613) (lf 13087752250) (lf 121508719763613) (lf 121508719763613)) (lf 103916399665309) (lf 140202699579551) (lf 3326223))) (node (node (node (lf 1105927) (lf 3490139) (lf 1105927) (lf 1105927)) (node (lf 15369347237) (lf 139652204838996) (lf 15369347237) (lf 15369347237)) (lf 44535120437257) (lf 16175145161)) (node (node (lf 11879456905) (lf 1597447) (lf 11879456905) (lf 11879456905)) (lf 6936768500368374268044) (lf 123709085556937) (lf 13577312604388730732592)) (node (node (lf 7896026205551422750854) (lf 13087637548) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12282282134) (lf 1810525) (lf 141304359002361)) (node (node (lf 6375596055) (lf 13893107776) (lf 6375596055) (lf 6375596055)) (lf 35738356244527) (lf 141302345474265) (lf 3522845))) (node (node (node (lf 110510650499205) (lf 3359079) (lf 110510650499205) (lf 110510650499205)) (node (lf 127005875298467) (lf 136354743648356) (lf 127005875298467) (lf 127005875298467)) (lf 8560262142083443753096) (lf 68727060930661)) (node (node (lf 46730922074131) (lf 16644104312) (lf 46730922074131) (lf 46730922074131)) (lf 1071953480082866342) (lf 186922681532436) (lf 2072825)) (node (node (lf 119307817394327) (lf 12080144436) (lf 119307817394327) (lf 119307817394327)) (lf 1414164371814563866) (lf 139103053766869) (lf 141303956119745)) (node (node (lf 35736342700049) (lf 15033172035) (lf 35736342700049) (lf 35736342700049)) (lf 35737953509409) (lf 59930162274341) (lf 3326257)))) (node (node (node (node (lf 9518817198302440767492) (lf 3506497) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123708011454609) (lf 131954818023496) (lf 123708011454609) (lf 123708011454609)) (lf 55530505183301) (lf 1071984270166769830)) (node (node (lf 112711552966797) (lf 3473785) (lf 112711552966797) (lf 112711552966797)) (lf 10994736874783114616866) (lf 5167947789) (lf 139104127393965)) (node (node (lf 99516339626117) (lf 131951596797976) (lf 99516339626117) (lf 99516339626117)) (lf 132504104607917) (lf 119311441764505) (lf 712759)) (node (node (lf 981886983952621714) (lf 13893025846) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723839311925) (lf 69825498701911) (lf 3211529))) (node (node (node (lf 2483134469) (lf 3293515) (lf 2483134469) (lf 2483134469)) (node (lf 55528894275619) (lf 16644694136) (lf 55528894275619) (lf 55528894275619)) (lf 8412670172895966150788) (lf 15638257893)) (node (node (lf 1140957193) (lf 10470088732) (lf 1140957193) (lf 1140957193)) (lf 90673421238059478307651596) (lf 1827023) (lf 8855513644349823500462)) (node (node (lf 87421443301523) (lf 123155772080156) (lf 87421443301523) (lf 87421443301523)) (lf 12685058213) (lf 136903761928345) (lf 17249050861)) (node (node (lf 8117414157133615939732) (lf 116560715481146) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021021) (lf 1585320401457348688) (lf 3211543))) (node (node (node (lf 581639) (lf 3318163) (lf 581639) (lf 581639)) (node (lf 99517413499013) (lf 131955757547606) (lf 99517413499013) (lf 99517413499013)) (lf 12101532530700077023240) (lf 7315742763)) (node (node (lf 14027202705) (lf 14227767303) (lf 14027202705) (lf 14027202705)) (lf 8707709974640019669132) (lf 132505178579089) (lf 141303419363561)) (node (node (lf 31338296188949) (lf 116559775957036) (lf 31338296188949) (lf 31338296188949)) (lf 66524279136309) (lf 68725718605909) (lf 141304358969585)) (node (node (lf 14966595743) (lf 125357211287616) (lf 14966595743) (lf 14966595743)) (lf 69823350956087) (lf 123709622460577) (lf 3457315))) (node (node (node (lf 10268844169) (lf 3457387) (lf 10268844169) (lf 10268844169)) (node (lf 11208532105) (lf 136354877866086) (lf 11208532105) (lf 11208532105)) (lf 745551) (lf 68727060930605)) (node (node (lf 46731190542357) (lf 17046757502) (lf 46731190542357) (lf 46731190542357)) (lf 62126769446959) (lf 990910679573102740) (lf 2072805)) (node (node (lf 972861642219094152) (lf 13893009460) (lf 972861642219094152) (lf 972861642219094152)) (lf 103366643761306) (lf 139103322218709) (lf 9482761497348356702400)) (node (node (lf 87045020344130017658339344) (lf 15435874371) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 11806208975238779502624) (lf 1603340847750348836) (lf 3473717)))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624741008) (lf 14227767375) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 55531042086981) (lf 66527500755045)) (node (node (lf 253959) (lf 3219847) (lf 253959) (lf 253959)) (lf 129204227498147) (lf 14832771277) (lf 1957999)) (node (node (lf 7822230218758660702340) (lf 94568469331996) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16174686353) (lf 136903762043081) (lf 206716307046456)) (node (node (lf 85837127663781805736280076) (lf 125356540198966) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68723570810925) (lf 105785658223678075989245982) (lf 3195149))) (node (node (node (lf 10000343173) (lf 3211601) (lf 10000343173) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 17047347326) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 127008023060679) (lf 136904835915977)) (node (node (lf 3288604689) (lf 12080701492) (lf 3288604689) (lf 3288604689)) (lf 97318390292621) (lf 62128917192781) (lf 62129856716849)) (node (node (lf 118208171548823) (lf 136349911810076) (lf 118208171548823) (lf 118208171548823)) (lf 1499191) (lf 1794139) (lf 1720444884026638398)) (node (node (lf 1302559) (lf 126456320278586) (lf 1302559) (lf 1302559)) (lf 139101174472877) (lf 1585320401457250336) (lf 3375385))) (node (node (node (lf 1630343) (lf 3490145) (lf 1630343) (lf 1630343)) (node (lf 56628540137507) (lf 125359358771296) (lf 56628540137507) (lf 56628540137507)) (lf 128107668906183) (lf 16040943787)) (node (node (lf 1234000593027235859) (lf 15033171975) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 7449485359) (lf 132506252353681) (lf 141303419314353)) (node (node (lf 10330320810210796666888) (lf 126455380754476) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 35737953542169) (lf 68725987057741) (lf 141304358904001)) (node (node (lf 999887088878043286) (lf 138551351017536) (lf 999887088878043286) (lf 999887088878043286)) (lf 1581121) (lf 9445746397716005191840) (lf 3326247))) (node (node (node (lf 7379382255801213173892) (lf 3342703) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879620745) (lf 138554572243056) (lf 11879620745) (lf 11879620745)) (lf 1679555) (lf 68726792233005)) (node (node (lf 46731190509573) (lf 100065759117336) (lf 46731190509573) (lf 46731190509573)) (lf 11215908654132681342992) (lf 122610110881991) (lf 1876149)) (node (node (lf 32437673631771) (lf 125356405981236) (lf 32437673631771) (lf 32437673631771)) (lf 35738222026805) (lf 139103322218653) (lf 3227907)) (node (node (lf 106113677910169) (lf 16643981379) (lf 106113677910169) (lf 106113677910169)) (lf 106115489988768) (lf 1892455) (lf 3359035)))) (node (node (node (node (lf 1597587) (lf 3408201) (lf 1597587) (lf 1597587)) (node (lf 1306066984232058915) (lf 15033172047) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 97926681079912863791333380) (lf 66527500755017)) (node (node (lf 9961593105864873607174) (lf 3441021) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053937981860438178) (lf 15906611405) (lf 110621361574202983892762670)) (node (node (lf 17044108140563) (lf 105563585773596) (lf 17044108140563) (lf 17044108140563)) (lf 33538930286613) (lf 136904298930389) (lf 141303956185305)) (node (node (lf 121506840682651) (lf 138550679928886) (lf 121506840682651) (lf 121506840682651)) (lf 106115557187765) (lf 123710025162911) (lf 3211535))) (node (node (node (lf 11074183301) (lf 3473749) (lf 11074183301) (lf 11074183301)) (node (lf 99517413499043) (lf 126458065109076) (lf 99517413499043) (lf 99517413499043)) (lf 1646665) (lf 16175145189)) (node (node (lf 10805715085) (lf 12483354682) (lf 10805715085) (lf 10805715085)) (lf 130303739125901) (lf 62128917192721) (lf 13577312605488510992464)) (node (node (lf 118209782145171) (lf 100067101294636) (lf 118209782145171) (lf 118209782145171)) (lf 12282282134) (lf 14967087323) (lf 17181958366)) (node (node (lf 2080595991) (lf 139650460008506) (lf 2080595991) (lf 2080595991)) (lf 139100905906333) (lf 141302345490653) (lf 3522841))) (node (node (node (lf 9739988966106397196292) (lf 3424613) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503515811) (lf 138553498501216) (lf 15503515811) (lf 15503515811)) (lf 7969930299079227113608) (lf 68727060930667)) (node (node (lf 84672462880915) (lf 15435874311) (lf 84672462880915) (lf 84672462880915)) (lf 16040468655) (lf 1744981) (lf 8892402629997261095088)) (node (node (lf 10330428900450345582600) (lf 139649520484396) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1531963) (lf 68725718556701) (lf 141304224751809)) (node (node (lf 53330676293663) (lf 14227767363) (lf 53330676293663) (lf 53330676293663)) (lf 35738356228129) (lf 1876069) (lf 3522861))) (node (node (node (lf 9887797112474236461060) (lf 3482023) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 127554490237064) (lf 139654889193596) (lf 127554490237064) (lf 127554490237064)) (lf 1794243) (lf 130307900350637)) (node (node (lf 99516071190675) (lf 109961363914776) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849709) (lf 122060287959238) (lf 991335)) (node (node (lf 87421711769747) (lf 138550545711156) (lf 87421711769747) (lf 87421711769747)) (lf 33539064504365) (lf 139103053652125) (lf 3293443)) (node (node (lf 106113677893785) (lf 17046683715) (lf 106113677893785) (lf 106113677893785)) (lf 140750441808032) (lf 131407277777095) (lf 3211583))))))
set_option maxRecDepth 524288 in
private def p2383842 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d8e392886196c62182612c855181d308e5a987bc8f7f199c39347bb911a1eea3c5c78b0f7d3086179835d1569307e1ab89d88f3f1e7c04f4c1d86ba306e1798c1098332ac419542cf811e0b3a60bc4c3013e20d444a879c982b1a3c5f44c1384ca0d02608c1e5156b2ad438b475d8eba2982607c4b90b7130365ad84e6981704fc1a24c098c261c5a603c703134120ae415847296772cec5fb4af795ee20ea602c1390a09300e20886230be130060f5815897ff06cc5f3c0dd17cd2ff607c8bf897f710442734bf98aaa2fde20884ea97eb1bfc5394bf384520ca25f8c08f03692fbe07a84e697db04e41a14beb82ca09e25efc25d068120b65ef87168efb11cc3be882c97d3023c16842a185c208941504be783a2063a5f2c71702b222445f1c8590f791e1e3f68787113e1caa574c3ad05320b3a0fcc1f915d12f8609c83448c5b10dc316860c97bf2a7c1934bdd876a0fe242ec85d0bd52f6e1ff85a106092f660f58b150e4d0cb607a832c908b22a44224bd7872e0c925eac20906260ffa5e9c09f07aa1e8c439880297a32a8c3934bcf839e094606580aa8483094412080228b33166427f4bc9826a02aa1e7c3cf07d52bd63938af50fed0c0e18180aa924b24945e48934924b1c5c309861b0c4e24cc49287010e0624b448d8bcb886e2c025e4c71717922f2c4924bcd80d610942314bcb8c261bf437f87010e0624ec499892d12361a9421b82650c1d2f2638b86130c3e24cc37e87031276246c5e3c6a5178b09943044bc3881a139a182c319060a02aa413c0cb05be02aa3b9c773104e11ca5e0c2f5097e1b1a5dfc43d0c7610e25dec36d0a861d125ddc38306562b3c3934bb9911a227a5dbc0f5064d2ed638b86250dfa29aa5d9c08717412ec62f68ab1064906760ff8943033a268a3c4c5530f112ebe17282df05012eb61e2872915760fba3c4c78906552eae44f8ba9911a20f23c4c7f10f12210427445d1839a17425d3c30717092e960298131026a008c055825d04720bec13c4ba38b3e02aa5d0cb9d173f2b840554b9d85260daa5c5c29317152e6e0c280de905320a42394b99878a0d8a5cbc3a506d91f163c487c4972b0de44de4b9394be0e4c4a9478587e620243c2883b09cd2e460c081d6833b07c41b680ab05f60a4c0ce4b8f8e962e362ce873e8f6b08e4113419d830a06743da4b8b830202aa5c2c23904f11ed65c280228f071ed4239878310612e2617d80aa970f1bcc53d4b8584720b1a5c1c64916e92e061c5837712812dfe140822105052df62a985b896f72bc42734b79871e244a5bbc38b071e25725bac52f0e412dce578832a8f8722743e14b7184862dbe185828296db099413f4b0d8d4a1cf23f5cb0d0fd52dae21b8504956b2ad41f94b0d8f0a2c325b4c6730e4d2d9e12e802296cb0b7413f45d18ba208525a8c2b316a21c9a5b1c87f11412d860118b5f8812102c2314b5d956217b25adc86110fe20fa5acc261067d2d5e0118b5584ba0cfa5a9c85911451f1e3c587c696a322843eec87f0fb92a86550885c969f0c040554b4d90f22d2e44e885c96930a0c140822104a52d1e3c288530b712d162328463092a10ba5a1c5b90f0e21525a0c3990ab6066259fc3950e592cf655a83f08f8310dc30647af8f5e225c3e04b3b8b722c3e587883a96730c1c1218278966f2cdc183830b13a52cde4a1831512b12cd654e8808966715542754b31955a22224f0c9e100452c5e58b896a965f14bc2928a429527234450c80aa93b7276c4658a928fb70acc2f787db165b223442f4b2b934e22fc0114b298a5608340b84b278f0e20f42754b258de61be45224b2392ca25fc3af897c964328ec523875114852c7e297851914a11eb644a87ac963b074c0c64b1b813e11cc3cf889710512c660ea873e962f092c5054b1595760fca42bc85910ad2c4e2d98b1191362c3e44e8852961b20241f94b0b957221e2584c13106852c1e2aa81e50b65229e45488a6960b22344454b038c5e1822580c2650c192bfe2ba856509092bf63c587f295f7056c57cc7eb15ef22743dc4af591522262579c729113e1e1c3f6883d064a17942714af195921fc2577c55f0e512bb6114828295d7262c3868a0c95d3082c0554ae78abe1392572c05902b92b8e04f80610f3a22543c64ae183020db256fc08705a12b7640e87a7813e1e0c3d34adb8ab616ca56cc39704620c9256bc22504d52b560fd820f01552b4e3858a0695a3146c5034acf954e227a566c72b1597228c2728ac98f122102563c6450dc92b1616882cd04460a82561c1eb157d2b0655d83ec957f0fb455ec7291577202455cc89d11352ade26b85d890cf22a443347f591521fd255ac88b111a202a559c199032a01ec0bc81770ef3003c04f8775112e1e7a3bbc00f0ef21dda558c7ef155f21fc43048118f162042556c89d10752aae00784730eee220c4154aa989061612553c7870fd92a9626b83170dc51e0600787830f012a8e44d8aa1913a222254fc889153b22743f54a9b86161b7254cc09f05f21e7444a87e083eb08140fa80aa952f1aa439e4a958c2e09945064a93847609240114a918c6a09941404a8f935226d44d78a8d8822138a240c48100452a2e52c861b14b52a265448a630c362992544c6210c2e29b2543c9970c42266a542c2f307d52a0e1a5835312f92a061a5835111e9) (ReplayFast.packedGroup 6 0x2612370c7170e020d3c4e586ff130a1a4e09c8ca313a10b7e39184df05461a4c65b854719420e5c16f890f0cde1cb444f888d107a217c3708a8b069e23dc655890b177218bc37f890c995718842f54bb99156138c20685f5047a09340118343027e1c0448346e1913e223441e822904621c5448586130bea161e20684e285bf1c8c26f82a30d26151c2c181ff0b0e08a43708bb9195617d424d8581090611f429f874518261abc16f82e504f532ae1cb86130e2a312c396866f13720e8c1a0827507ed2ee61cb8bb90c261c543944bb98dc208a41cb85f5081a1c0c6604b5390822d4c396488b9772222a370c23104520e5c3c4872d0e2a1b843818a868e2b227c446883d11362274444871706421392370ca650c262a243138265141601d413f45878dc2137c38a858690bb0c4c05547898ce619bc53245878f12151c1cb87130e021bfc39488a510261fcc19580e10b0d1e262a3839715160d3c4cd8a87132e19bc3c3872d10ba0cac44f889d01c2223443c885f195d1c562a383970dc22a2c1a7872309be160c65b8cab1176266c337872d1136227c44e888d10f2217c3c4823d049a008c07e8715195f32e42fb87130e0232ba655c6e10f121c8c26f8cb706860d040298131044232aa65bc47708fe16023c4c547072e2a2c1a7872309be0a8c349878908ea11e423d849b0bea32dc65d8343027204d42d447898a8e0e5c545834f0e46137c2c181ff05461a4c2c0848308fe11f429f8cb7081a1e24070840d0e26137c660834306821d140298139026204d417280ab0d5e099c0118063084e14c40b94cc1933619bc3968cbf913e32f6446883d09c532de2fa8cb7197718bc65cc6ff133132de1a0874505ca18043574693893e1a4c65ac4830b01161e391858303fe06941a38139182629321a3cb59068e05ac02a826500de289c05541a583fe04d41a3858702d609cc0d283f6995f1c8c2c181ff1312263c45d899b1332264c33785eb132e18bc6578cb1015604dc2c3816b034a01d41fb898b05d232ce25c86c69963098c3568608995f0c4c037816b05062dfc0998cab849a008a545cc9106491b8665089cd1516242231ec0ab0d521b74370863d092e1362545ca8b144223646558cad8e0626522c3c1d702da05ac2d380750a61160e2c384790b0532ae5ea8ca986820984055813506852a2e3ab8a8b069e265438086ff1492329452c4a8b8a8e0e5c52d866f0e5a226c44e88891515329e132862c95171c5c3808703151629244ca8ca58272328e132834499430e5c07a8c9d86b60c9c2a380f518d9325e1938c918fda2ee65dc8728991b04742c485029913195c14f4c878472097c14a8226990b098c353860891830c5c0398280902b0e0c19541ef810e07ba3e4cba1176607be0fe81b4833b27344e98c89033a07bc6434771912a1dc4007458f910620520f7c6eb1392154c25c84b30cce320437589c90dda25942a98c3b09c61034648419d990e1bac37689c912ca27342a989d31912199c64289c511820674646889d10a621e42d785b90d7e1b1c2c882d7016e027c3ce88950f921f840f78c3b10822164451872d072e0bda0f7c0f501f207ba0cec7230bbe137c18d86fb0b1e1c6c38c866709e2185431189d11386067464b88fb069a304c4c24c978636154c46189c700ea0a0c140822904ca098c64e891f192e268c6258bbb1136038444e817310a6327e0ec85b8993b0e6407c872d19372b3c1954c97992e02ac0fe817102e603640a34c97830207c41b68173075604145a4419d8aa6230c4e389c1193223ec03a828316fe2bcc1ba8399072e0e0c48f8943048a008c07e817303fa0672645c12902b5163e39185df09be0c6c37d85530cce163c31189c31706325c47d458f8aa6199c646889d10a621e42d786bf0d2e163a642cc851913273c3748c868b1f16242c7873b13b132164e689d3191632146444c9588be2efc2334c8592ca321420686670bbe1c8c46189c709be10442a986fb13863254309861513a2326447d852f191e01d40678c811876038407c8173123e07c4055882705ba182264cc553192f03d46494c958aa6199c1748c8d113a21e436384b31922324e6408c3a9923270c07a8c8f11f51e464418790991f14bc324807508cd32362a9889b0e49322e3768c86990b3214644c9c90dd6321e38089d4990b199c2a98c8389c63206420885918ff228c3924c7d85f60c245cf4c7b8d4a181a63cca730e1a268263bca550e1e268262dc35718b52d1e5a3889a98eb0c1c1fc4c738a26140a638c6e714fd31be1938c6d95e21392635c6e914d531a639086e70ed9319e322875b0e4131962ad872898c70e3c4ec4831906211ca630c6f714d5317e376898098bb1bac5234c5b81ea2be262cc89d10b92be60af8af9064d315e1bb832698ab07341a14c538ae214742774bd18c42199c5e8871698a309841a04c4f8aa630ec626cbab0e51312e1c1872898930df43934b4389721c5c5a1888a988f0ecc19a4bf386b603d40af47bd86b609845ac811d02b21ef45f288590c261fc45f9827a988b21842f54c438822139c620cb5b0bd130fe2978649187b01d423146998d322aaa61dc55309c930e632185290e4130de21b8606986b0494090877898670e0c1934c31882217a2617c4b908a130b63938c2b96161b1a614c30d05fa02aa613c8610bd1)) (q (ReplayFast.packedGroup 6 0xeac0d88b8b058d069e31689c28347069c16f81a3035223ca0d2c06902e1068e0d381a305be250c0d2891701f20e642a38ce48353069c0d182df128606a44a1894d11660c4c65441a9834a1c8c26f85830352069448b80f90732151c26f8723068e3394479434799420ffa0d2c1a50a8e0d1c479835b01ea325c1c18941129a22cc5cf43478b8e06941fa894d1166251c18983010b8202ac07e8105026a2d5a0d2c547129a22cc0d288f301ea0d6c64b837507ee076410181f30f7a02aa0d2c5c7034a06a63ac8cd0834b171c39184df19420fdc0d488b3128e1c4c2e4876b0dfe2d9c0d28957068e05cc1328139050218ec29845c98eae33422e3c94d0b8e23cc07a835b0b921734189830107f607cc67645cd8b8e23cc07a835b07f217262a38375192d171e26f872319420ffc1fd81a91166253439184df194217061898301015604d40b58273067d0b7e0d18683193a0c1c16f458582820d0a23ec34104c22b5216fc6fd05be1c8c26f85830a8e16141d0847d0eb20ffc2e0873e8b0b0fdc2e683f888fb24544df835b134d0b7e39184df08fa0b7c2c1854719420fdc1ff83a10b92171c2c283ff0ed21d641fb83750636137c30d86fd0636137c3f98a010e2a01d4594817302722e940208c948c3701bc30d817102e6021409881188fe70064029801100a204640b54715914a204c3f98a791276285407c86270e2a0caa679c59d0e8933c6122827899cb0d6c64b4cc395961ca264ec683123e03e41cc8c9d11f61a4c0d1468399861a0c1838ce499df04e42804ced99be02aa672c3b5040e0fda653c3ab19d1226e625889b113a22241c18bd10e2e1bfc38089cf0c4e27444e58ca7138533163aa873c95472a8c3924cc38d060c1c0d18cdf0d060ed439184df1986068c1fb820303e6331266fc05300aa0cfa669c0f5199f31b419446838d06068a59bcc1313a12bfe0558af3826a0d1241ec10500d205aa41dc3ab17411a16625889f111a20f444d889d11120e0c54587170452184c57984e3139e103434285f48347069c0d18cce8bcb0e641c1891c861b06341b642fd810e2b120d1c83b061a151c26f831b0bca334c3a08703131622ec4c788f701ea325c1ba83990706246c4c182fd0345179641d830d0a8e137c391874119421c0c4c58aff13060e0c62588a5113e204c44687f3107a337c48d80f9065613ac11487150bca10343098627166e265a66fccdf076a0c1c2004cdf8eb2301a57fc72309be3284550c3a119a9068e4c7898915fe0a640d18cdf058e196c33e867f0452266c54389970e2e2a846014cdf95fe0a6416681a38756068a41dc1a7199e1c8c26f85830e820ed441d8cd3060e337a41dc7030dfe26644ca830d1316301c3a081a70a8e1c8c41d8c3b01ea339447b4b378bea1a144cd483b9076210444e88591112228c38b87250c26189c32d899b166e33ae3ab86a50db9339626f858319420ed466ac30707ed0dbe34b86be861b1d046728cd485fb0c3417e83b5040e02ac0c0836f05320adc57f81ab003e005c08b4ce985320daa673c6ab0e79339665b8bc7180d338e1cc8ce181f2325a66dc4af0956176a4d3cc4b1136229444e881311121fcc49280f9186516162a38c4b134e0e64394447d88ea11f42c24cd5834e1d0466d8ce1199e334c39184df0b06151c1da870311ee03d464b84e5070620ec4208983113a216444488a30fe21c5c39283290c262a1c32d82290bea126c66a858099c3069c6708cce973f0c4c1d18301173d33863a083070e821c8c26f8583076a337e65083f68f4721cc3d14cdd8cb60b4266dc6470dfa1c0c37f8cb71342266421b8c7a99b30b4432d8724980f1bf46034cd7893e160266ac54106d9330e23a847d0b0116ee2dd8cc299a70d3c1ad88f6885f10242174cd18dfa257a667c703127d269e4d38aff1239333621b84fe8347068c1b84ccb8266140a664c40d0bc2273c663c2470be9331662880aa99871b8c372849f0ca61212650c1ff041a160a0d3c1a719422fd438086fd0e06245452a8ca513412fd637e8bf4998301d40b84cbb8936125c22e4bc78eb22e32554c59d09fd172e38189988b771024205845c834f069c65085cb155216ec47d88ab12061cfc2e085a107fe16f61898b4e8b7732ec1068bd507fe0c0439f85bd0b762f1a65dc7011973272c28a8bb98b3a04e42814b6780d20d0c1a0813116cd2aa63ac88fb0d271c0437f86931395172e0d385cb0eb21d022e5cbb9034e3284554863d0e82172c65bc7010e06264a657c0e1064d172e5ea84970b9612ac1ff84db060201d45948053026e02aa554cca10c7a069c3a0820d15520c4c1808bc70b761cfa5e3c5db095e1684055805300a205c25dcc1a719421d543a083150c7a2aa610683fe8c3701bc06842df88f62aa20d3cca105be069c30d885f8d061d0638189848d07304c37f89d08c371c8c26f861b0d051b8625884ab0dc51a0e3ab831507fd18f638188f68c371d5c2c1820303e607fc4558903062a02ac31e86a90d06160429f8740834f0b7c2a3872309be160c30d8757062a0ffc0d383f88c370e5c4e782310ce62a2c396834f113e2614446885f0bd6184c30b8bc713a10b7e65083970a8e0b7c47d89d30cde1cb444f888d10be186c4e782311955186e1cb866f0e5a226c44e88890dc2186c31389d113861c0438189cb194e) (ReplayFast.packedGroup 6 0x3bc2aa84e49687181c30682e50bc92b7e20885ec95bb1e04559c5490aa220c24a3c017128d280625986c693fb1a2439948c9802e232206bc12101ad27e64a689590d0e262600b898893eb1d7c3a389d893e3008400f801710d127b6010801f002e21b24f4c10f020621ca4f2c66b1805278608781b493bb12dc58d49c18b1210c4280418f836a06c4081818e9313007c010882892d310dc22f49478042007c59549238042007c42348fd8b121cfa46ac5490b2d2326010801f10e5231e37386ed12fd22ce2528add086922be17986c691531aac303489d85de197c58d489787562b7a44ac7a710a1196635586588807100c4038778911b0c2417d8cec910b33a400f47d180ca03423b8ca19052a0a6400b801f10b108de3b887770fa220ac33882368047238c011488391b2220a43fc8eb10fd21f6455887c90e7239c439486f917621ba436c8c310d921a645b886890b323444f0484f91aa2162424c8e1109d211e457884890672374423482f91de20ca414c8b3105d1fce25687f2900f233441446af808e201a205c0570815100e4648402890b0154357443d895a10f221cc4ad08710d3e256834e886b129421a4433894a10ca21ac407086910ce2038432804300842424017802e121200fc01f0909008e4fa8022910727a4011487f93fa008a43ec8fd004521ce4fc802290df2624011486d9382008a434c969004521664f28022909f27c401148499246008a423c9ed004520ce5008022905f251c011482993ba008a403c8c7004511fe23f80228817102c01144038806008a23bc477004510262048022900b201c40247fd900e1ff23f3c8070fcd1f6640387d88faf201c3eb479b900e1e6a3c9c8070f2511ce4278472813f213c04f400f909e003a3bdc8730ef5209644188688f63220c3d8481b9106206a411c89710510b2644b82c88f2f225c3cb479d912a1e72409c89510911f7e40987de8f5322343d44821911a20823d0c89d0f4114f642c853c8f9f216441247ab90fe1eaa249c87f09251e9643f87a48f9b21fc43e47cb90fe208a328c8a90ca1087e454821e81af22a406b4711910a1c42328c86d0ca11eae43786508a7b211c29e44939066124a239c82f08e5087e3e5821e8f531f3410f47a58f9e087a06bc7a901ad1e863d580d6813f1e9404f479d8f3a027a3bfc7a1013d003e3bf800e8ef71dec0074385870a2aca3e4c3ab0f9116ee37085ba9653012c61a4ae986fa2eb2571c62716852b5e1c88c1c952b0eac5d949a796be2d12460c04915c5226e32388c0908318bc663483d8a4a2f32413c68115d11fde30b85ea8fe7102c5df45d1819a174234ec4a90d3909663128a94809b013412c425b809a096a261c4a30985107e202841e8d3f12a434f4597894e165a2c9c4a70b251076202841c80c30124030405f8092017a21ac04f086910ce02784328983128c26044c5894613122cac4a70b2904b6025812c8257012c09547ed8c6a32123dec76318711ace25888268d6312bc5e7407780a201da26dc4ab09b5136625584d889bb12ac26e414580a605120a3c053028d050e02981428d5f0b8456b468589621aba135c05504d516ae25785aa885b102421645e589621ac22d4c4af0b5110f6205843c8873102c21c443b89621aca1a7c40b08750aee1718c88822f045c15d8685069d134e26980aa8b931d5c1ff434f8bca0d3c2af80f919850d3e2e4834f0f47246c3bac6ff182624ca3b5c7590e2b16742eb45c98bca172448e89a70dfa154c49d892f0d271d641ff4685822e0e841fb461b886e30f22e6c7a3013d0da634b8744868f098c17342c98eea003a161c0f50aa60e0c63742c180ca09e215fc06f174d0aee08b83b507ed0ade2c48744848322a43fb41a38aa6333a08bc1170e82230c4e381a30196090448f8685195223ea120c1170346032c46189c704820d6c1a388fa8483068c08b88c3138e09044d185cd139a0bec0fa4241819620ea0d1c1170e82230c4e381a3123e1a1447d83091951068e08b87411186271c4e081a306b623ec17d8309015604d441e8b5500460cfc07e827302d5068e15b89a30706045c3a088c31382068c2e689cd0c3623ec07a882d064e184c3f687f1111a216444f88410e4e139c32d840d0bc2273c2fa82c3058209040d880db03690ade4e381a30756230c08b82b7036206041848b88822f045c2e088fb06b6230c4e38685123e0aec4d185cd139a1bf438086ff03ea27644e589d10b3a1ab43a242bb8b8223ec342891f022e230c4e383ab0576154c4e6820517410aee2e088fb0d0a247c65383ab022e0d6c46189c71382334c11482c9057e0b1c14a836d031206140cd84850046127402280c51741045e2e088fb06b603d446189c71382068c26f831b0d0a247c08b89a3070630cc41687ed0fe2184c4468859113e21043938bef0cb633220d4c13f0685045e1d58ca70352045c04782bb090a06241b441a985920afc0d4468586b603d4341c3990abe325a08bc1b5036200fc0c281168c371bf43808cb913b117363a085530d0a226c4e945c98abe33822e3c55f19c517063498740857f0eac15f41a9875606a40da81b1058e06240c28655022e121401b849901a10b261d582c905a20a5404580230b0706141b6434783e22e2215bc3ab056e0daa17fc31105fe02aa16fc29506d50afe15f836a8353))) (q (q (ReplayFast.packedGroup 6 0xffc1fc80c5019a1b9416282829b970c3c1a183ff06820fe40e683b50156084c17285cf0dc537266b286e7137a0dd46cb83971346250418783f897b71cfc2e18bda9b8f1cfc6e2c4f906851a9e37389bd0aa61a9c4d94da19aca1c843228da113721b9c4de8d650dd226d43338d970e42184c3248ac3135136a655489b09b43359437489b50e42184c37389bd134636844d88dc7137e2e341a089b31b8a26e4324827513520ffc0ec8da89b8f35943908da78c72369a6b9cc311ae537166b28dbd8c8a1c826d3c705136d36866b28d770e41363e38589b69acb1b9c4de86eb135e363c4d187671366154c37489b50eca26e43338dbd113e2ea437689630e36138c6b28a8e9b1f1b9c4de8d970dd626bc6d089b90ec626cc2a9874f0e52227c5d486e9136a1bb44b1871b1b1e26a46b284e29b1f26cc2a98729113e2ea445f843f1b4e2fdc07a88f90272363c6024da18dce26f46cb86e9136a1bac4d786671b4226a43118ac39586227c3934ac388222b0a6d0c6e7137a1ba44da86671b42365444f8b2d0dce26f437489b50cce1bb44b186eb135e1c6c60989b70c2a17a46b2c40d113e2ea437389bd0aa6139407a88f900ea323c2598d649b4326cc3a88da1137d370e33387271b8322946dfcafd176d36f63738725137936ee32f87269b7322743934db781ea30ea589cb130e512c4658887289b6b00dc01f827e9b6700ec021827e95b7078c56d4db18cce36626d7c6390c1d36b64048ab90e5934ce69984509a63199c20886231a6a05446984dab8cce188c6164da98cce12e46188b7d10ae218a6d3c9b11b4b1c1c4df4da38e4a2c442d74da18e0a367e60989b69b3b18e41a74d9b8cce26d26ccc6e913692186430872c9b2f1bb46b64d958dd61bb44d78d6d1a83154c39646a78a8e14a42688d410ba6073c353891d0abe364e37589ae8d4f26b445f81f50d4e0c0c37146a78d4e1aa44db8705137d364661483f89b1f0d14132834e961f15545a28b0f0b65363621e8517069d362e3ce879500fd362625c85b69b0f2c3c2714c858cba32126c2cb4d0bd1360e2188d8180b2113a4eec4bf13b935fe2088bee966b079407c83f3166a0c9a08dcaad09c9045608a801302352d3e6be83fb03e62d3c1fc4d7d84060c4c2004d778e1635da6bdc5e91af32d6c2714d778c7226da6bac1e109ca2bde57b81589ae719244d44b578aaa12e40f28b569ae3078c0ac4b578b722d5c3634d6f879a077c1f64d6d871e0df44b14d6b81ea0d346b4cc3b1acf2bc41934d658aa6227c4518ba910ae30ec2dc80e103b205ca62dc1eb18b5358e077855f1596349a6b0cb35176d357e4d186ed1a3d3576172873c9ab30b846ac403581e2354c0af87b9153a2ab4194803517dd354e015802d1aa5356e2c182df10fd3566112829e86070c5c1814d4f91d6353c324863914e20d3c3858a531aae1c1453f447d88fa0ffa6abc5131551355654e8bb69aa72dec1944d51879a1e7a558c1950332070404087970f3d0cb62f68ab1065932365f1885702b232342d94d4f81de297c0f185550c8a19243208a7714262cec5344bc989a2119a269c5d70bba168426942698ac2166c2eb412786820d0c1348bc88247049c0918778962b2c543964d4d876624726a5c72716161b026a4c709137d351e3e686c69a8b2abc45087269a871c9c58586be85fb1a8c17e4d418ec6134429485dc9a7f153c65f87288e2b1d4428987149a7b154c392889f1752139438380f5130134ee48c83b5127934ae499810f1a5534e648d810f10dd34de09f8b6a9a6b154c59387249a671f2c41f4b5f897e07a45be45e5886e181c3068b5f05ca120c2f24d318aa612e439284511042227a697c96b0c6e25e2561cb2d0bd10f4e2a98ac287a30f4c1e8877e964f2c9c44f4d1d943e3472696ca09086e2922695c93302062122694c9b50c5a26a20ddc1bb038e16ca0dcc3c903720fb2693c38915dd06e60dc83629a4b1a8c39d4d238206043c4034d21825a057268fc37d0706259268ec8d713ce2c6a68dc1e707e5346649a83bb12b1345e49783bb12a534565328a570eaa29aa689c5890cae1d12688c3f70b0a30a2687c3b30762245a686c92f0206043c4414d0b8aba19b43924ba58946129c2d742e7880a138a0dfc1c5037e0d9a148c29105cd252e5d28cc7163525164a588b1128a2c6a684ca2313d6236c58d4d0783ce2e82682c2210681340e0f3877e993b076c1f64c3d8dee29a2334cc3d193a19a44114d019466008400b801f10fd33fe26585d899fb1a243478cfb9456008400b801f004533e6387897299ef040c0878b2a99eb07740e28be499cb08fc5f4802099c7012c024815c99c3122c24484ea99a3163c20f4ccf8b2e16da664c4a3094e16da663c40509cd32e60ed81c702b1328629c84e498af03d462b4c9d987a17c420b8822992b06642758079081a0112644c24f06693216334882a86df196c1b74b3b89722cea61ec65d0bd530e62a484e4986b19743604c33966a0c9260ec6970e792f3e15982ad00fe0a345e6c7730f292efe27d8344976704741a44bad8b1e1e624f6c9c713d9248e00b8922974b012c024815a9743315c1bb87ea96bf2d7c2824b9f9696207a5c5caaf0bd527c64b789f081b303640a24b8983d607844974b67931e008400b801f10dd2d7e0a085ab09fd2d5e42b8880968b) (ReplayFast.packedGroup 6 0x9741a1813b10d1073e25884af0e75067605583ff039e1cfa0abc6e71302291c5308a5514fe0d5c07a834d1b6e06744d0884306861e2c1ff811d03b2055a713c99b069a25ea712c6e50dc60b94329843a9c1725941a688fa895736a43b284dc88eb11d425584ad1c161172711ca8112c1388637586ed12e1387e036805506ae0d2c48188f704ba098443e8e1d815604ec1a14e1b8e0a245270cc6491c2f01d41414e158c92384e039828293bb277435b86509c2307440a244578c12115c308405b81e2016c0af4e0f8b361cfa706c43716d62d0c27f8137090616aa705c03b085d171621b8b6b186e13fc3068b4300a612c4172859f0b8a11ec055846508ba019c2174e0999220caa703c9cb033a275a702c27b018e09fa701c0f901da2412700c55b162537fe1cc838d13ad37f61ab83ec9bf7099431c86089bf3093411e840b0c1924a654e8324924724a44914df79b0e16ba128c1cb04a137d651786870cf62322307c63b086e183a6f9c47f109e102c02985068287007c010840b109e167428384ff0a2a050a6f8c75707f12f5e3308726953f08c438b8a9f17ad37be098834495ff0c4c1808afe9b3f1bfc6cf4c978ab60e641ad80ed192d364e3528d929bdb1ab439e4deb8d4a1d126f4ca9d064d379e35286089bcb05cc0e6816e9bc70b542dc85b3017607243bf4de18e06260a6efc3cf13761c0438189b1194a260a6eec63518f5376e3a48b0c9b9b08bc3bb4da784620be26ccc2031b311a8635086089a530f3c4dd86ff0e021c0c37e89b71362260c4df8d2913721a943098bc49a5309941e789bb0c4e18846944d9983e602aa6c9c7570e79364628584fe9acb13443714c998de6258a5a3c73d117f0fec1fc8c550d6518ae3158c7a8fc30f3c38b89ba8c8316743aa873a816302d405885b68307060c2a245df968e1cb21e7cc991306177c1e7834d1ac90f3e64c89830e121b9c4de88bf137e0f3c1ba8d9713461d4c28fc6b107f10f3e4df8d651b2632644c183cf13461d4c2ef80f5176e1fc43f78ac9155e190439084e70dd21c3c6e689b4879f36644d589a5117a1b9c4de8c991306147c1e780b30fc236446ec88a515fa0c9c6b24d918dce26f42ef81eb07da20246e98d928fc30f3c01485df03d6147c0598c99130622f44d289ab1b4e2294451881115fa215c6b783ed07961e7446087e11b2216e425c82f90dda258c192822b1881369e6d38d929bb30f2c1e687a70f3a1f84394854b0aae36e441882f91bab19943934da78dce2bec4de451f8dce26f46d388091572147c4d986eb15f626ba6d3c5df1aee366628f89b29aef07ac1f9451f8ea232644c1870f171a26c21e7c5df1932260c37389bd1b32147c4d18d971aee369c4d886eb135e1bb44b18bb7154e202c1e789bf1b631d445c64da78dce26f428f89a31b2e36c26bbc6e7137a147c4d189b30bbe365c6cc8d931ae707ac1f988091a932ae457dc5530e51147e45f8afb137e352428f86390c920d3c6ab8d77136135266a483751bb226ca28fcd4906ea177c64c89830a3e36a257dcd7313661c1c4d885131b4e36a228fc5130a3e26c457d89ae9ae735241ba8dd89a93352445f8dd50d630c043a983fb0d621cfa6a4c3f9193235244c146418c8235ca6cdc03900ed35ce6b989b49b331b9c4de8d991b2e268c64c89831b3635263a98d489b371b9c4de82e91b320dd46cb83f9134536666cc8db1136237644d985131b26177c3768963176e2a9c44f87ef155e35cc39086e7137a1d8c3df89b89ae7184c6cd8d729bb3364c2ef86ed12c61b9c4de8dd78aa6359a6e9caad187536c66c985df1932260c57dcd65025203d457d8bb6913b0bd4336889c9b531d9c3904d9583d6363e2a985b29353039c07982c88bbf1bb46d48d8f1366177c4d488f9170601d4324852f1932260c37389bd12c636c46e989bf0ea6268c6ca834b1b2e229457e8325064e08a4070828302e60ba40ec8b149b6323e42ef89a91706375437389bd0e9e36c26d4cd8f136636463738dd71379363e2ef89a911f22e0c3a88dd48bbf23e42ef8d92973f17a45cf844a8bbf1b9c4de8dd51b1e1d3c4dc87511366177c6cc4d8f8dd226d46d489b90c8a1c8428d89b11b22363a6d4c6eb135e10fc37389bd117e177c4d9852d0e4218e46bb834f1b51366e3738d9b1379375e2a98d929b3719143208d9b137136c66d889b89bab26fc6e9cc990e12260a6e8c5571b9719b43964dc98e521c9c248854b1055369655684e29b430fac1f98d6f079607b458d4d91936a10fc45f84f108721b9c4de852d0a4e26cc4d785df137218c463d8da48b1716442c58b1a993332646b2c6ed12c532661878d9298831e7c16480e5064d1b46368873c985707cc6c8430f861e3662547cc2b0e590c3e18789b91b421b9c4de8667151e26a4297852911f232644d94a8f8dce26f418789b91b422a3c28985df13652a3e21f88bf136210e46c786a78c722c022efc4110c4610fc33385df09be154c6208a8e861f368445f830f11f214bc28d89b108721c2c4db863116010c3e6e48d650dce26f418789a306ae359c3538d989acf03d464b46a786ae191407a86a71352104464dcd6709cd0c3e6e486e7137a1ba44da830f128219cc118872701ea326a187c645029236846b289ad117e0c3c6e54dcf8abe330a6e6c4111362145c4d4430f861e)) (q (ReplayFast.packedGroup 6 0x38fc28b8e371d0b10dc2314e6f82ae39fc122824d1afa1bb440a8e0b0ece39ec3af834d133e24fc1cb86eb1cfa154c7374e8389e21bac7214e7f9afa1bb440a8e0b0ea63a0471187131d0639fc5914e839afa1bb440a8e0b0ea63a043af834d133e39fe73f85170e0e38fa740c981069a268273fcd7d0dda205470587651c4e1d9c73d875302ae08a432486eb1cfa154c73f89810e0e38fc37489770cce1c9444f8b2d1cb225e421b860d04de269a73fc553069a03d437489971cf3199c6494e69913e2ea461d44ab8c92118c22e80730955399e43687650045398644f8b68902b19246be87210a4614a428b8e611cd220547338e7905d20fe273cc3b3076a38fc73d8e791cfb26441a689709cf725d41a689949cf30dd42a986e90e1e39be4b0893f132e03d43398acc80a3014402a8280902b192439085171afa055c17486e90dda20541e78e6f1cd738e4735834104ca39de38589d09cd70d5c6c6c34104ca32463858978902b192439085230dda398428b85291afa20541eb83e307ce0d5c71c897112ea1c1c2a98c1f144323f45894a1984ca363240ace610c921c8429186ed1cd214a46be815704520ba440a8a1911a239444e44815902a22dc4b78e5112c9205607a8383102a28842a98c90944323645108e51139939a673086490e42145c29485231afa055c11482e91cd21ba43768c131cd628ec4ba892f06ae03d42af89cd09ca39bc42183cf15fa2052735c7210a2e148c7354e759c4239ce1ab89c89cd739ac738ca390e1628fa737c6ed06820d0c1ff83f9044207340a283a10026094a735ce6b12661c2c4964e6b8dda0ba45a28ba9113e39ac57d4e6d8b123652735c375072a0e641fc89649cd339a448d86ed0c921c8429489951cc2148c4c88d7d168a210c57e80ef02ae08a44b08399065539a632487210a2e35f41a686ed19f1399e3768e0a9cc339847334b7396e62d12733c6490e42145c3738e6594fe398e3838a529cc3192439085170a52148c6be815705d21b9c3748e3d118e073c475834d133e39441a0873f06860ffc609826f03aa05141098d8d0b52004c0668479085e11826becd7d1c893976339872a9ca30d041ff82611b3135f672889150c9235f4487874f0e42145c4838b0d1ca71c2c4864d7d9ca224540ab8e5d121a35f447d8e531cbf304c47b4d7d8dd6241448188ab04520ba432487530e421bb4374852911ea242c65889090cce06742a98d7d0e5a229457e832b01f223c46cc83fe9afb0dd41cc8d7d11e139760ab8e51122a1bac48282290c92397447d87530e421bb4374852911ea242c48486671cb20c7e2a98863165a2b2444f8c3b063e1cb272ec22907c60bcc47982471216396e3338d451cb3199c72a4e519ca2395e38488f69cab18542f54e5395020bcc12188f29ca31c14727cc1312191cde39b87050d2e30dc4864e4d8b1213fc21b8e4b8e0a243270dc7210a2e34f6383890688b70a045bf826a82af0ba43248e1504f60a0c03681571c361c8428b89071a7a116a722c6e7122538d654088f69a7b240c02a86ed1aba02ac0ce88fb150234f270dc1571c360ba4324827b0506385471a8e449c931bb447a4e358ea6387e22d89069c37055c32482e9050601b413d8e150a2e38d44868e1f11f61d4c70d4e1f82ae1bb447a864905d20a0c13d8e151c3d38d6481826504be098c71a887c9c8b23ec3768e1f11e938a637589049a7b23dc12e834308eb04ec43e445b8e0e24520abc64905d20a0c036827b00aa38540ab86e70dda11d439085290a2e116c7148e451c9225ec710896f12e625d437286e30cb60b940ce8d3c9c9301541a68e4b0dc21b8c72482e51c7e067438389a09c9728ac724899a9c83274c2cfc35712f511d637486ed0dd601b402a86490e36167c23a8e0b04ba098470e8e2a983f307c4c04e2f8ea61d9453c459f80aa1d94515897b069a266c12e82611c3a008a0abc64905d20a0c13d8e1502ae38bc2cf8e3d8dce231c703c35713ad167e39a86b50e461c1c2cf4c738e0a25e22cfc6eb00aa192470385290dd211d43768e0b04c202ac71c81410b3e31ca71cce391395381e3248c690dda145c7038e3986ae25ca717c1570c920ba4141806d04f6385471c86ed1c5d38e637386ed1c8938be39a86eb0c920ba4141806d04f6385471e87210a52145c3748e411c860d347178e491c7221ba724c05504c2391e0558c5507fd391602a8a3312fe0d344cf825d04c2387443f4e3d8c920ba4141827b1c2a390471e4e4392e225d44b989770cce34f2720c25d04be38da71fc993069a25ca71bc7091c6d38f63b386b500da01543248e3d0816102423b870709ba213c28b845c9c7b38c471c8e3b8e12258271cce33069a1c1c4c985171c6a098c71bc705133138d602a826b015604f45b54e3392de0d344c74e3180aa09841328e1d0e0a289a717c7071439055e35a864905d20a0c036805904f6015470a81571c5e28dc3768981069a268412e82611c3a20ba62fc9d906ae317a717c64905d20a0c036827b1c2a1d4c3768e289c5b0eec19a4e299c52271e4b78357138d38a6705826100aa38a40554e0b9c46382c4c24e2386ae388a715c86906ae21b2714c25d1c520d0c09d886c9c5301541ab8e2304ba098470e886882af015432487210dda148c29485170dce055c6ae81cf0156067470383571c46) (ReplayFast.packedGroup 6 0xc7c0ab86490aa62d4c4b985170dd21c844bb87530cce304c4b28e1b0c2a1c9458588a30d2e215c736874496a71bb46c680a096470c2444b40a184e60c7c37686491c1638cc7408b230ea61bac37386e90e4239f428b8e3f1796028418982211c4e0c041a68b53133e265c5ee866712360e646e74bcb863e1bb41398e810c92382c3758e7d0ea61c8428b8e3f0dd21b9c74a8b231c662f2c0288221033a389c1fc83ff0152084c18083b516a52f2e18a83071c4e0c045a9c34d01ea267c4cb893f1876154c333839716a50c06387896084e70c7c37686491c9a09cc7058301069a1c1c4c985170dd21bac3738721132e39f44cf876501ea154c73c8e2694671b9c4cf48c38dd625c2180c2730dda38ea139ce4d0b5a1cd418f86ed0c92390c13989c70602230c45b8a331c72145c50e8c6894670c7c376827309e23a8a461c6ed063e39347218273060238f41ab88c3138e16b439a87230e0e1db471c8a1d8b0a0c0a180c64900a2271c2d687351c7a1c8c383876d1c72145c180806d05060a04021826108ce13544fac585015512ae1ab80f512860e5c6614301868604fc5ef8e2a84e7390c726831f0dda192437387651cc63a3c13980510602391c38389f509560d0412382391d1e1d94375864904de3a3428b81a916c112ae324805104f6385412e8e31109e102c23b8409095527d67238a1d0c921b9c3b2830100a2154c3838729113e2ea44fa80f51c1213ac114840d04f6385412e8e31109e102c23b84ab8a2e12aa4fac3410dd2097412988691c2a38c2180c64900da3a7c14182810452091413289f50aa62874394889f165a38244bd89791cb225da139c7650dce0c1c189830104e628cc50e897f06fe257250ec383070e24f2139c301062619242d6870706820d0c02a825d04e62f2c09f8a1d1c392f2e2058477081213742304a338dd600445e58a33015616141a082650dd23a725e5c6490e0e1c1472b8979179625ca750c66f0e4d398e1e7831f0dda398c747c7051d1d398e73187050682099402a8979144e1cdc49983991af9398e1a082650dce1c145384e4f9d4a0d0a723c6e713eb27d44bf4e438dd639342d68735063e1bb432487210dd2145c3738ea31c8e3a841e783431cc6393c72180f5189e0dd4752c36d1c2303747084ea38e0e38e2739ce7312e13a8632486e70e42145c37486eb1c9a1cd418f86ed1c8e304c74ece9d0e0a28fa74ece8d1d33294c3858a709d1b16b439a8e430706395e07a8c4e9c87390c4bd4e4f8e0e28e2704c0f50aa63822723c341062a116432486e100a2098471284d51c8d3936591831f0dda19243828e910a5236a46098e1b92f20d5c4e84d3d8e0e2922591c31f0dda192473d8e8d1c151cde1d18343068209847498313015607441b6469b92ee0d5c4e7431f8c920c7c59189090d6a14a43908751122a1bac3748e4b122a171469e431f82ae0c7c48a86e90e6e386c487890b0c921a6c4868b01086e34f234dc6eb120a185434d8e451617199c2a986c116161c9270dc31f114f395c48a47379c8a0c7c48a86490e6e23ec3b28e1a8e6f1bac48285530dda23d418f8915071e1ca445188571132229c3248707120e145c72685b307be1cda18fc6ed11ea1bac4828e99121e0c7c3a9874711f6244c1c785531c9e2cb444f8e9c9d3f01b412682829c9f1bb418f875311f61bac48287471226154c47a838f1d32243c74e889f17521bb43a988fb150223dc3a38913121e23d4375890509ca0c84374890b1cb2393a74ec72d1cbf199c374890a863f3a6448786ed11ea1bac48286e70dd2244c4858667063e0c7472c890d1cbe192439085171cd31c3c483431d8aa60c741908e690e591166324872104ca1a9c22c82809d331d3c5868e9896332c641814e9b81562c6658c83429d331d3c48686490e42145c3858906844319243a787210a2e1ba43758a97062a0674586807309aa385421e84610dca010c1104e97847609244174e958c923a362948da89d070aec3a24dcf81de157c5664d7d81de373a419c833020624c259bc89f165a17ba591c90f0f7a242240ac39316d1055e376815687c729dc3a38a7884431274217415796461bac40a8d7d02ae08a41f183571d0627d411089c9166e27643a889cd0aa60d0413289d11d161ba44e74b378e0a2cda110c3e31d0627d4746870504413a4e1d18d9907ed088674687671d1e0884748cc1314b13a3e3758c13147d088607a85530e0e0d041a1822104ca2934374813f14c62124333824512ae0e5c5664e8d8ece1d4c3758a4714c23a346098a729d1b154c11486e914d63a2e3338b631cb127d61ab8e8b13ea275c3a98a7e9d1738f43af87051d13304c5384e8387c60d5c7418e879c5e27643a789d29d070f8c1ab8e830e0a388a741c6a7086e39fe3838c729c4729b43b289d098e7272c3b28a4e87c71bac4b88e2312f61ef43ad874f0eca25d44bf898112ca154c1f183e70e0e2c4c71c85890a2e13fc21b8c729c47231c37589710452388c4c087510ea625d44b2855307c60bcc49e824712ee199c396889f165a3964737cc1312f1388e37587230d6a192439a8e2307ae1db429486e90e0a25e42e2870712e5388e39a86b50c9225943b3870712e6145c2f28c72964720546be81570c921c4c3768e231c161d4c3b287671c4e3a0473f804300da09347378b231d06)))) (q (q (q (ReplayFast.packedGroup 6 0x380c5dd442d96fe0d0c09f8e2b10f9094e12986dd0dc6126426c80a50859094e16586e5087602941728252887710ec23d84d9085b032422d42cb8ca61b3421d8e25014a094e5d78d9b04f501de32287650e420c5408a80a10dd61bb4374825300ee144c2168e811cfa0b2c73d8e3b0aa60d3407a898b132e2fdc2088ba91a6a227c42a865b0e521b941ba84b3193e1002216c0a1022a094c45343e78dba1b8c24c80cd09b101de05081150dd6191418a80510eca1b84390853300ee1fb446e42cb8dce231c1a6899e80ef0c54165827b050200e403b80a5154a135c21d86530dc90b2e18a8e250b9e0ffa129c645062a01443b286e108fa1bac322831500a21d9437087210a66094c16584fb02821a9c1ff83411c4a098406680aa85970d1450c850684a719143b28dc50e410456050845907ce094c08a86450e421bac37388c71c7a073c475834d133e2f6c39f834309f214ca08ac253022a1b9c53b4253822a0f9c12982cb0dda3902165c4590dd20f9c12988cb085a028432286ed0e42271c705831f1c12055c3758e3f18a23a6c58c8e731c36154c20886190596196c37280c9050608a46bc85ec8597116437483e704a6232c37680a11c1219143908e3f1c360c7c30c86eb1ce6104421681570aa635ea129c42d08b21ba405086ed0596191418a8a970e42014437581cf033a38fc2998b2711a21b946e388e304d609ec14082c50072094a471cb7f018a0ffa468c315019a1722165c4590dd21bb408a83e70142389c4718a2b141e29944bd86eb18a20d0c1a0873d0e7e29040ea82650d0a10440558a6d0cae194c60183130c3230c42f683ff0f1208a405f82cb12b110b637688d1022a0f9c22c8ad51c4e238c5158c51068211f421682750e412b563228315152e01440e788dd95aa0ffa468c11507ce116405086ed1c12390432287211c7e144c70d870b1c71232e376869a90bb24c408788328b8734cc5fb44818cd608c460c8e54885b1cfc25785c30b42217434941158d6a0f9c22c80a10dd61b9c0e781151196231c4758e3d142629141a680f5133e314439f834303aa02ac18983ff08fa39440ec8a5f1272155459d411588b2073c37686eb07ce1ba405088dd0d3625dc1a6899718a21cf439f8bdf06860d040ea826501561a14189847b09060ffc23e8e51085a16a405f80c5022a13e409f8721090209c402248cb88b2073c37686eb07ce028446888cb12d60c7c502834d1316314439e873f068622fc2c481d506ea02ac18983ff08fa07645048bcb8aa62c4a468c66708b2073c37686eb07ce2f2c4688e731cfa314439e873f068622fc0ea837515260c4c23e8e511476361c4954bcb88b21bb472188b71cc6147c3768e43116e0f9c22c80a11c1634c44ba8bcb0a26355c6ce872097971bb445b897308721a9c5e54e6b9b9e2462731c3751c39397e2088e538c4617a2726cc270e55391e41f8aaf1861390e20886230cce300c2f44e3192360ed449f4c0d84ea0d02601c3e701ea3032540c39704620caa1f3c4590dd2028445588ff12161bac37386ed120a244c47a83e7150223dc71986390e4238fc48786671c6210445d48b2d1806139a6d2c4b90aa61afc6d288789c7f31ec352843909ee1cea719c70d121938c644f83750e4d3876311866715852a06373891308b21ba448580a10dd60f9c70e890f0cce23fc3118375158624121f3c4590dda22ac1f3890f164e23ec54088f71c3b0d0c32287210e7e1cf427c86a51abb394c4834b278d6237c21f3c8ab08b20f9c28f88fa87cf1bb454088f718a223d43738913071e0f9c48486e91216199c05088ff0dd62414208890311562c9c47881f51aba151c38a890708721a9c7294d5d871e199c208872d113e2ea459684eb18070c846014b278abe380c593872c87cf1b9c48984590dd2242c33380a111fe188c375890508221bb447a84b91aba23ec1c783e69abb154c45586b1080207646ae486190c230c222cc6ed08b1177e2ad81e50bbd0f9e25c83e688b311643a988fb150223dc609875108b224243a389130dd6241405088ff0ea623ec47a838f0e9e243c25c890d0c3a397c1f34e1595721ca21f3c553151e1cb41f388a310ae2df24b7ce1512ca24641ca896e9c2b0d5c48f839912dd381e703897e9c130064008801b1c55361e25c896e88b31bb422c4d5d9b0e2df24b7c1e30ab6177a2cfce1106e511663a8874f0ea61cd405081570dd61ba471e8e730d360c7c698859f1d0d0c7e4e1835712d50c7613d8039050109ce184806504430914141415792ea0d5c4e640a18dce0284139831f0dda19240ab8357063a25bc5a984590e42145c110496f983e3a54530445996a61d4c4e6431d81421bac0ab831f06ae09cc376864908b21c843748e8712de1d4c6098e731c7a1a6c70d85530cce0c724b7c6eb12dd0c7618e8e8a88b302843758157063e09cc376845912df307c5238a7f1b6e2ea444f855301ea23bc51b8c4b079e1cdc49d8399189d116628b831f01421bb422c87531cd5116628b85ad0142088632486e90dd61cfc0e78cdf06820d0c39e8d5d04ca0754055843d028a16a4039801308f2120c217868509aa11820abc0a104e60c7c3768649116e25bc4bf898116a625d40ab874f04421c8428b8b1912e611645e5c70b1c352d4e29487510e41055e376897b01421bac4b882731302) (ReplayFast.packedGroup 6 0x392e121833496c7154c5b18b3a9c870e3c3934e4185e22c6a71ec82305d60bc43cf4e3995721c9a257c4af09621d12161c6c105861afa1d1c3a3169d38d61a583249c5714a428984389c4f0e4c2a98b149c4b18dc61b4e0b838a0562704ca3d01ea242a703ca4112f6243c50c8a5a92d3145c4b44e03871e2612700c3ab05bd37e65338a750cce29ea6f1c5710ba917c633385f09bb3146c29784389b9323b43a888d69b8b27643a889cc9b7326843a889949b6f24243a88914996b29f452e875514e911ee23d8cb489cb03d42724d9d81ce1392551caa30e2d081e10386f91321081e376899d180e1bb44ce86f3133e1bdc4cb8d31150e266c3338d9d132a081c3ac83fa9b3b154c392889f17522cb461d85eb01c208a46234d9b8dda26726b8c49509dd34ce4b086f3133d1b7637184990db934c66b888bb131e07cc1828d331a620fe26bccaa71cc135d62a984ea9ae3263c45d8d33062a34c42004d5f8cf61cca699c7571a65356e04582d09aa709244374d3b8a5a1c82430c67310c134c63b28d309a6b2ae43924d33964e36646874d31980e2672687c315080133f637a899699e315ec2b48b6699cb06241b64cdb8caa0daa64fc59d199532362e687b3025931fe2a58b1a92530e3c494425384a61c82638c793103931b62ce85150bad317e1d5836c98af1c344cf4c2b8a5a28aa60cc1890a89073e3aa81ce95ef03bc57b4c0386ae315a06bc0e701ad2fe602a80570c152f6e17a8db88b8b14442e242c389460b0a15ac3db1bb1073e02b82b4833b073c0ce46d79992378a368c6d70da12cd61c68b34977f0ed4615458b894e162a091c04b02452eee07d8d5289a7336c2694baf87763392201c6af0805177e1ca85de97170eac6ad4b698c5e37e2160c30905812cee30c8c30964f1d5c54b442d829210b258cc63118f522ce6cb8d5e809f013c45949f9931227e24d6cd0f1a7526263408cfc929b25344c44947935a251a464ca2f11911fce02b87f2887b015c21e434f80ae0d3a4ddc3cf13750c3e51b8017061d2bde2af8d7495bf0ae4530441388261e0256ac0f90aaa31b41954acb9d0e36f20a3cde5028d174603a817308ca17440b74129825235c2515c6450ec61c8250ec5610ada00824eec415046617b2187ca370042007c41742c38d76277215cc14901420ae43738dd714fd0ae663882b903b20dd4161839719aa257a15cc2c307ae0ae44d080f50292028432486e714fe154c1878a550dd2145c53587211d0e32343338c7e861f03d46db812915ed0b0e4ec82c3071e31c2161c9d903d60ae44d085ad01ea052405086490e1e0c9c52a87f10a2e31a46338a7f0aa6323215cc2b9061e052405086e7058629fa15cc8ef146e052405082b90dce1cdc53f893b0aa60e646b342b98572276250cc553071e359a15cc1eb0292028407a82b910861e2c15ec159023a0d0a15ccdb718e10ad635284d7069e176c2e980cb0b75067e30c85ea81730efc340873280730214009804300720ae415a82bd06da0344250819f031902de05c80b70d85271e1ba839707ee0c1c4ad496f8dde29ea481c2650eb50c4e1898e1291e3239c0398065069e170c43948e3982629ba46ecb8b0fdd23463788a7a8583091416048cb860e302c5ef887300da33c218ec31d04f608e443948ab84ca1f0631d87c085db19ac17686c08eb718bc30646e18dce29c221cc05708711b36118866b1ca91a6e1db8c748ca703d42e7c5530cce2b2c39244bb862612ae0328282869b12ac1a6835b133912ae4be835512c1116e3748976863f199c374899682a303bc5fc407780ee10b422d8077022a053c376815082af0e54700414f88b601dc3758e7508b601dc71e845b00ee045462f845b00ee02840a786ed063d053e22d814f0ec601dc25586ed02ad12ae2a9845b029e01dc322870509562f1425d45c3827e141a255c7050daa12ac25dc6ed1c3512ae38284ab0c8a1ad41328a9104f600e425d86ed181621a46fc82390d3624f42088393197e2da225dc965047612ea255c6450d6a0c6c1ab8e1b04ca2f1436a84ab04f6091411c84bb868a04fc733445b829e1d8c3ad80a111fe244c484845b113e2ea437589050aa612ea27cc61915bd12ee27186e90822242a23ec4bb03da16e222dc14f0eb6244c37688f500ee23ec1c7876312121ca42a98e2888772f5c6e4414f80ee053c216c6ed02a5053e0a786450e4201dc08a80a10dda094c216843b143a387c70d8705183d10ee70488aa885b271c48142538d4e099402b8252829f19143908077014201440a786ed02a61a9c1328253977e10e20a9ce0b1c6a23ea0a7c6450e42053c2898077022a1bb470f81519c721c1c60f414f8c8a01dc08a80a10dda1ba437586e704a61b94259842d029e244c47a838f11f5053e703831f0d36055c70d8e730822154c30c814f0b72214c42a8aad10422fdc0a88450829f10440a9814f0b8510b61658e07063e1a6c0ab8e1b1ce610442a986191c2a207c429845102a616e2165ce4b1229094e05086450e42045412986eb0a661b9c37486ed00ee196c16586e307ce12cc24c84d90192030c1418229085a09cc01f8695090619542c0843b06ea116c47f89051226242c48484591219116e703831f0d36055c70d8e7308b310442a986191c9910ee0da836b079e10ec703896f02ad10ee48988f511e2)) (q (ReplayFast.packedGroup 6 0x31bc3f8855315923b0c6bf8eb48a3f18e439083751dc638ac31b851e91673bcc37586e90dce052477b8b0d11652b3e56787be9df3304c5d14ef78c723bcc39086eb0dce053c53f8a4718ee276450c86a71c562982771c3d70e260dd477188bf06ea0e0c1cc89bb18c60db439f8189030216a2779c14f02923bcc77ac1151ddd3bce37586e90dce053c0a48eef0ea61d3c459cc1311662e8c7548eb30cce1c9c4528afd176e3bc651c870f13213bbe52a870f18262682459c3751c86393c4594eed947a28fc5208a450cce361c72d892b04620ed44a74dd798ae375c75e4eeb93ae375c4e44ee9829e29fc6eb8a469dcf39c46eb8e989dcb274c4e789d7139212c44e84bbf86ea23bc4ec8a7f18ce0e6449d8bbf07f52d6e5398a6b148e2cec5ad8d7e917f1cf466f88be9dc723ac4eb8b4717453b86738831f1d5930a651d8c291dc13afe75f8a090a262b4a770ca3b1afe295a764ca6114e6144c7644dfd94c215dc49d489583d60d5c25c88951432285c4ef88cf147a37f451f489586ae291451888e911293b7e1ab8a0514063aec5074edd864e1fc45f1885702b213cc6c44edb9466270a15cc14f148e0ae45358ed99466285276bca6b0ea2295a6fec6671cb636ac3938233045e0bd417788a51146204457e88571bfa3b5662081c91b113b4e25c81eb0fe22a9c42b880b113e16e46c48d770fa636ec2ab82ef0b153b467648a72912b07ac07a814f18b60c9c637805d0fe22a9c2a48be310ae202c26b8d891aee071c2cb82ef11293b3e47586e111662e2c139883a9d9b0c2441d4ecb8ece1d4c5304ec98e1629523aecec90eba29fa764c7470ea2297a763ca470e8e2912762ca590e1a2652761c5170a523a7a760c2f31aed3afe28b85291d5d315e62b8a709d7b26443868a3e9d772edc553880b0fe22f8c07a81eb18b6300401a83ed0fa60fcc75cc1c505aa230275bca630e1a265a755cea31d5539de73b89ca8f5b020409687ad0f292b4e5698a0c9d6b262c3878a069d67265c3878a4a9d6329b43858a4e9d5f29643858a489d5b292c3858a629d471c347514eab93321c3c5264ea993363a9e3878a4e9d4b266c3868a6c9d471c2c4c94e9f94921c3c4ca4e9d91fa362274dc2f505de229462088111add3a4e405889f1aee1c9c39486670cda152c4cb8a2311b627ac6b78bda9d1f07ac3f88aa717c6202c44f8d7707da0cec15a805d02b93a3607a8bb70fe22a9c5f1880b02b212b619d83ec874712b41d145bd895a16f250ec4ad14393a162568e9284a312b41284aff895a2bfa0a1c4ad02851cde256873693eb12b44fa4b4f895a2d3a728c4ad1ca12efe2568bbe9b3312b46cc4127895a049a181c4ad06052ebe2568bae9a2312b46884017895a005a00fc4ad003d22162568884911b12b44464021895a0082654c4ad195133b62568cec85ff12b417f47c9895a1f22182c4ad06092a562568a9483f312b40fc483b895a20ea055c4ad015507d625681f49c8f28645234c7d94e20e3c4e84a338aa639b2215c4ad11d629dc5c582451d0a284c2158a690c4628cc63e8be89467196c24f8a331c8e2912215c68d08553a1603684231d09306668085a30a06306408e85470af2135c3dc8e8b955a1392701ce03133d390e5d1838f1b51388e4c2870d13a1386e48d870d126536a64c2870f1395319e4af839714fd318e48d870f12592e8e4cf870f14a52bc65bb89d7072e250a459c713137622cc1bb89d6950b019c21184c908cd28ce088842909dd10ae21585f48dc337fc49c838f123d17766318a7e829f1bf43828709029e29bc2e7cc1313390c7e18f8bb6846f2f5c117823689af03d41ab8c008077091413e803b006f00dc277431f95e235fa0a7c709063e28cc384831f029e1c1c4c9850d132203d428985cf13290c7e0a787070e0a304c526850d0a2628fc52c80f50dc212b438286fd0aa6330c1c783990706274449989bb19be1cda0a7c4ad0e0e1c24382814906361bac0a788bb1332264c4c88639150a36a40a989850dce267c1c785c7176e246c553889f0e52390c2a3831f13361d8c3f681f50bba175c26b8ba2950b1c24375814f132203d44ca86e7133e173e2a98c3b19862ea41ba838f0732227c4c2891b0e4a34c418f899a829f1bac3828c13147e3a2c0a78a2b14da1b9c53886670b9e3a546d48a0d0c26391a2e7c7050636274470d838f1b82390a0a7c70518261bac51f8707149a1bf40a48a590b9e29b4542814f18ce1c845388a191c45173e3828c1314b21bac51f80f51d161b9c2e78a70819f032406782809c8f391c6bf4e8b8dd2298a73ec39903c62be231bc0550c19179631b85170bc930a65788bb68f5f10345f7417d895a380443980111851035606a817d0f5e04b273dca7b14be144c5294e799b7a29da619cc3307e539d63778a3c891716cc24585b68afb1ec40964579948a24e42bd85691a01159e2be85670af2248a739c4ad00a604fc41d8873048a225a6d7c6ef0dea29ec50c8a4296c70e3c4684a8594de19145364a3796762d3435f4a2f83d63082513c22f1881263e1c58a848fa707b417a83f28963199c5b14235801e1f4c11a44af8a962272256c4af1ce6263c51b84ad09621c1451382651b5e28ba739c709146d0a3e14783649cdb10443338c829ccf15dc1d787329cc7142427f4a2f8dfa28ba730c2451ab5) (ReplayFast.packedGroup 6 0x1fc45f18bb302b12b960288a510e1629bc387899d04ca0e3c0f588e513ee28b453a8ae5142210e425c8edd1da61d6c07880e5064a299c1178dab0f7e1ddc17782f511461dfc42b85911b112b960288a750e1629bc387899d04ca0e3c39181eb13ee28b437a863b14ce37e43df8bd9114a0ba417782f515fa1e2c193832501e208a4117827d02462b925adc05111a12c8611882f3186506be0d781b3039a02fc10b4adf875e0db2565c37506ee26ec1b68aa99c220d22549c14f00a229f450ecc071253304c5fa48dd8ada142450e8017003e102c27f48b3886e2aa244ac017003e008442747ed81ea325c61d8b3112491ac600f80170042220a329ca7114b2325c4994569803e00842044563803e008400b88488a3f03840ad44b18ad215ec464442b8d4a1902200c51119990f8e46e832487471d2c3aa8a76863f290c537834f0e1629442ce8e62818b15cc2b188c8814f2ae44948dcd087502863198c7a80a3053c0a486e70dd21bac02880a700ee04540508a7914fe29ac50a866716b5029e06280510dd61ba4373831f0ea610ac1a780a71aae2b4c7558e711d5a3a646bf8c5110861ac46df40a7818a0c7c3a980510dd61b9c38983e3096210046e38c571bae0e641c186b11c3626ec05383a2880312c41f1805108560d3c062831f0ea6141427f80570e4207542de8400896310ac062831f0ea601443738a5f18523b1462886b088031914062831f0ea60144373840101ea12c42a98c6f06ea0fe2258c75318ae353c7288938880310ac062831f0ea6014437586e90dce291450284011dda0fe2215c0c5063e1d4c3248e950e42145c1f1c0c5063e1d4c02886eb0dce3abc7718ee6863f03141eb80510dd61ba4373814f14fe29ac523831f142a35fc5ad88430cce2bf47178bbf176d0c7e74a8ade818b053c0a4831b085601441f180c50e360c7c258851f1c46371c73b451f80a21bac374838f0a3e16b42898ee11d7d147e1c7871b00a21bac37381490a6630a46e38dd689630c7c06280510dd6053c52389d914323b2218fc0c50e3a0f8c37389d717ba22ca062c05107c60d3c37586e90fda147c0628d571cee2b4c7388ead071e0c7a062c51f0fda0f8c02886eb0dd21b9c0a780c509e2194c4e489cf13a227344e184b115963b92329c0510dd61ba4373838f1852286450288951482191432940c580a21bac73b80c51ce1147e3f6805107c60d3c37586e90dce29a474c89d7148a284c6ab85051afe297c08e88430f16135a1f1c6490a3e145c3f683e30ca71d3c39043e38a3e145c3f68db107c6147c28b86eb0dd22a4c4e489cf139a194c4e94acf8aa6324a549c6490dd6052418d8e070e420e3c374814f152628645db8acf1dad2a4e1c7864900a21bac3748713029e2c8450b89df1d7a233c51e8a3f18a2199c3df8e5b17b222941148233045e0ba417782f515fa0a0c6208073036e2a4a1f1c51f0a2e1fb4324843f0dd61b9c0a78a3113ae29145a9872114be1d3c1f18ebb17bb3b3c5bb47ed8dd61b9c0a78a7f148e27646e18a191456298228fc64900a21bac373814f1cee3b447388e9914322d4c757405780a6015c28242b98e7e1cf42d381218d5202aa062ca191d5d016e1a784fe80a3053c0a4831b0a3e18e415c87210a2e094c02881151d01014628f805b0c720ae439085170a261bac373814f018a1fb418a812100a238fc5308ee906ea0e646878d991275031628f805b0c720ae439085170a261bac37486e7029e2b7465880c517ba03d43588d6918511ac63898375070626ec1b583f90e7a195c18386b100360a7a5eec14f0dce1ba4375805b0c720ae4390851f0a26145c56e80c5147a290451d8a050cce188c25c84011b0e1c9c616892b114a0ba457e8bdd15b2253a200c375072e31d44a740c58c7232c415c851f00b61c8428b86eb0dd21b9c4758a69148a284c45980f51afe0dd442186b115fa10040ce8329018a2bb256eca7f14d6291c53c8ed914c10ae602d86eb0dd21b9c0a78e2f0ea63b2c15c8a7e80b7053c0a4831b00b610ae08a8c1e80b718e428f86eb0dce053c215871b0a26145c129805b02422b743528bf91c7d2b7652385dd14c235ac4d0412194fe23ac71f405b88561c6c31c851f0a2e094c28984f10dd61ba4373805b1c06306437586e90dce1c4c4fd8a3111d229a44eb8a4514ee39ec50981eb01ea188c6bf8411006a210c41f8ba915fa1e2c55788550652135c2f48c0f045e04843b1c65d15b910ae31c86eb0dce053c390842b0d6a1d8c3a78e8714c2391c53f442b8c721c8428f86eb0dd21b9c2e28dc30ea2304c02d842b18330e3c4e489cf13a6270c51989cc88571b9c31c87211b86304c37486eb0a3e17143a8805b0dc237fc1ba8713029e1d741f18a6913ae2914509837716ee188c6bf8411097226ec41f842b0f96306422584311151370e37586e90dce053c53f8a6b148e17746e18a788b8b10dc71284ff0e7217143b6405b91661bac614805b139235ac4c2405b985222cc37581490636381c50c805a98531bac3748c291411016e45986eb0dd2285c4ef88cf147a264451d8a050cce1efc0f58e931d1e2f6445287bb064a0bbc17a881100b608bc6b78c4091671bac37486e70c6f29a4522831f1425147e0a781491dea3bcc37586e90dce053c31c872111663bbc77c8c131d663bc407a851f176e))) (q (q (ReplayFast.packedGroup 6 0x37c4323873d00e6135437283130d46119c16284210d291a660288a670e1a267453d85e311ce29d46fc8e5b0e4e08c4452895b15fa232c193826101da24dc6cc83b51a21178e4738399138e0d0449b82611b310bde17b86ff0e02293217bca510e1629ba11bc2f70e0608dc256cc13132908de17b8703046e002c54984ad192e304c48d86f5132e173c5e8899b0c6a1a946988c371c62262c3128a9e8b9f22ec1ba8383072e12c44c1893f02220c1c122808b058e0a641498cf11b3206d2258c37507060e5c4c1893f190e160c43744ad85ee1c0c60984ac85ef08dc0058a9300a229746c980510dea299c3788a7b05f2239c47289f709e217dc1eb8a751bf21c9c452889f15fa20841938ad9064a03c407680e512b608bc49b8307076a1e04164881d0fc610d417b850b086e18ec61b84ff19621ce46cc83fc85ef284425c86231b56113c6a1805d05ae0bda17cc8e706ea0e641c18397126e26ec4ad8c870b060c1c4398111048a022c16382990526366425881b4851f168c6fa4237801e01366098cb6801f0144528870f0b9d002e5498051009a1bfc380870305f2002c4e889cb130a099445589c30dea273c5ee89cd0c4a1c5c44787cd0e46274c3b786670972307435f400b85f21c8c02687030e021bfc11b88df14b227bc51286530016283406a80f101ca029c34c400b83d61f6438086ff149a28944f788df0e0626641c7814f0a161bd402b8a630016038407880e5051e2a9c58283250e2e08bc2f1800f0ef61ddc3938bd90fca213445288a31022215c1f682d50dae369c2a580910176333a3ecc6ff071e2f4434cc6f514c508de17c804d0e061c045498699046e18d435287d9132a22e44c3898d186e262c06a80f101ca33f4053c38f0c4a1c5c05388888fb32a4c1f182368f6709f402c844c846f0be41c7804d0e0608dc4cd8bd119f908de17c872300a21dbc34c838f009a2a4c45586f50af220b438b80f101ca224c444889110222bf43c58ab910ae0c943938729046e296c5e88a56846f1e241c781eb1aee152c6718cc90e7e16242db86bb14ca27cc11b469985f20e3c0268701152632dc13286f50acf292c5e88bdd149d0be617c86f113ad10ee36386bf0bd60ba434b82290c16360c13e42f9809a0be454987030dfe12b421d83e384ca2f72148c7010dfe32dc5268a5304ca0a4217cc04d0dfe0be41f1843b0ace1c0c25681eb0dea22ac2bc882d156a1c5c07888931122204457e878b10ae0fb41928ce30de20b540f58cc913f629dc5348a1305ea08bc76a464f8d7617a22bcc49114ca189450743e387c6159e3788a5e87c72a4c02682f907c607ac02886f50ace1bc453b456789221c5c44888570de21dbc74e8a12895b1bc44cf44918c4e188450543e383d60e342858491086e18ec1f184ff115203842d184ad09de10843788d00895b137c2b3857889231bfc21dc6f114e10f8e285870316d604745f286f511562a1a17cc04d0e021bc45294291871a0ddc49689b115522b7a026ca9300a228b44fb88e513aa29740f58b5b071e2b9427883e314de1c3402686b50522284406a80f101ca12441928b1114ce2b64117800f0ef61ddc3f287b308762294408878b1aee0fb416a82f88923014451689f711ca29745498ae509e2284406a80e5071e07ac3f88aa717c6202c44f8d7707da1c9c39482d50922152c5888a6708762f5c33987b110621f9c17cc2f90122017469040d5871e07ac0a7832715f21fa43f88aa700ba09045f1880b113e05646bb83ed0e4e1ca463281c505aa12442a58bd316360354327836485231ad4028899d15ca13c41c781eb11ce23944fb8a2d0dea191c533800b01c203c407680e5126e0a3c553832515b208a4117895b001e1ddc18587e5087622944088d7707da0b5417c80ad05060d0c09f8141015601b443982610d520a42219c0ab0b4e140a147c50b03d6202c44f8d7707da1c9c394843b17ae0b5424886730a8e152c3bb883109de08643f3842508120be409f80df015a0d240bf82610155002e1c781eb029e0c9c3f487f1154e09045f1880b113e35dc1f687270e52319421d8bd705aa1244339854b0f6220c43ec87e7100a0be404880b307aa055409680d500160a3a026c05107c629bc54989d514ba2d6c1c7872303d623944fb8a2d14ea1dbc25680f101ca013450884b90c3a10cc2ab854b1622299c6fc8e5b045e1a646a14b119b5e2972219cb11181d01360288a750e1a2b94278838f0e4623944fb843f0dea299c6fc86151cb61efc1178bd91132003c3c082ef10ce1f5440e804d086630742fe44ad80a21c8c1938aa7113e1c9c37a8df887c72a4c02889d514ba2d6c572838f03d623944fb8a2d07c618d43528bc5133a30a4193832501e203941148daf14ce2b64117895b0eee0c2c21d8283114a0164408878b095a0572614c99d11ca27dc5168e8f186e28421f1ca9300a2275452e8b5b15ca0e3c47289f7145a29d45fc8a1109720f8c4ce8e8f1c6a0c9c0788c1914ce36ac3df822f1d3530660288dae87c701445728a7517f228442fb84f1071e1c8c47289f7029e0cdc1328711183203c407287811b5e299c6fc8623045e0f8a60cc1eb177d2fe61c7850b0dea10dc31d84ff14ce22a42d187bf119222942108cbb15fa32bc2774ae580a22944385870f14de26741328ae517bb18d46f34bbf864e) (ReplayFast.packedGroup 6 0xd45c68290814f0e041c68377123900d639b89d480330dd42d688ef13b20e341c58377127637f44af89bf190e20ec1028309010e06c40c48185105e09143e88827099a0c3a005ca93001608dc37f8703006a029c51f899914b203d45ef801901aa31bc2a9855514e20b1449940d597be00641ba87cb14e2194c1c18443136d006600c80111091029e11b8703095a00d411b87030016029c609899101ea31bc2a98555133e246c1dc8d310dde2a1c41640a7846e00d4381800b06ea304c4c880f5014e267c3f681a30aa630ec1cb84b104522ea449f808b113e0c1c66c40a7801608dc3818a93006a304c4c883750e9a37b438188bb196e1cfc2c485a70b7a02ac1fe820303b22c3c48d4035846e1c0c38086ff00162a4c01a8a591492265451d826501ea029c5ee8a5b105a18843138a570c5a2822053c995139a0dd41c6838f07160ddc4978a5f12a626cc2c18c8706da33a466f8883031220ec122828f002d00d611b86ff00160b740538a3f006a2742053c4d705ba08dc381870100162a4c13281a71dd607ac01a8a451472285c4ef88cf0fc6281406a80f101ca029c51e862f0eb6182421886a5148226bc4c184b9129e1c5c55a824711220ba43e78d8104f91f8e316860f147a1a945e88a40834f069c26bc2dd046e1c0c0058985006a26420d3ca931bb60b7411b870104ca1f8c07a80351396274c41686210c4e069c4e74035976e1fc45648bef154e202c42b8be301ea07ac62d84d7105a0fcc01a8cc907da11240598eb88fc72a4c6ed82dd001627243f1892a930729043808a390c42260a4d7c1eb046e002c52087011472308459089838c4e28f43168ede9257002c4d7823714821c0451c826512561f0476f492b83d608dc00588cf13be285c313882d0e2e2ad473a80f1110e224c17a82ef0482204457e81b9144e0c923f1c1eb046e002c5498ddb1482233c50b87030e02053c1af87e31dbe189c38b8ab51126224417a82ef1022215c1f68d890fcb07245e947e3915628e216ec2370e061bfc1ba82dd13a2266463e838d07160ddc4998957136e3804674858319be0db4424883b031209141848c15002d0b7611b870300160b7470182650ee21f943f147e786ee26f23f2c0190022006c4758a1910d91f8e005877101ea08dc3818e030dc20dd418d87e313ae068c2a98c3b1a3e0e5c1148ba91346250c44f883b0e4a0c240438cdc8fc703d40f58a1906ee2ddc4de883b17160d24184824500ca047413e861317c91dc64e4838f148913261bb8b2a85bb0dd411b870300162a4c6ed84c9130a22ec4c8838d07160ddc48d893f1306321c2c1886f0dde0b744cb8a87131635fc59887168b6315ac2bf8b6689932a4c6ed8149046e1c8c148800b04ca13243e085b08703268c1c0891e8b6308dc2d889d31386189c38b8889155a35fc37789ce8b6303d4132823703d61bbc2bc8bb317c90a463808291139513261ba89c9071a0e2c1bb892b129e26bc1b58c870b060db466f8859031220ec1228771051f0c242d8423780162a4c0288a5d11ce290c07a823714de1c344ce828f13aa1f64264428f80a229740058a43152608dc50c8737176e1fc45f184d7023a0bdc0a4828f069e14d4282428f80a2286439b8a7b11ce28b421f8ebb14ea1d2415c831709aa191c39f828f0dc91cde53d88e706ea0e341c58377126e256c4dd8ce91c0220ec2c1836d061221cc0c48245119216c63478896846f0144549800b148603d452e88e70e6e08dc264cc6f0aa6155453d8937058b1d341dc8b4e846f1cdc028800b148603d452e8375058a29ec341855318760e0c1cb893710862ea44dd895b15fa227c6438583060e0ca44398229046d0b160288a930016290c07a8a5d0e6e1f644ce870f14a20dd41628a67099228446bf884317522bf442a83290462256c183874d1bda239c6ed873f07fa29d42c481d91b3212e449b85550b6113263a68ded06ea18ec21b88a90e7e239c2d385a30156232403984c908c2127424d87328fb30dd447385e314f61f2e3a68b468e6f01445498a5d0016290c4ea81eb0e6e26747468051152629740058a4313aa1cdc4ce870f14a2286453d82c514ce0e2c4ad83771376321c1c6893706ea29740f58a4311ce05246ed858314ea21cc16e8a110a6a188c25c8d7f0822210c41f8ba90f161f2c42a84d70896362408e89c085bb091431d806d04e60a0c13f82dd0156060456f477b8ad615fc464473780a2286453d82c514ce28b40a48737176e1fc45648d7f1d76376c53a473784ca239c1ba838d07160ddc565893712b626ec6748c8710760d241b683091ce6062434788c8858b014407a8c1913aa1bbc53d86830aa630ec49b8c6f17520dd41c18397113e26ec4ad8c870b060c1c1238873046f022c66c400b9526002c11b82c50dfe1c0c4cc86f514c61bc45388653088626dc1c18bd114da1d5c18a83f9076a255c34ccd7915b1110e66f8736858b014411b82f700162a4c52e8a6f0e1a26743788a7b0bc61bd453382c5142218642fd831500a21c344ce85c903b21d5c2f188e70e7a0ae439f86970406162449b80ed0ab639f419387e90fe2219c5f1885702b216c408e8443067e1a5612a85fc8bf729bc5338a110c3229ec53a8df90c9612e472d87271b56350c114889f05d217ec14188211b010b1602888e70a161a643ab83150572)) (q (ReplayFast.packedGroup 6 0x1440ad8a7b0192299c01a800b029e035417b859d003216b41c08a43176e2a9c44f87bf01c90e060ad80c900a200d4537870d133a239c005814f01aa0bdc2ce801909be142418f850302820b743aa83030c8e359216ec05114f6299c0058a751bf218543df88a5113e2bf459683270bd20384076840d18a624da0adc051006a002c0a780d5171e0bda064c051006a239c005814f01aa0bdc2ce80190b5a1bbc53d815b0dea290c07a8bb70fe22b240648a75196a1a8c35484e50d06151c49b81f50bb2132c70788c884ef18fc28884d10ba6151c274872b081a196c2fa8bc904ee1b92064c01900a227543778a7b0dea290c5db8aa7113e202c3f4824101ea239c47289f7145a342c2e387270e5224dc32d866f0a9e256c064824713762c8c41d415b80a200d4005814f01aa33cc17b40e5996a1d0a064c1b90e4e36ec44e8ba107d6079c1e38b1a806b00640058051029e00d407880c901ca1c0c65b8991176e1fc45648bef081a056c4cb8d7f1316144431d84370b3222a422e84c716cd056e072803501921c0c4c88019176e1fc45648bef081a2a9c44f8cb7029e0144078800b0dde267c393865b108224fc337815a81cb03240a78051006a03c400c800b133a290c5db87f115920b740728a6685bb01444ce870f14a2053c0788d7f1422144445940e5976e2a9c44f87f11592002c028870f14a203943528a75171e29ec3d782c481cb2edc553889f0fe22b24005859d00a22fbc20681b114f60394162c7270cb619bc420895a83631d2c39d40c9829e014401a80f10032002c0648703196e1bc44cf86f5132e2f440adc42b133503260a78051006a03c400c800b13aa26743878a510b3a1bc428484ff14f610dc50880c90d2e1a9430285ff14ea1bd45338df90c461efc45288a115fa1f3471a86c104520ba413d40c980a200d44ce814f019203c2072c64114e9032600580510e1e00ee6798a50806b0064132803503620394380803b019227244e580f5176e1fc43e08ac9138635fc4e78b030d4a0e044e940c984ca03243e082c50d4a0ff40ad857905b9056e132875b0862114c5208a0f01ea2edc41687f117c62b245f784491766056a229c62f08a6189c38b882d11262224448881115fa2ae43e783250e4e08a432d85f5081a1134225814d0d760fca229ca05176e1fc45538ac9113e2fbc393840d0cb619bc420894887fb284c5228a7701ea0e06313882c858b002c06487c11606190431b82c505bb0b744168bd101ea290216ec1491c1220b2162c6410af103263808a53147203d45db882d0fe22a9c564889f17de1c9c206865b0bc2292c58188410d4a25443378a4e80771bd407281b1006a099400c800b058a167428488ab0a0613fc02b813f02820b743528579070200ec5e880c880771a942bc800b0e2e20b444480ed157224c4393803b0f1225521c0c6a50af2002c5348717105a224c0768afd12720c9401d823112b90b760d8801904ca00d407286f5058a33cc00540c9953e20b44ac80ed019224d2162c7010ace294a091c6110fe61822072c1b1006a099400c80510636275453d80e5148603d45db87f1154e2b2444f86fb0c5e18243528a750e4e196c337895b17862102072c05114f623944fb83370bee002c0a782c51422048c27887110dea299c072842b14e9039631187bf114a227c57e8b2d064e0c944ee80e5045e1e02091c05114f60b1450888e513ee28b41328a5108721d6c53381a71602184431a869714ea37e43df8d43114a227c45084bd15fa1e2c59687cd064e0c944ee85e90d820394117844705de1ddc091877f03b60572162c00b00a2053c16e8327154e227c16287bf0dea299a16ec63b0a3a239c13280e101da24dc5808c5319621824210845303ea1aac464859b1bc50b162d68a75196a2c320d8c03504ca0cdc00c8051029e27fc51a8a7d13b229fc3808a550362291c07a8bb71ace20b43f88aa70aba153c3098be31592227c5f78727081a196c2f08a6b0c5a17d44208a1516d2257c2248bbf01a637540ad81db0afa20aa0d8c14f00a229f43808a5504ca1f0450a86f504ca29ac5da862517a2224c4448891153e29e457e8ab90f9e257c31a830b064a1c9c58082290bce10c43d94035806a06c4380800b0e9600646ed8b8d149e1bbc52586210de228e407a882c8363002c01a874b171a06c2148c75b14cd08de3558456836301445288019006a1bc45218bb70fe22b245f7840d0fd22114473800b0e96099439f873d1c1e16242d086ab0d5a232405586ef099a299c2088a110c7601cc2308431176613d20d3c6130c46182c3528a7483471aac3084035829e014453e870114aa00643788a47176e1fc456486ef115629ac6bf8a148033053c028801901aa0bdc00580350dfe2e3c63e40d597ea29f200cc05101aa0064701870313aa0e3c53d40f1980e29f206ac00b00a2053c0a480190bba00d406a8cdf01e1045e18d81171a3e0e3c4d141178fce275a078c6e115e203243b8859d06361d1435586ad03ea03c468f838f022e3b344d140f195e21b841ba89d706ee26f45c5883b06da022c0328309031203442668d008193142402b859d0a1213fc1328503027e05043a2803b8ae21ab42ff80ab03ea0c246f1803b0192102c11c827c81ab1c044e5838f052100d64ea838f006900660058051029e052439180190e96) (ReplayFast.packedGroup 6 0x2f9c29b83b9065603ec07483fd06c60d941e383c905161de21fec7f90ff62cb43ee85ef082e2f3a1dcc7e90fde09043ee8aaf06c60acc2f783c707920ed624780311b150e8617b8a11087212e43ad8a670c4619ac1d041238d5a048a160c2c106122e1443943a185ee17ac596887b0d7e1a5c09143818aa60c8637a8a42806b0e3449b837507160ddc01a895b137633a43bd403587160ddc01a895b1376041407e8c8710e500d6473837507160ddc4ad803513750c7e133860c809b0144190804d0702146c18f80770e410e06190804d0dd61ba400588fb121624141c0864900ee23fc6ab890903de39121c0c6eb0016241437387211226144c28b890903de23fa026c32117da1d1c3a783210e6a002c489804d1b6e243c38c800b022a1bac48285530e52229457e832504521ba44858ad9146623cc47f8cdf18a227d4039830905050c860058c131cee3574190852d0ea230ac37486e70e421bac5c18eb11d5a3a643098e7115a6199c1c78ac28643002c6098d5d1cee3abc19086e90dd62e0c7568e7115a607bc3738e9883df0e3c0f743218e360c821b4ccdf19510d36126808300890c8660987471d321d3c0058d5d0e321ba47568eb11d5e10f43758e7114662b4c03a8c3f08ca269c02084230ba209dc26e431f8a36301216eccdf024d09de038815b83fa05ca028c05102b629f4384899c82b705ec0a7800b114e146c31c86e90dd61c84373815b0b5a30ac2e282130e1229ac523875d0bba285470e8a788427265c4c88e03133e262c70e899a839f188c613415b82f618e400588a7029e146c37386eb0dd231a40e7821314c229ac52385dd14fe28542a9815b04ab2eac54642138e1226544cb89911c06267c4c581ef8aa6313454641cf8c72146c390843700ea3894369846482f738dc63c415b8e52154c62e414f98ee1c24383899280a3002c0288a7d122203b6382870714de02066528a5080a30144040852d01ca04e46528cdf17c23014130834f03f23302040c05100160b2c70f85130dd61b9c3748a2b120a244c02688ab1216243c70e88fe80a303945f6805080ef18e4324834e80a3002c07282cb0c72014428b871b04a5014600582cb0c721bac4828dfb04ca24243908c690dce01dc36a8051122609ec2a9808081cb304c00740bf984e1efa040c229151501463b686b500161774383804d17da294c1c78c72809b2de447d403583de20ea007ced10e0a1c1c526400b829e0144005835b06ae29f44ea800f05ee2f1c028800b06b60c6c1a6814f14fa0d5c4ea87d917be003c17b8019004a27dc516814914ba00d40728a67009a290c07a80bf14f6154c61d8acd108637e433886610ce61f1c18a85c912b60fe40ec8c55076a0e8449b821313762d040ca80ad010205ec5e640bf80a2002c1ad804d148603d40728a67006a297418d834d029e29f41ab89d50fb2239c3e5869b0772256c49b823116e50136005835b00a20d5c4ea831b001e0d340a78a7d05ee29bc52e803501ca0134378815b0bf60c542e48a6714f62f7c00c88e70e7e1cf459382b90b461a8c6cc80bf019a232449b80ed0ab6073c11482450656256c123c6730f0d073e21480650976011436484ed0941056e5ef80190a1610945ef801900da239c39f873d0b46169c34b85bd02b60ae43518647150a23220adca7b14ce29d46fc86151a861c9c72d84b3113208a422f886704f210c434a40e580a2002c1ad8a5d06360d341ab89d50dea290c07a86ef14f6178c62740c98b461cfa026c5e311a100d6028800b06b629740078a6f06ae27540a78a7d06360d343ab874d14ea29ec2f1803514ce37e430a8e5b0e4e0c8444c88a5113e219c3e38ba9165a30ec2f485fb081a014400782f700160d6c521835713aa0c6c0a78a7d0e9a29ec1a685e30eae29d45378e5b0462256c19082290c2a2f7c00c802511ce10fc03688cb04aa098402685a7015602b40428045022224dc0f18b41091e02045d6841c809b142c27f843106d217f201ac0510636002c1ad835713aa0d340a78a7d0e9a29ec2f18a5d0dea395c5214019835221ca007c05100160c6c609834c80170144005801901921d6401a800b0032003c0648bc7009903561cc891a81932874007c019001601440a78a7d0eb2003c01acb8d05ed003e00c800b029e014453e8759171a003a00cc00b00a2053c00c803505ee035406486ff01ca298c0ad8a3f01ea2edc3f88aa71592227c5f78b8f14e220b42f0872682b700d406486ff0e062664005814f00a2035417b859d0a1213fc02b8503069e05040ad87550c8e134418185d30ac216ea0adc0350016053c02880d505ee167428484ff069e032437f86f114e20394531801914da2a243df8667114a227c57e8b2d064e17a407080ed081a314c49940e5806a032437f87031332002c0a7805101aa0bdc2ce80190dde29c437a8a3f01ea2edc41687f1154e184c564889f17de1c9c206865b0bea0934123823d12ae212433785c314da0d3c3aa82768193002c0a78051006a035417b859d003216b40648a6702b629ec0728a43176e1fc45538ac9113e35fc3df8a1114ea32d4288864709a2174c2a3872b0cb619cc372830b12b50396072815b0192014401a8a6f0e1a2674473800b029e035417b859d0032137c284831f09fe140c16e81410eaa1aa432384d10156073c2b085d281cb))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe341bb89371376380411b82910a0a13fc0d181330b461ce443988c90c2209d41228be88523013401a899d0e1e29443868a6f086210dc508862309721044191881f089509de34c895a83db0d2c118866b16420bcc19281df03da07943f78aa70fba2abc40582b30bde102c1da424d83ca2cd407c855505ea0bbc19387f1154e1f14564880b033213a41f6848f00622ac20e7c65b0d1e1a0446485a309fe10c421b8a110c4612e42088b9e82cb08dc3bd4057809a00d44ce870f14a21c34537800b1222014437780570a2a1dbc352862b09ee1d1202bc04d006a26743878a5100162444028805714ba327c0b2824d047a21ca0b2c00b009a24444738035133a1c3453780510c5e32c43878a5100ae29742ce8503026e02ac03780ad09fe1cd465a86ef14f627541a586f51486171c49b838f11ca27dc51681651c6a0c9c01980e90372256c337822b0e4e0b244528811081635444c741b9861209f4302874482cb02b437a8a430e1a29bc47289f7145a1fa455382411016227c20582c50e4e1ca46858dbb0be619bc2a7895b16360c240dc88971bbd015e02686f5148627543778a7b071e01440058911006a26743868a6f0e1e29443178cb106962bec02b88a481a71a3433f88c8809b00d4028800b009a388c75580c10dd23adc06986eb0dce2e0c75e8c57069e2bac6ab81ef1d89034e3748eb70ea21d1c7628c5701a62bac0f786eb1d79034e3a38c57071e1d3c752800b01823aac3748eb70f7e22843e6889f165a229433380d30696266472a8615045217a470c840d05d2280464740d380ea192457e851b064a015c1148b651c31030671988f6809b00d40288735001618e402688fb1b52146c37586e70dd21c844e489d7139e1d3c6e28e870b8a3b6a026c639006a0144148804d01a61ba4060851b0e41030606980c1009a002c48588ff0dce244c375890503de1044484859d0e761a9448787bf0cce073a069c0c1009a13c431c85f70e6a1d3c3a887470dd209dc28d86eb04260d2c65883fd00ae229406982870f7e3b5a069cafb01a5015e02b881115fa0c9c19280e1045210a40ec83f305d20a0c0378165086510a60b68173026e01bc055440b87960bbc1f540d38696290451e8a05142e277c46787bf0cce188c25c81a7114a350c6168229046608bc408869705d20bd41778d6f0c0e1824141877f04be01a43bb80d308150ff63ae89fb11d228c45098a6914ee3b1c25c862308222ec4119822f193603a41648781103210d45cf844b0cba207c1dccab3155a2a3213bc00b1226242448588ff03de38a2060c04d0c72145c390804d086e2c6437386e90a2e18e437585c4809b18e400582c10dce2e8c13b86eb1d6a3bc406086e90e423acc2968b0d03de013410940c18dd63bc413b8eb50dce2e8c39a8751018207bc3748eb284ef18e400582c10dce2e8c5c180750a5e1bac5a9874f0dd23bc47548eb30f7e32c44528afd04ee0d2c45d83b9189e26521dcc00b0582038407c8de502e6318c1d0c1fd015509de00582c10b8e0c9c63180e104ee37940b7805301550b0673488f6852318e401a80510e6a002c1c7829105821ba43738913142629a428d86eb0e421dc43a7875d082229dc25c86230646207c22584310347068c3034323955a2d2c27383230bd90b0631c800b0dd2145c21b86e712262bc403a8c3f0dd62d4c2328495134e09cc58c84dc85231b9c72142878e9e1d4452d41a7864a069c553880b113e35bc39384af0e5108de14c8658834f0c946198aa703be07b4405889f07d61c9c3948dbb079619b463f4143802e050a0d1c73909fd03066dc804d8e1e292201ac051009a2754005891117da002c48888e705ee09940ad80c114ba00d453d838f034e04d4098836900de082c160823712b629d43378727114a227c57e8b2d065603840b985210a56290c508843913ca0a4201ac0c114ba002c48882f702b609944738035034e04d40988369015a01bc10582c1046e256c53a82f3050e148429581631486284421c875b0346299c311866b0822310c3ed80f900f20ee449b428791ce002c48882f7034e04d41b4806f046e29d413281310582256c10580a502b60c6c0b980e106561fbc5578287142210e43ad8a670de2279452142878e9618ec2698db50aee15bc08c40c18016244417b815b04ca294447388e513ee28b40d380c1023a04d40988a7b06d20e3c056806f0582256c11b8a7505e60e843378b510c760ff43938b6d019e2cbc44c88a5113e2da42a98c4f108a1f7c5d48a6701f603e407482ad09c6103420b846100fe10c43cc879509ea1ddc2c882870f390ff6132806f0582256c31d889b16da033c53a8b6908ce19bc533840d166e1c9a0adc265068a08a4132813106d201bc1608e0512b618bc1188a668183002c48882f7006a0994473815b034e04d4098816906d20b044ad80c1074229d411bc30315210306005891104ca04c40b482c112b602b40b38163006a18ec597823711362db41408a7516d20ba406041a799460bda0adc2f704ca002c488836907fa01bc50884390eb6299c0d386f1148610442f6886510c62bf4564832b17fa03840ad893687fb002c48882f704ca0da431d80750502033c065846702e6103407086f106562dec52140c18182299c33583b915aa24da1dcc8e513ee28b40c8877b035a06d40ba83af1376) (ReplayFast.packedGroup 6 0xd402a8a7c80af03840b54055806a002c4888709133a1c1c040405180de05c2026c20903ee02aa01ac033001600d4028804d00aa015c2968d3b041a01c4755859d1aae176c22a834e80e3083469d8c0d0d25015e019803500aa014437580570a363abc738851b0a5e2b4c75586e90dce0d0c7568e9900a6059c09a8a3307fe0c14758405780aa002c028804d0dd61b9c39086e900ae3adc75e8ec518ae2e0c5758a330c8a3a9202bccdf06861cf41a0873f027204d417285a90156120c10486850da20ffa02ac00b00a201346ae8b8d001601446ae80c1009a24246e3800b0dd62414373872112261ba4485864911fe28cc322890e80a3015c02a851b00a1015631c86e700ae015437586e90e4234ec5ba8dd9161a181c34b8c131d522e8c7598eb51de2188c33384111b4a3a7a02bc6e900aa002c48580570c721bac48286e70e42244c28985170256242447f86a50aa639b448740578016304c160405580161ba402a86eb00a2144c28d85171212229c485890511fe1b9c4898a33121e18c412940558016053c70f80511bb21a9a028c6390e4100d6019800b0ea600d4026c2cb001e2fb40bd4035801600cc3a9875f0eca1d9c1eb86e9006a013428d850d121e01c4489404d9c3e3994028852f0a4e2b743838a3918e6292c5198a06806b00cc0058765006a0134717890f0e1232944cd404d806a1ba400587530ebe1d943b386eb0e32015c0388ca51c1a0154058870914d6013450a40b1932e262c519899080e3229c4858909120a179451988fe80af002c53f89130e1232944cf4055932a1c24530404d9466291a01ac3d7006a39fc71740358ece1d4c02880350ebe002c70f814f0dd21d94375871919be013409340519a7a2982026c00b1c3e0824732804d0e0e291c6278add01c201c40b9404d8016387c1048a391496154c5198729140e22940388afd02e603841958229062500d63a9875f1cca002c70f814f07060e5c1e7834100aa049c1048aa118ce1c1c4a840338016014439a8035009a28b44fb88e511ce24444ea899d0e1a1c3c5378a5100ae00cc28785190a2a290c5088a5d018a299c0588a75039e38fa058c4110e1e0d2c38680b0818b01340058911006a26743878a510066145452e85191422143c52180570e1a29bc4ea80510dde031453d855315f62c344518a7510ae12e447e85ae82571cec27b8606818b0e3c4b7403380ae013401a899d0e1e29443868a6f13aa0d2c005891111ce01440198a5d0b3a031453d873b0a061aac356813703f202ac2ed8c6d099a23242b28269126e171c52140c58b3a239c0d886ab0d5a07e40628c6c8067015c0268035133a1c345378051006607b2069c635153503262d1873a806701344ea81a314f6059402b8035133a1c3c528870d14de0d2c028831b0d6a00cc5338df90df62fe45088623097230746a14033809a27540b288e5145a27dc0d18a7b006a26741a581a70452015c3878a510e1a29bc00588e700a20e0437a87291486226445285c70fea204457e89370fa6102c6b783270f3e1dfc01980e90f620b24095822b043618bc658895b067a032439f83c50b4e26ec59180aa8193013401a899d0e1e294402b80510192034a0d1c057009a00d44ce870d14de01440d181ed961a29d20e7c04d006a2674386863514dd068e02686f114861bbc533816500ae00d44ce870f14a21c3453789d506962394516805103da256c1268ce7039e24dc1df877b0e65059602b804d006a26743878a510e1a29bc4ea805106ea0e3c1c6838b06ee2d8c53d893712b626ec52186ef14ce059434481cf14e905960b2873280af013401a899d0e1e29444ea834b0e1a002c48888e513ee28b4028873500ae299c0d1850f0a3214545218a1114ba10440f78a7b0e9229d4058c623097202c454e8aad16960c8c71a832709c617a44ee822f01d21d8a058c00b103e214c2258451086a2eec40e881b0f26212c02f809108fa235405841a3809a015c5338035133a1c3c528870d14de27541a580510e6a0c6c0d18a5d196a16743a5875514f637e41c787bf114a227c57e8b2d064e038411b8a110c4617a437d840d09de158446e86ab0e8908de0268035133a1c34537863b009a01440d18a5d0e9629ec39a8cb500ae00d44ce870f14a21c3453789d50696002c488843700ea2fe430d85991152269c21188c88347013402b8a67006a26743878a510e1a29bc4ea834b00162444028831b0b5a068c53d876f0df60e3c352863518f630dc3048277133a1c34537825f0c6a1a942d6870f14a2275418582370dbe12cc13a8937021206e4122826f10e60a46099816e84eb0794632855b1146215c15b85b4837304240dc84d90af635c20dcc06f03fa06e427e816c846f1c3453786a50e1e2944345867d119208ce2d187448347013402b8a67006a26744ea88e5145a01443a48a750346256c1c581ec834701343788a4300a21d2453a872f0e62015c5338035133a1c3c528870d14de27541a5800b1222239451682a3046e093449b82330a0a13fc0d181330e72184412f827504e2356c4394233809a00d44ce870f14a21c3453789d5069623944fb8a2d086210dc5088623097210445d88c9b08962e7c119822f01d2207c32e8781077108de02686f1148601443a48a750e5e1cc402b8a67006a26743878a510e1a29bc4ea800b1222)) (q (ReplayFast.packedGroup 6 0x3565bb897f072624f205bcb8112c60de449e4081899221a202fcd6d022e25fa02bc0ff021621ca02acba9184900d607e8105109d00ce11d824910e5002e01986ff006a1c4c17b800b121a1c0c5f68998806b00cc381800b006a017c6098cb711ee167428a80b70856266c02a8759041a1dac2ed849717aa136a02ac0330e06304c4c28359006a32dc00588f7016e262c02f85150b3a22ec35a862700aa015c4c882130e9606c4040882d0d5a03e40fc891b0aee31b202bcc1300661c0c02a8997130a0d64378899f1c062f4202ac0330e06304c4c28035196e002c47b80b71316189c1ac805f0a2a167445d862f00ae32c40fc86ef133e1bd44c88717105a22244488ab90f9e1ca427f854709c210c402a85d481632f541b4405f806a00cc381800b182632dc47b80b701d2017c4cd87570d4a0c5431a83e707fd017e0198703182600d465b800b11ee02dc4c580ed132e1894074899500be267c0588667097203543938d43185a227c450869705d2208459687cd195608a4118893f01f6049c0a786111b0609e20a7c50f1176098c301804d0a0a10a4099810d10dd049e12f8ba71b06184207dc50f117610ec141825f04c601a4026886f020210a206ac5cf01a903b607480330e06304c65b80350c5e03b44cd87570d4a0c5467586dd019219e45b340ed80661c0c01a8c13001623dc02f899f01d222ec3178cb1009a03b44ca8cb7016e262c25c86270dea26442a9862f016e262c45d87291986227c07088211752049c271840d01f6181c34b8d430cb619bc420893e81f710c427d844f00b205aa076c375072e335449f40e980661c0c60980ed01d2265a076c0330e06304c4c2835900be380c4ca8035196e002c47b80b71316267c31281ef17a21c5c54f89911336224c444893f0a1e1a9431a8afd15720c2c1928c650e4e08a448d865b18f606e436f40e980661c0c609898506b2017c7018995006a32dc00588f7016e262c4cf80e90e2e189c4cd86a50dea264457d8553113e228c5d4885709c6111415b85ae81d300cc381888915721bd457d899080bf00cc3818c13006a32dc00588f71176017c4c2874d01d10306060873e80bf304c0198703006a32dc6ed899b001623dc05b898b132a017c377899680bf00cc31283590e2e22245a589dd11221f3c449881100161c0c38086ff09721bc44c8841106461f4c02f40b78a3210dc03a863b0c3622a4232849516ce168c27f405f8896114421a8c7100bd020601a874b00661c0c1c6838b06ee02042ce873b0d561ab45dc88bb123616c40fc85d681031d2c380892d12a226c42bb80b91cce383c347889480af1bbc70140558966112a01ac0330dfa002c48a870114aa32946034033801600d44888057006a02dc4ce870f14a200cc473800b1222020402a80e99bda013407440b7806a00cc473800b1222020402a8ded009a02da074c3ff0e7e169c2de40c18b4e02aa05bc3ff068604d42de4081806a29f4005803512221c24076899c80ab002c01a891100aa015e17b8a6f0e1a2fb44ce4055801600d448888e7006601543ac87570e9a297453a8a7b0182137c02b8a671466284403a863b010226743878a51163e10dc5b5861b134e04dc02185bd050502061328aff0501015e01a803300aa1d6452e874d14f603042a9800b1222015c0ff893701f20e646614057806a00cc02a875914ba1d3453d80c10aa61d5c53a800b1222239c040815b0a32284402b84fb02c605a409b8133029e1ca4661889f01f22ea449b84e3081a18bc658875b0156097c1a6887280af058425c8553001600d4488803302ca1ca46618899113e228445180fb01f203a41208ba90f9a215c49b84e316fa16bc206858900ae00d44ce800b1222239c47289f7145a18bc0348cb100de02ac0eb817502fe060443989bb0432097c11e83630eee2c0c2fa83d10d2e196c05b416586ea0e0c1cc89bb126e160c0a785a7172105860058035194a24420adc05500661d6401a874d14f603040408a5d0aa6002c488815b01c2058409b8133029e330a0b0c055006a00cc3ac8a5d0e9a29ec060808102b603842a9800b12220694661837507060e5c1cc89bb12b624dc700858310e5056e01a800b1222239c093c62f196210a2040c4df006a2974005891114a21c3c4ce81270a6202040b183428103049c019803514a21c3c4ce800b12220d0c0988169026a0204213814f189e03e449b834d06d1053e1ba8383072e0e641fb89bb12b605f449b4127806a2944387899d001624441a181310102049c0b980e1020a313c1cc8936824f018c16e40c1806a00cc02a874d14f61d5c53a875914ba002c48888e7148603045338df9024e143c0a781d9041207fc0fb83f5126e02ac2ad86ad0e4a227c4518b2d10ae098c3078a110972188c2da85eb0b1208a45f58502829f00d4019800b1222143c5f6899d14ce239c17c8727113222941208afd029e03840868101064e2a04439833912b6097c6438ba7060e0c7415f89bb02c20d842828503050a17fc2d383470155053e28788e702da10a435682630c2213f43a24127806a002c488803314a21c3c4ce8127025708241b44127806a2944387899d14ce290c53a800b122200cc0938b2f1422188c2f1815b188a1c9a093c3430262020408680c580d205ca060c035064102064398267068101c624d858080ab) (ReplayFast.packedGroup 6 0x177416a85e1898e0fca2eec35d15ee07142af85af0e060ee429ecabd07e50ee62af80ef07aa200c70a87b919c6057c05985cc800300041ae84fa8003000416a83cb09f60fcc4058b0510122ae455a89250e4e1874070810f0f0a178437b83b88003000427d45019ba6214c6c7440388a22f5c58d855d0ce21cb2004cdb113c5001e2a7853c8003187c2d78001038a05645f287b90f762ab455c8dd310161c041f9872709ce1ae42f0862e8003187c1af85af0e060f544008803100a209430e85010b9a00040038009116222b4081810f1c02100a280c50107e61e1455a86ff1012202c20285dd19862ae43dd855d0e4e057c41885e100ba36ec31445018bce0ba4059815f0f722f8c5568ab91c2a224466384510aba24943be86ff0e4e3394081864d17ae186c32d8baf0a0234e230fc61f09f518de47288ed11ae37245c688d289f71bb427d461d8dfe179c30e462f8dee292c5358d15171a295a316c755171918ae2ae8dca8c3f03842f386ff0e061876725861b927e304c4ab4611874e0cd42c1845e83731bdc684418b8dee2172046c577037100460088085011a02ac0c5892282af0044045824f02ad06e63b08236804738040c08185004600440dc8e6089bb13744bd45fd872a17f2126c24d07262e52307c8c5104517d632385f489bb1d8448c84dd1279181e4bc843712e5180e379897a8bfb0e344bf45fb8a9e138a1a5c34b1abe1ccc34489f919ca245a2fac07516e117ce4d883a7125917c6005897e8bdb179c48c83ab1279179e1d383a5122d179600589708bc719dc33288308bbb153c66145db9486002c37c897c8a1f328c1328635027e15440198e048743256c49b83a10a1d17461eb842c8b9f0e4c49f4043808610222e3c00b12f9137634484dc8b8b002c47a45c38df2290a22fc24908bd16ee00589628427084c12288688b6b212c3c880608b6314441a745af80161c1438485af1cde25822d7c6fd0e12366c37e87050dda238a2ccc13f17351606005857d9c92244220cc43b06690efe3358566814f029c48c43ad883213aa0f6c62103d90d2e1d783ad122d0a3e175828e807311e401c42138de6084a024c04906950d6e1ad8cd2864b18ec2be412787ae049a147c393064900e6051803884270efc14740e9999203a20f4c1e904250e5e30e8a36848f0e5c123434b815e0d2a227c6ed089d073e00d81ce8afb146430d41278322049a2bdc39518c9081e1d982068ae70d5c50c40ed820e03b202fc3d700bd15be1d88e4a8acf1bcc0f643a980de09e20f7c3a903dd15460298141015515060f080ef02b1143e1d5850e8a6332e4650894a8a4f079c17a83f08a4313840ac450f9c02239c672836b0b060a4c14c887303ea143c464451d96ce143e04584ba8a030e9412183350dee2f7c42e44fd8dee299a27dc937074e256c1d08e4a889f090c1d28c8700ae0cd2219c44f086513de2ba8bf089df03cc276c06102b913a632d86da87fb076c1fe44e58ae61a3c39944dd8aee0efc39944db80c6034226ccc371425135e0ed8d02873b24e4081839c89a710142f444d189821b0a264cc2302b1131e55d8454897b005c25dc575036905fe3238303096e098413d413b827605fa25bc6470606384c05544b18b0600ca257c25d04f500665ef801888fb188c23e44ad9752139a24dc4b3191d125e37689108917262c1a98a1081db03f4076447f8dda29ba23ec4110cce35142f8445f847621fa22bc243062511561ca8aee88a7157441144518a9e1ca2186c4830619075e1d481d6889f2c2421dc2430476092441444339612337c19a810702160d0c1a0836d06d604d4112847f031910c63768a5c88531bdc52b4427893a01121fec1e70f3d0a3e1b68ce9116e062441d828f13e10e761ce893887eb1bcc4de43e792260d7453d43d193d224da1d0c95b074224da1e7c04b19190ef621184a0877324c44aa8e0110650ed609f8502874338044f4439d821e21fa1ccc41119050e0e42b8d9487030a14156434d8206043c01142139016203c3dd88570426057a1a5c0271b150d1e270841b1182057a19ec39d0ffa20c219cc57f064f1a1c39940b589d616e40af80b519c2111c26180610f2620e2192cdd51c810c8e41d8311112d094e31c82528643154425b85b8863b0b243c7806085ff35bc17f4313820e38b2182cc6b14f90bfe71e8da0848f091c56c42f988460112172c6f7132d0b7637680d48597380443442c58c4619ac25c88ae858302ec2dc42bf8de62592159c6f312e509de379897c8473091411c886e84eb08ec6a9426983ca0e441f6426783ca0e541f6420d83ca156c106424d92ba0df44a04237877e27f209bc1370a0108ae1de83bf1279086e4d3804308c5084e05a85b8841b0e5455f4071811606d40d580450a8201c2104c0ff026205ba0ffc64516dd01560f2805483f3184c14141f784ca18bc5b48b6c83df0eb449e41ed8dde25da0ebc3a512b9049e1bd8126839f08e413c81b985f6069e18480aa834b1bcc52940558aaa01545fe417f82fe037a0d1c37b06ee24620bec973071a24b20bdc6f314bd05b611d824910d9059611d8249109d058e0b18a0d0c4a298a0b1c61f0c2e2c5a0b0c06f03fa05aa0adc1f10741055e17f82d0829f0d24112836a824f029c4b14117871a245a07dc1e502ad03b6082886881d316cc24585491045))) (q (q (ReplayFast.packedGroup 6 0x2e343a2875505c6195c15d801b004202ac2438575011213340da85d501c2144404f8717112622243ef8aad1572331c2288dd510621e6c3178096813f1bdc2bc40998e06000a049c9e311a62c6a03fc55d0825000e00081e1000613ea017ca6112be24ec16f829919ca160c1878029105d001e3768006805315d404789e0800f0e8452e4003854600041f081eb03ce076c0f0835f0b5e052400180ad0cde001c04c8bd30e4e0b6416d866f1132229444f88a1108a1f7c5d487cd055e0ab436186c1005e123403f87950f2e204c41b8029012634fc27384410b26052c27a400782920a8c056866f06be18dc0ac800917a60db40ba80070e4d025e15782ad005e01fa003c2d905b619bc44c88a51142228c3ef87cd055e0ab4361802f091a01fc3ca88130b2a001c3288772800700041f083cb0e1e16bc0f081eb03ce076c31b84d707fa18dc3d385cd109a165404b866f02b200241b6836b02ea0a1406b800308a2375431588228007000c337809f10ea229445087df0f9a0abc6c5846d0aba123454786c30bf21a7a04bc63705460ac404b83ad06da0dac10f8175050a086406b85e308a2001c45140d781ae11446ea84530e59035e44c88a501ae1f7c3bb82af005e0ab20e0c0ef189d00060a485af00020d7408d8d7d002906de15d873c8343195c6ac401583420dac00a8341044a11aa0d0c3a71276045449b411b86ba0d442e8899c8127024c16d84d08053024c16d86c30d821114260401586760cd2000c0150bc200541af85af05aa00043818af7038a0ee2000c001002a157c014811b038a2bda014c55f01de22943e381990556373a00ac001002a0fcc4048ab91d4200a2004c9f713ce00244ff415986be0e9c2f9893b125e36c449b403b807629720aaccb5171a2942024c99d0552264a014c001002a0fcc4048ab908a2203c42b880b0f762ab401482a30b5e0ac40248ce302aa154c7138dd31b1e367417385e301e616243c0836b04320aec3a283ac82ab13c42d781490e1e0552024c01507e620240148001054616bc0a480491a9202b61d6843102aa0aa465a8b8c809300541f988091a920f341e585af0052000400a83f310122ae4406872905620dac15183ad043e0a6c00d836d0a8e070405680ab0302072c497892d0e2a24da00ac02900020a8c1af85af02920bcc17882d500920054278811302ab0ac41b6836b1c220eb4111825b044a0d246cd40158092000416a82f105e60ba401482a306be16bc0ac801502272bec45288a30f16215c67187e51b1d0056158835f09be052431b83ad08620db41b58bd3044606dc0e280e101b6096c00a801b05360a7408980ab031206840cd8021099a034402c81551c2a1ee212dc2bb04b60f420acc2b105aa0a8c1af85470aa618dc1d68bd3036e0714111844908620db406d80e106d60a8c26f814902b21ee455687270cb610a415d82e30cae005400d80ab022633940d08021099a2f0c250446b8dda0f42224c2a3075a088c07084c884470ac41b5821f04460cd210fc2b1043e0daa19dc6ed060b12c449b404980020b5417882f3005216bc1e6830502361c3c19d80488237114408d84138cee1cb219dc8a511461e2c42b8ce31b1e16e43d388511072165c2358d3f0986111c19d815c85630e9c37689368093228c31b85dd0c3e1e9c1b6885102ea165400385e30091096e143873c80930eb42ee836b0c3e18dc44f8ba9114a0124158825a875b1bb453e42b181e60eb212dc8990bba0db40ba80d706d618dc3cf861f05460b2410c821f8576087a024c2850f3e1f7c3c582a3009203cc4d48d8b0432096c1584305879a000416a82f105e600a42d7854f0aba046c450870f0383154c31b87a710ee15742a785530bba187c1b588310bc60a140e042a9850e2e32024c285054605640af8049056200ac594821904b708b415d8305043f1bb465a873c83831eac386869c8237025c14780998dda239204bc6ed13ed012e3768a50805300042d7802901320b541f98ab51012202c3808aad15721eec393872915f619bc33b86731baa1144329861f02be139c415802d08923342014c0010b5e00a41f987031012202c3808ab90f761c9c3948afb0cde338c228835f0c3e178c40283d5038a194c0ac402980020d7c2d782f305e21c0c0258899114a227c451878b0fbe2ea4582885719c624945e983a70dfe1c040e081c50392001c0ae81591b2a00a407080e70c3e025c2ae867709c6123c08d409786d60a1404b86650552178c55587a90fae096a04bc36b050a1874328869d10e21e5c307404b8e523754228835f0aba012c04b81c1038a1c042ae85531baa11442ee861f06d611cc41882850faa21ac329815917ca1edc3dc8aad0dfe1c9c3d084e704b619cc154821f082618a2329c55d0aa6114407380f31baa0a8c2ee836b0c3e20ac3bb821905761c9c3398c61085319cc3178cc5085118be37b87888c3f279c4ff89e30c5a27ca30ec7730f2a183e03f811a8bbb0d7c1d385f3127624d4316892e82370dac14282b104520cd2025c3d517a6183c3ff400186be16bc0a4800101de157c2ee804b0166115445287c7032a05d45cb40b392be04544ad404b800202cc404804b05aa0fca059c55f01de046a025c001004f178457b804b0abe03bc22a88a5113e1e2c3e38ba902be066427580b3004e123c55845dd86ba) (ReplayFast.packedGroup 6 0x1263aa873d0d4a16b404f80488127286c04940d786062b1a04fc70b133102661c7897d12c236c467c400d801a1d545c6873d0d4a3aaa006ca75133636c47534005914a2bf43878bb712e5000600085af013200144df83c501ad001604c87130e460f5c06d815506fa0f1c1e48005001a1dbc39f8589013e07ac5e5400d86fa1ad400688931112204455c84510e52154c2ae8a1f13ce349c46b815712a6345c089cbdf0486343419a400d86ba1c5c04f8afb03d6154c0c588a5113e228c589878b1752215c2538ce309c616e424484450176305a002c37d06ba044c00281e7001a2f4410f8889157211446dd862b0371003637f8158800b044c1be835d000a068455a4005800a1c4c03f400582260df41ae821f112622243c58ab91a4e1ca4393855d19c600145148bd10dee288a002c8910f9e222455c88930f1613c419b835d04460bd40a586b90d761e742038005001a10143c683cf089613b2111c45113e624d41478d1917be0d0c1a6813f0831087e1ae87170343304c37b8a8882b3304c53641138e261d545c6873d0d4a0bda048c1eb06ba16bc0c582d502b20244089418b86ba35ca0acc55303d60d742d78bd31c2a202442982c11aed055600080db1b3e0262090c7550e7e1cf42d0812081b70264389872307ae055406d837d078a26540f585530dfe2c4c4cc85890e7e1d14352876e81b7036c04c41558132055465b415786ba37541478d1b1635055604c835d171a1d5406d837d078a266c5e882e482970d74449888910222ae40a1c4511b7618ac58d8bdb1a35036e0008de0813302642d783ac813300044dd83c50dda26ec04c8d63126d02664ce89bb06fa1c8c1eb809914ba07ac2a98b130b121cfc3a2876f0d9e1b5435286a9018f0bdc056c8e7003227d412484aa813326744dd803b00e30eec0c880710486040c19a403b86fa16bc01d807f98260bda01dc95b0b5a13c401d81550d2e19bc179872711421f343608c1314de185427e407180662f7c008c3d10669001e0d48033066a043c00c40018002001c3768a2c800f0004238846f08d2027404d809506ba001c50f81eb1992214c55c870315f615ec1ba8393124e02644a240078b5e28d43808a1b08e211bc234809d0136025425484a30b3a2e343a287551452001c4a28011172e249c0ba81e1072a03bc2af81950f8a228c22a4011919a0e9c672858306da0dac0c082e30cae02ac0fa82df010e348c25e8806800f0e4c179866f0d8638e443c40038a862c72000c0030aa600041c9839507ba0f641ba85af06da0dac00388ef12be24ec16f8299052633942c18181105e0c3c055810f0116093c0388a790dda29f4571807f1429001e000837506d60db400185ad07260e541ee83d90e460f5c003891705be0a6414986ed126e249444888571b1e16243a2873f0ede1b2c36a8011108e036c7254011849e00441684029872613ea003c00107260e541ee83d906ea00a4003809989f60b7c1b681810b06020c2c184188107038469c8cdf03160d0c1a08333023a2f94310825902fe0d3203fc06705f101c63458156808f1bb4439402980020dd41b5800307260f64003893f005208941a0402986da060466f80290156160c1b585ad0e46137c1eb82bb10520a7c3a2873d021e020c66d847b0b121bb40da8d9512b61dbc12880cd10aa1b7c5828c0880530dac1708340800f00043818393072a13ea001c00107260e541ba85af06d6000c4778a6112be24ec16f8299052633942c1882f061e07d4014400380020dd41b5836d07260e540a48003000e245c48d892f05320a4c0a18046800f0dd41c983950b06001c4a982df1a1a3224441400786ea160c672836b06da0e4c1ca84df0292001c16f82990526006c01784f1008f38441a1402f99be07d4038401b917607d4063400786ea0dac1b6893f19be001c2788e1106920b840fa80ac800f0dd4023836a800700041c983950e06001a000c5af000207640f081eb0006179c1b5802f0b5e00040ec81e103d6000c2f3836d03ce076c1af81490132006c5e982d300fe13c4708814b0686246a0a7c745177a2c720a5c5e706d633942c180ad05be0a641a180c7932a34e428e886e815b0db40c0858306d6254c49f8cdf0692053c05581a1015a20a203fc1d903c207ac2f3836b09be01c45c48917123624b414c814280e3179c1b5836d0e4633942c18181008e0b7c14c807f19be20ec043814b1a1a220c0da824f19ae01c406388968297179c672858306da060416f836b053201fc66f883b010e050c4278895021e12ea0a1c59d171a1d143aa809798261a1203fc995028634e427b404792a6254449f859d0e8a06841a0401b8bce0dac02388b1115a235c16f8299107633942c186af010e043c25e400380061c04001800107be0f840f581e703b607841af85af0132006c1d385dd124222b4492866f17a6224c44482d90fbe2ae42288dd500fe025a00dc099000616bc00d80d79252268200dc36b050a0264001800107be0f840f581e703b607840ec85af00362e24490892d124a2e3444988890eaa1f7c55c893508a2375403f866f012f20c43cd809680370dac1b682a306be05242c181810036264c4698a491c22337c5e9814f05a60aec42780ab015b1d1439e810f010616fc0da401b8036265404fc6ff1d21006e1b6818119ca0dac14282a30b3a)) (q (ReplayFast.packedGroup 6 0xa841a441c580720f1404b8001034b05544cf41a18dfe29c204bc00112fe1bb453d4039807200042d7809712fe25b445a897312c62e3c4ba80db12fa06844b08153112620443c587d31d8235dc0f7893d05aa0b7c5e981c50a8224642c182128343025c0c5c12d01b70004463409780020fd401c818b01b61bcc0008a5f03d6025c0eb83a71d8224e440580ef0f760af204bc36b0dda1ad41eb876f012e1cf20c5c6f3031506562e6884d1872057c2cb8d89118200b4273418b8002267c376818a81b700040d28db1171a036c3a58a7b02ab1bfc74440978cae0b8c04b40db800236c45c6874b013f29ec04cc703133d00e60008099013e00e406d413f8aaa065201cc001000a055409f874f007104fe000813f01c203bc0fc897f12321d241d78ce503421cf20fcc6f30c2224e209fc001027e25fc4be81bd9bb605ee37f8978827f00040bd86f303d6337c0008a7b18a20d0c5ef858519da047409f887f06062f9422f806503f1027e000809f01b7180c53b409f8002001406d874f0e7e1cf42d185a70d521a8c376874f12fe22dc4f880ab0d0e027a0d0c6a3067227c20c5c70314f5055664c89bc81b7000469980db025b1c0c4be40db80021c0c5c3409987462e34002c2b314a500062d78001000a019e0058980804f052408a40058016009c06d8001029225b44ba81eb0aa600141be83c70792313c589872901e6162445288a30e7e1e2c42b80670e9e25ec6078b5f11820454279815c80cf000406d89750aa607ac002837d1626162439f872307ae25f40c5876e800b000406d8975004e13c4002814912c6019c048809906ea393a04cc97b0aa607ac0a48115068604747088af706da17b4179866f16290246380897c80cf0004013809112fa1d3c04c40278016009a01cc6451b8e1c82013c0010292055400080db12ea154c0f58973116a25b4002833709be05240d080391c0e009c1be83c707921ca4452889f114620443c58ba910ae35dc3e98d9d0dae303c1e7879109de3002013c0010292036c26f8973034200e4703871312ea154c0f588b7000a1c8c4dd802706ea0e5406a836d19d22e7416f8919031206040c289f1015621a40968d8f0b72303c2c484b312d61d14211806712d21a12096c001072a246438989bb06ea0db40c088b70e4603545ce80ab031233a44f88487030a0b7c43481eb12ce25b419b885b10a61e2c10f812d01c2021c03281bc825b154c5568d9d180230e469a812d0cbe1e0a10fc0d50e2626ec1ba836d030222dc5ce80ab010e061416f8869031233a44f881c502b205740708059037b2234122842717d1009e000814901b6137c4b981a10072381c4ba855303d600140de85890e8a009c29e41bd8aa607ac6ca850110b6214c07080ef10222ae448c8d771d821cb42cc82e9127a17b432d8e61059500e600080db12ea154c0f588b70e9e1cfc39e82b90b12168c2d386a313e200e41be8b128073133c000874f0e7e162438980db12ea22dc39189bb037a0dd41ca80d506d60db448c8e010d160c8c0c2803910d106f66ca88531572154c00088b70e5a196c06b41a18002036c4ba80050e46137c1eb814912fa062c703876f02a61cfc44885890705062e00080db12ea154c0f5809106fa2c4c37f85891bd625e2048c00101b625d445a896d116e001419b872312c602441ba839501aa0dac1b6891919d220ec7008189030a27c41888869099e1a2c01c889681b7002c06d41578ea2055c1294159837a382a0abc64916a505561ae811512f901264be8db10e7a01244b9414b8e02054a06dc0db029600120a9c7170dfe1884313897912ee25ac30389028297000437f8e6e82871c044b94027800225ec4b682d505e6009c0a140db800225f46d880db0009050e4bd82f3127a17b46098b9d19d21a1206dcd8d12e5026639e80498d4a3242002c00100121c0c0008005078e0f241e2896118062a9c44f80f5028622e44c3898d06fa0f5c0a48153189611442ae80491b762f6c6838b1a809301244cd4005800226ec00280db02860f2c1e6809907b60f7439180d5071e0e5448c837505be160c434802512ea154c0a183d70292054c26f814b1c0e05542a988b512da16bc44f88a31752215c6c785b906422d7c607858909661e9c3a28851102e1a5c387896b12e6165c28b85fb081a107c58586130c2a181c22e41558e4a199c22d414b871e154c45b874f0e7e1cf42c486a30d523654387885312e62ae42d185a70e4a27c4055865b013d0266000800502860f341e583d70292054c04c814b0ae62edc50f89e711ae2a9c405889f1b7618ac2288bdb1a3634720a5c099000200140a183cb01b626ec1eb814902a625b44ba81eb0aa61ca445288a31022215c6bb8ec1181e0ba449e802712d624642f686491c02160c434806d0441026600080050132050e4b085731329026600080050131036e4be857314b902660a483d702a6137c703809902920f5c0a984df1c0e15cc5db8a5d11b22a9c143889f0e7e1cf438787270d461aa4524865b0b46169c35880ab013f133c06b409992fa25d43a7800d83d6154c510400580020264006800107ae05240a980050013002c4b0400580020f2c1e680050ea227dc4728a2d12fa2edc553880b113e050a002c5ad171a00146dd862b08a21c9c38785af0c6e00244b98a1b012622745db81e70fd5) (ReplayFast.packedGroup 6 0x24e452f895d0776021c1218335058e0b441ce86550d220a5404440db8dda1bcc0748a7b0dee29a4000812914be07ac1f686ff101629c458286a501b61c5a094c42b034103a637b86ed0de604a4074815702b2296c4f38a1f11ae295c0c5c6210315055e0008df914ba07ac2a98dad07d903a609486f709e2167407481570dfe076c2008bd113e628a40a68a0e83b729b45448a2511be27bc0c5c2130e2d055e53288db13d6288c10986ff0e2e298c200849081d3167437681290dee1bcc4728a2d13ee299c6fc8a7502ae03a453784011cbe2842074c6ed0252239451689f714ea055c37b86f31bf2299c2ce8b3b14221444281811d0c2a239451689f702ae17a420d8e5504522cec0c581db03ce03a4404818f95721efa074caf7126e27dc51688e500020fac17982ef01d223044ad88a507761e2c28f8334831700041f6880910162ae43dd85210e59055e0008865165a204444f818a82531bdc27886b50c5a04a40ac89e7143e295c37f8a59029a282469680a0829b056400084110c4a1c5c69f888b11262224448855d10222ae43e783ed17ae079c4158773103620d421a84c5089504a6376862d0002032e1e98a5c80a7093c3aa86410d52167421580530aa21bfc49981f5031e055a04fc6ed0de604a406586ed0de6027c2ce81e90dee1bb437984f1000209442fb8401029a15e438b88931112204455c83ed07d611440ed81e704b61c0c4cd414d91ca28b44fb8a671bf2267453a8a1100021044311828f1012207c1f6840b0a4e076c0278403089a227c0a684ac851f2d2c72f425183d21bdc1288a8900021c5c449888910222ae41f683eb08a2076c0f38ea504b736ec31582ef17a23422128c6ed04a226720f4c6f30dda04a431680ca8253056404f40cb995a2972063c97502b225fa048c0ef15cd00c652e8031025203bc0f0800107ae0524048876f01961404404858907de1d1460986cf05d20d5c4be8c51018d04a607781e100020fb44048129051e37a413b412981de00040f083ed10122ab43a58ae714f500c607781e1000216bc08d899d07da2024405880f0f862ab43dd8857055229d412d874b14ba15040af8b070aaa04a40f4813f038e066460784eb0a76165c01885b485531d243aa80ca819f1a9431a8303019e1b8a14ec80905372ab45a2428f94ba03bc0008a7b0196202413342879bda02aa127c1e10002093a12cc2590a0d096e0f0800104b61c0c127899e84b70784000824f14f509662d8850284a31c34537424f898e0fb20e5c1cb14a1052e0a5897c844b25f41f6880b160a1c0438b86ff12e6184c4bc86a5019227c413286a082af055c69285628447000451689f711ca29d46b08d6707da0fac2a7855d03b637045ed421792da22d44b3897d12f6052c109c001112622244088ab9031507be0ac81ee83f300242e341ef801625d2004c7030011075e005891883971c3c4ce41b3801625ca0d1c7031235064e5608726831f159455b408988f215d4044818e83170fb41f581db01d1056600083d282af15d467f40e98c5611445ed40cb94f6374c52e40398de6019a000c0390b5e000453f86f3007216bc03340af8e9208da011c9591312008c1b64039801600e41ae80af004f009c4be40af8292000401c80978de6024608a83e68073055c0488157012e25cc5c7897500720f741ba8001118e25f40c589610196068c48c8963072203bc2aa836d02ea06f44bd815311262224448878b0f8e2ab442b854102b2057c0c98b331b3a0c8401880af0f59032e0ab818b12c2000401c8375012e25cc463897d171e25d44b388b512da22dc1ee83db07ae07bc1af83c7079202dc3778977042625ec0a981ed11262224448888f0f16215c3e6832101d212fc065853704662c6c34b8c3481d31b142db8697056d032e4ba832116962ab41af814901d2075c070808f13e21a0432c817a811f15fc347808f036a0b340d981cb0196085a0ebc96d116a1e7c4b38c39129619a4326822913e21a3c16740e992da22d43cf896703f2075c070821f0c9a195c15b80e8843f27c4150808f17fe0d220ebcbe51872252c08e864d03ad084e3a482b90d120c4439e80a505f907be0ab818b12c2000404b88c712fa07bc42a8b050dfe054c4bc8ddb12f507be0ab809700720dd41ed83dd0b5e25cc5c789750002231c0c5896112c61bbc4bb8ce50b060dac0c8897d12ce22d44b681ef03f225ec3108153064222244478b4b0f9a087c10981c919ea16cc27085490bd20efc32e833c843f22dc16d82ed0d8a1b0449e84b30972196c16f8ca7152a25ac43483bd13e1084e1ee8bd307aa12fc5e088050b72197455941f98a8e15fc2d98d1313e1062e0ab818a83df1d2439f873d0b12195c2d989f10a8e0c9a0abc6f3012d05562598d46812f025c00081550002026404b40db8c26185c31284d914e1035e0ab8978807300e406b86f30123036c04841c58cae0b8c34240d780721c0404b4039838a0acc2d781c500720f141e483c7171e1bcc4b688b512ce25d44b081eb01ae036c4be81531126222444888110f162ab45a588570fa61e9c0f6885103de152455986ef0b2e25dc6c4865d068e17a20f7cae30b6636742cb83cf03de30e206bc8b712f61d246ed82b90e7e1cf44bc85a30d4627c406b86ff12f9035e267868701461d2445b80d683df057407988c083af)))) (q (q (q (ReplayFast.packedGroup 6 0xdd43a5857709ca02e42dd804986ee383c4f8403b800e006c011802f016e00ec1bb897b0e9208dc2bf856b13e21a8c39e403b800e006c011802f016e258c69489b90fc21d2411b88890a8e3a2a01cc9b306ee25d2018c0b70546064426e808d06ee26e2011c01b000e0dd41b6802f004600c45c48039019500c601181eb005e01c466f801b000e0dd40a48ce51c9e2e3c4ba838b12a633a4358868f0075008e017801b00e2001c1ba836d0052008c0658031019e00e400580010e2616bc48c88b512da25d4077829d0aaa052c0f683f10a4e224c44488910e022f94177878b155a215c0dd819480731d2c2728e0f0e7e2214001403186da1d2439f800301ba0d0a011c02f000e0dd4011800b0061008e0008007005201c4017802302920dd472784f1015a0e2c1798b3d02a5008e003837500e23394017801b19be00a40898049007233a408b80af0045045e2a3857f13e233ec1ad8229064500e61ba8ce5032200e43a4834b0e7a15fc351894c82270a8c1c581bd0071033e4bd838d1269032e06581171279032e1c8838b123100ae015811f038e36242738329005a08bc18e402b9872338c3ce879f0f1a19a45fd802b00c102b6005893c8107002c4bd4071805e0024014403992f60e2c4ac402f8de6006e00383d700361b84014802f1272078407780391826032c1a18a71023a185c5f24039803600bc04c8028805f00a400383950eea00a400383950345006e01c80070036017c017824d03220dd4121833517be0e7201cc0070036017c017824d06ea0df401c405383760f3a01cc243066a2f7c67b402f803600a404c8029000e0df46f0401b801600e400d802f00e20644003837500a6044a038c0071726014e0f5800706ea160c5708337032200a40298bdf01060cd2017c071000e0dd4067836b05320a4c5cb818119ca160c7008191117634e44378b670156022c006849d0075006e2d68191000e0dd426f8149015a0a8c70085830486006c19b834318a22b8419a8145073a13c401740e98b3a096200dc0ad000e0dd42c18e010b5a06441b58ce505260a6400d80cf8e0600a2059c4b70d2102b60038375029201c41a18ae10b062f7c0a2859d015901c600380290e0601c2056ce8306d500e6003803901a901c62e7899e80a7117c1c9843a809326244fc867b12b100ee700858306d60db423b82930302069c7304029801600a439180c6805300a400580c6805300a400385fd071e246406a805f00730dd4018ce01116e160c1b58ce506da21a4149829913e2060404580ab0612398424c849d0fa2066c0064029800e0c6c063839506fa00a44dd400d80ca091402240078b5e0f5c003800d06ba0eb460f400d8b5e001c01c800d0b5e001c4ff8a3511da29fc01d8a7904261c0438b8c0717ea295431380308077001c2d78a7f00ce1ad400385af0dee29ac2d78007001a27fc51a86ff14e61c046038a55029a00c64558a14801b001c2d78a7d0b5e001c3768066800f0f5c029835706ba031c39180270dda1bdc0038df9001a29743b785530e5a228c42b88fd1b290036029835d004e1bb400381490b5e046c37b8357018e1c8c6fc8dcf126e01c400a803b1375001e029835d004e1bb451688e5013e0d5c0638723023600042d781490d6a012452e81eb0aa6001c025800d006224dc03880b30ce61cb4452889f114620445d4885707de138c6ca85b905d60bc420b84110b22305a003c05306ba0d5c06380270dda012452e811b18a2027c3918cdf0b5e05244fa850f062e29bc0068031126e02b4003864707762844059867308b1016e29a805a801b014c1ae80270dda0d5c0638049001a2972024c11b06ba009c376835719be1d5409080a300921c2c5378265019d009e1ae8357004d027e37684fc80931d545c6804b0091014e005809f0e02014a06bca710de625e2029c09f00a6234c50d89e312e6001437b8a4b01ae062c52740d780a6027c37f8a4d02b229243528cc48197159c61e897e813f002c04f80c781d2231c5c3409f8e46027c06580c70e461bb437b81568197014c065897312fa1c3c4b080d702f6032e04f872300021bb437b8a7514ce37e46e7893701961efc452881107d60bcc038895a81971bb402981ca813f1c8c04f80c700021bb4065409f8eaa2c3404f897902f7014c094c70b12e5027e04f86350dda1d5404f86a511ce2a94090409f8dda014c17b40898e1e2942029c0010112014c04f8129001625ec4bf86ef12ee188438b8893111e20443e683ed07d607640f081eb05e624644ba8577045616743a585d903621ccc259836e8253014c044800b01d3231c4be409f8016027a06dca970155027e06d809f0e26014c0448001116e25d44bf81eb0e061d241f68961044a1bfc40582b90d0e133c4bc8b050d4a1c5c30986da81b7027c044842b001605ea04fc6b500a60004316809f118e1b9c374874f1cf203d44758a5f14d21c7428b81eb142638fc2088a711aaa186440487b907d2057c1748059050608a4196409f8112171a029c089013e1c4c0fc80530016085a029c089013e1c4c0fc81ef0b3a014c2158258813f02240f78db1013e0224111897c813f027c04481ee813f022421585c71aae1ef41a7408980021bcc37686f7013e03a453d88eb14d2036c53b86210e2e31444fa8893014620441f683eb03b207840f582e905e6) (ReplayFast.packedGroup 6 0x2aa112c0ff0b79088e000885900161be443440038bee000a0e2c5f7038900366ee800c807700ec00640af8bee02ba08bc1170019087e1f1800c84332f740064217850e0032109c44f00190836481800c83ef07dc00642098bee0bda069c0d30019003e2fb800e8143028400641f9863e00320fac325001907be651800c83db094c00641e9915600320f3c5f711e107866f6800c83bb38fc00641db982600320e9cc370019073e5a1800c838f2c6400641c39a6e00320dfc8a9001906f6580800c837731ec00641b796d600320d8c263001906be302800c834f097c00641a3886e00320d0c6010019067e356800c8337099400641958bfe00320c6c6350019062e31c800c830f18ec00641838c6600320bdc5f7090905de2fb868482df17dc13541678c1600320b1c60900190566306800c82af1a9400641558bee10f20a9c5f70c9505362fb834e82972a44006411f8c62003207fc11f01fe1bb44734147873e0db207fc70301fd049e3ab873e824b0d5409281dd17c9047e00588b681ff337c45d40e98c921c8206bc06f06d102ce026816716b10036006800b12f1016e18884da8063152c392402b82ee0d8a006c47f0b961bb417b81a9006200340d483410636035c37b86f30df22fb437688e117be098442480e9066234ac087803d0056000e1a185510b0a16f41fb820f17be06a41b6836b061a0634001829f08f2016c05982d081d3003418d80d7188e0cd4499839f005700ac4db40319a0a049a015c6f9147e2fb46b1890c801b27440068a5900561be451f8001121a00c409c80e880631bb417b402b8b5e29ca006c6ed14de1bf453986f313a20034486800101fd00360068933020e1bb41b4816102720bda006ca710dda29bc4e8831b072a156c1b4806f001a08a412582430476092437c8a6312ae212451f86730262082439685df068a227c2598271165a32f42f5840d02c6047c230400d9612274453883950ab60da403781910dee2f7c53180311092042c19a86f9147e00ac1848273010a051c309800d14da10343338e4c80570f0401580030e7d00c601880ff8df228fa030c35d00c20832018c31b01ae2744000890d06d201bc0518c5101fe0dd437685ad0e46154c3b783170062298c0a389570ce61cb444f8ba9065e238425b8a8d1419051e0188a630aa60e941dd85f5136e24cc50682551a4d050e5d48a8c81ff274437685ad0de603fc3b741278492212207fc001121a0da418b80ff066a08ec1248b09109103fe199810b01fe212412e812387520da2090caf506c5047e28c843c823b199c729411780ea18ec13f41138172275207dc1330a0902de2ad80b681eb190c5ba40f3884a10842b440e78016050a06dc0db0e7e074c1b640cf96ba0caa065c3a7123d02e6376808c816f19bc1cd872c815f0dac0e2873c814f1be447a40978ce60e62047c1e507220fca046c00b12c9020612e81ce80c30e542ad888b01020a8c1ae839500c235dc16a855b03d61c5c2bd80fb114a228c25381c90f16215c67185b901761af454c408186ba0e540308d7705aa156c37e81eb00e20bc438087030af603ec44c88a5094e0724120878b0f8e338c2e68bd3109a165c29d8365054a065a038c6ff0e06186a030c80900a72ae42bd4049828e05ba01dc263024500e612689d712860e1c4d14031849618fc141402f879a3272015c1b706e500a63818990804f162456d4023846238d200dc231033d001e003800100163882003c5db0003001c2d7800100cd001e00080070b5e006c4df837d0045006e00085af000e006c49d83950045006e2d780010036008e3798a7e803716bc000800706ea0e4c4af8e011c9600560878103105d000600385af029200041ae811b004e00541ca8096802b00544dd837d012d000600383d7004600040178127014d0006011801b000e00bc00081eb007202dc1ba874b0aee139401880b90e66196c02483e503b234a44a387e10b36223c0aa85d88003008c003802f016e01c400d802906ea00041eb803b011a00ac1bb81ed116a25b44b389750e2e224c40883f10a4e0bbc3778977015e0384029808f0afe15ac4f840538056001c1bb81ed116a25b44b38975015e03cc07380010e2e224c40883f105de0ba444888570642149c4448b4b0f1602dc19b871306ea137c0a4864d0d023984029815d00c2152457185b30b1a2302030c97512ce25b445a877315561e3410c8061010210fc6c485350b12162c1da897280a70c8406585490b66162c02940cb86422c6c0dd81c709c2193c2db408f92ea1c5c17486ef12ee22245a588b70292023c23c80cf01ea196c72f80ca81eb398407a826116b206bc70881870a8613c41198df305c61ed207acac5010e02aa067c5a50305023e4f8821f011d02be0008717112620441f882ef1122215c190852711122d2c556878b1872033c298865d1cbe02ba067c71711122ab461c889110ae362405740cb8e2e224442b888f0f9a22245a588870482259c4b688b50546196c34089f10a6e02bc07380f30bd217ac27082350b6616e410e86b70586070c1b340af8e2e22245a58aad11261e2c443824117ca057c273802d00c223043c7811f059219a410e81be8057000445e8963134a26ac69489b301ea1f845f28893111222444088afd0f162ab45a5885707e2149c5f982ef0dde00ac4da408d816e)) (q (ReplayFast.packedGroup 6 0x25cc37f8a510dd628e420880cf01f203f4496404b824602cc1b4806f0146281c0728a4b020a1bfc528812b149e08dc0258b48820b004c03780a3140e039452580b3020a293c11b811905050416082812b8dce1bac5298a3914660ac41528720824710e40de410d821a066c08b8def023305940d9410d82aa30fc10440e5821a01d407281ee821b10e4072820c820b1bfc52840e58dfe1ba452840b38b5e295203fc1c50e8901460348220809b25cc4d8892d1496254407c8206801f076c37f803f009a003c028800b12d5014601f804d001e014458489da809b01440ed807517da192437586e90a5e055410d403f97da01fa007c00f02722d640868b55009a05c40b5851b00ae171a007c1db04120d0c09a803f0166076c112828f001d00fe06b812b00a205cc01f8343026a0894098843f03b60394082887302462dfa082c05102e600fc1a18135044a04c4147810504e20d02082cb7f0dda1bac082811881cb0d0c09a82250b920392091c873047a054a086c05104de0cfa082c1050e0e00d2080cb1f15a22842058c101021a213a028c0b103b605a40918261009a014411a870b03b629443a982f680a304e4028824c82470964091416983b62fb41a1813502d20894141871f04110be63858a5085ef1c1452a42e38a7e0b52103c37f0901058617882eb014104ee1d58582819704ec1cf80ca827735344d140f192c2081c48d40c386ea0fea05ec0e1150100f61588720802b030c05e84608007058448a8003000204ea001c0f113b2000c01e8c4717be005201ec9d901e2000c22189bf0dda29f437b8a6b0de629fc114824312be19cc171889f165a1fdc0ed400393b21bcc53f82f701e2076c1cf86f70df205841b68bdf0682098437683431c22037474b882f000600f419a42f792760bdc4df424d98a2093217bc161122a1be46b18a4681e31bb40784201820e0802176c625186105863768a7d0dfe1c04603819b17c2295209dc6f9148d03f609880fd02c204ec0554105820a03f441742e788ca125423142e5858207de15484fe83df07bc09881f6841f083c2f24201840205ca171c3870e4d0b4e121819b031a0c2c13d420f841e1c0c164c2351321083e3768a4283f707ec10780aa84fb01cc13e42bd8b120bd2049c09319090ad604982fe853f024c5ed429981260ad20ddc093163506e604988228193024c3cf40a181261dfa04ec0931651026e0498384812b0254081810f10da1bb44ea86ff0dda27540d387030682261204ac1070002043c081887d00021bb44888bdf0c79024e1768a2d0dfe0bb451682f7142e0b8c51882fb1446024c51482e70c42220442b80c905320b4c17c84110136280a049c2ed145a025417d8a230126280c17b8a17082203240dd809d057a055c05040c985da06e451640a181420b040648d25053d06ee0c682fb144602841768a2d05ee285c25284a30dfa024c51a8a0302ae189420884e9173d02761718a3105ee285c25384a30aa637da04dc1a3059213fa04ac6fd1469024e0c182ed145a11c42378469013a026c04a86fd0e0228d404981a3037506e63808a1a814306e450182ed145a0b8c51882f7142e129c251800b0dfa25b451a82e50aa6368c050875714521bdc3338a2281430b941768a2d0dfe11c404a809d013611a423787010126068c37e8a3505c6028416d42e585da28b437f8471012a027404d846908de1c0404981a30e06263437e8a3505ee285c16482d3055633bc17241b985da28b417b8a1708e211bc234809d013602540dc86fd0e021c0c51a8093131a0aac4e2800117da240217dc00b0dee25b20dcc2f7142e0b8c518829910a62ab42a9800b12da11c42378469013a026c04a8a8d03710bb600582ec85ef002c17b42f985c628c43338d8505cf0b8c51884a90946199c31086be85a711c42378469013a026c04a86fd0e020b9c51a42bb857a0aec16942f78df225b217ac1a31b210bbe13180cd05a50bb6376896c85cf0b0404942e5938a000448042e38de6002c4b6429d834e0a72017c351005d03ee28c80fa80470e2c01142158b5a0852170c5ad0a650b6e2d6876e85b316b42d542d58b5a16a2131c5d704c50b4e2e982628417082c131420f841e098a0fdc1fb04c50b3e2b08262859b142413142cb8a2a098a164c51104c50b1e29582628587168413142c18b3a098a15ec4cb04c50aee2b6826285731d5413142b78ae2098a100c20104c50816102826285671da413142b18a5a098a157c74b04c50ab63b3826285571d6413142a98a26098a152c75104c50a7e010801f002e201a14ec1a302b10a662a98ba4852b14a4131411f823e1d3c0e38dd90e4102ee2dc85b30176162a0c4c18918bd0a3e3a983fe850f0c2417d80aa84d70c1c1d883f884cb191c70b4263801625d43768a5d0dfe098c0ed899484c7002c4ba86ed0e06297211ac6ff03b5087610e823484bf157c640809081f7068c07d425b82ae1cea0b3c18d02cd0966579822484ab06c405540ff84f609e40398152816703fc05940c181fe0302001c0ff0005036e07f80da81e703fc079415b81fe056a021c0ff0085085e07f821682ff03fc0bf425381fe1f2a128c0ff0f91013607f804c849f03fc74241dd81fe0772126c0ff13e9067607f819c849703fc6cc423781fe0c0a119c0ff081108be07f8b60845703fc35940ab81fe) (ReplayFast.packedGroup 6 0x1d4c045c70b03d9005600982a919f1004e045896b0a46145c4b980b11a5e0c044b8805b0ea6052402f897b0e260d0c374873f018e38440ea89770682078439e88bf0cce085c16a82e3028a03640d7837508f2004c6e7842f1232005412581ac8163022c4b585170251022e057805a80c7199c659405b8e26016a02fc74f1b7a3884031896b00be259404584df017a018c02f896509e20b8418a8b27016102f6031896b00be259405782b0811702f44b940638e9e017c4b287130a4603d4321897111ea031c5938063033a1354372865b07fe0fe410183751cd5018e02f831512c9017e3a7806300be022c21c81c68117018c094405f8a4603d402f40638a1a146c02fc971000223d202dc00712c900d600d8977003a258401a8965015e0ab4390870d031500d601a801d0b5e260405f8cf90b5e260400e843f05820b9439d814d032a1c8201ac01d0e2616bc4c080bf1c42031c519897b006a016c2c4870d04b500d638980c71c42154c20886e700be00d202dc6e70e26031c71085af130203042598a3312f6154c05f80631c2a214c58385b31232076402d80190ce6116408f405b9c020eac09d886901b6022c02d406386ea0e5406a80db12320c4404381fd1c0204ec068806310d103062a984111bed02fe7108713018e02fc1528a3312f502fe3a780b38b5e2602035c55b018500764b58649017e2594710800111ea0074024c01b12c1010623289a708c60334020401d8e26031c3748977017e25942d7898101821d3c4bd86671c420a942a9800111ea25ac19b807500d61cb4067889f11462ea442b801d01ae138c2dc840d0935007603a801d053a02cc02440d783b207940b980ed123101ae38980c70dce02fc4b283751b2e03545ce806a819f185403a86670e5a227c5968e590bd208a42068283191e0ba42598a8e80d702fc4b28e21000223d438980c70dce25ac16e83951232056c09d8e0101da21a403581728187079458a40bf817e1d946de40bf817e258406087530e122602060c0e912d502fe4b586490e421d4c15689810e0a1c1c4b98607036e13fc0e7814109060b6205ec2a9015f1c4c0638e210dd225dc519897b0eca10fc3758dbd0c8a02f405f82e1015e077205fc713018e38843748977146625ec3b28315017a2c9c5ea819c817b1c4c06389811c421ba44bb8a3312f61d9421f80bd0e0a07b205ece3b130102be37489771c421d4c47a82a90a2e154c4b58619146625ec59380c106320454057891903c603bc0a88843107e1e2c557815f09f2016457640af964e1ba44bb8e210ea6064412583f9018621844d640a3814624dc37681d6815b0edc00c40a38e061e8a033c2530007000c033409b8cc619d40dc4091803623d2040c5b90a7216da03fc54909c501c637c897e80cb00444ce405582ae1d1200cc071003101360c3829c8033256c37680ac8023026c2e3834104ba098402a80810036244437980af14f601fc02680a30352006401980650df2290c05e8739002226ec1cf824f029e051a008c09106ea0e2400840bd8de602bc1fc83750179028e17c81da80ff01542e386f314f602041a08261015e0d0c00d8911015607341fb86f906ea0ecc52181c1126d013602a8127014601542e381db0de629ec040834104c202bc12e801b122229d403f804d035200640f38033017a0dd419a836b07a20e244dd40bd94f61be4521809195f6154c44f8ba9012202ce0708c3a8123227c5d488a50f8e311c49b80ef03c63252026c0550b8e076c3798a7b06860c6c00d891101b202cc2b789bb12b6013404f87bf1cb6227c1148ba90df2311c5218091126d02ce2cf8342815f0aac05740b1856602be0fd83fe8137076c3828a7c810b07442a2408183b60154112858505f1015600d8911000e2752026c38704ee29ea020c04102e5012e38080048037006c1a040458b122c1a021c77701ee026a01accbf15f5006e002870b033500165f6800f1396006c01a838b0726001201ac00f1396006c02189b1068604d45ef8b09109e0da41ba8951086633a44468085048a05f416880350312094424f889480870ddc1bd837912e624b422b895080372f7c1a0801b161208cc02080b301ae066c13080550546039400780430096011452786450411011650382a31496272c35a81530dda01344b9892d008a056c158817280870da4051801b1612010c0728a4b03360154206817f149e185433585e9165a227c393808080ab2c244a8801b01ae010c02a827915e60a1a02ac95101ae0154527819b003610340728a4b015e02060408a52815f185433380be81031bcc0d9405583fe0c2c52886ff0295006e0ed86ff00360da2022c2c5169a1b3200dc0cf14a2191452787f3187e281c0c580e5149602cc00789cb00de01144a8866b009a24b40fe801b10ca2cb457e887b058a0ac410086e702e625cc05e8a528037006c59d89730df228e2026c191149e1bb437386eb0e320f0c51c80af0099011603780a314a2191452787f3187e281c0c58a4b0166003c4e58081061203e41228085008a042c058803512e628e44968055054a082c37387d10e7a294c25986970cce0e5a07cc06f14a219145278a071496213c09880f914a21bac51c40f98dce1c7452981711466082a067c0e514960434503836918a2028c03781230c32012c040830904e60a0c42782290486))) (q (q (ReplayFast.packedGroup 6 0x42c0408b83560014380800500222e0c04541ab996e060a0cac0c303d9060e006816482cf047410740cb8196393a0a3c85f022504de3108082818b01d41638187028e068c0e98283018a04dc115413b8cce097a096c4390dfe066c0b340d38b82044a046c12f01a5014604680d90e2e222455c812d0206014408f89a2810b055c65a40178082071416682bb0276005c167808504c60bbc0d5413b8276065209cc667154503b607681e08223060c08881ee803f08d400f40e781ce04e400441f181b207b20f7c11f030a21a20f6c069030202aa0d9c18100d207b40c1408f9016227c047826705e20a6209cc139038906b60d681b30156030c034402583de00920d7c1af07ed07be3768a6703de08d44cb41ef8dda1c0c53341ed810e02aa0c5c3ff044a062c0cf41e78e021c0c002899e826f0b2c0c58136819312d406441e18082067a068cc490cce03444cd41dd825e06720ebc12f024606720eac23b095d07465098a69148a18942088d7a832b01040ca41cf806a160400089d4839b045447d88f706a624420e3c3e713ad06e60c6819b04f5005e00b89ec810b075404240c98cea156403e840f0925026e064809b0bd1047600581b88173273c33380b913aa104438086ff00161c0c4e5811d12ca26144318b2d1592227c5fd872701c20dd419a816d0336302a0b3c12f02cd071616680410a05055628c815483871be4009410f8d2e16240ca4103821e040c43641c1873607020dfc04103ed06f608380d902590606061818106d906e637c8964836f1c2c0974191832208520d5c1910421028e0d580a281b3036405141b5840a028a0d9c1f1014506c60f980a2810f021c05141118222028a087c10f014506be10180a2835b07f405141a18766028a081c1030145041e08380a2830306040514185830a028a001c7450005067e39f8002833b1cf400141958e86000a0c5c2c300050626155800282af0a940014153833e000a09dc6a3000504be0ab800282571ce400141238eae000a08dc753000501ae1ca806a80570dec01541178c4e30ba031c62300c5045608d8114801b1bb40064115930a10b41aa89d4820b00d4508402b879200aa07dc03511c903e601a89f681e71bc406740ed855e000a06dc03514f5035e0198334819f002c107800111ea1c0c02440cd86b202ba061c0db0145027e1d380a280df2ae440a4069819a0daa02ac6ff0275013615c800280830b04001403b8a4a030a012c00b12ed0066528804d0346061c02b8075163e07d46f2804101f609546d9400d8de629ec00d899d0e1a015402b800d06ea04b2006c05500ae0464391805500ae003453a801b133a16bc4ea80030df21bdc04f8a431bf204ac07280cf014626ec2af83c500320484439817501be04cc097803b026a02ac736806f1422061c1414019803626741e28025001a015402b8a7511ca27dc18d8d2711322294120881117320d840bc8019142213f410e847c803301a40c3801905d204d41f78de503ca0b1a02ac0ed0246028c3798a7b001a01544dd83890036267437c86f7148637e42af872b1132090407c80d713aa03cc1b0828502a503e6076833501c2027c3798a7b01da048c051800d00aa26ec1c486f91486157c37b8df90e56227c5d48bf71422054c076805501f20a8408b40f3878a26ec02ac0f30229003609485af0006006c4ce870d043200340c681b10872041403780ab0b4e01520c1c1b5014505f6297870f003626720b8c37d15f505a637981658016004a0adcc5103f5054e0d3822682a3198c2f5414f80160afa0a6c6f1041d004e009897c802b00544b0414b83ea264a04bc553012d042608480a2823f047c05141478a3203ea0a2c2b7014505063ef838082170e4c72e40fb830e01d402680fb045d031608580c480b700144c9402180b60a0200bc021002d025630b86210276020a00fc9851322000447b4017803e005c111887c80a3349c04a891e8033014400c413b85a6006209ac287003104c6135801881a7034c00c4039854600e2096ce4b003104ae22b8018825317d400c412784720062091c3130031035615180d4823f380400c41198ade006208ac2df003104366748018820b2dc400c40fd96720062043c087003103e614b801881ef0c1c00c40f585a20062079c3a5003103b611f801881d30c2c00c40e58486006206dc3ab003103661dd801881af0ec400c4083810629d43818235133503463818a74819f084c00c40838dda020a066c2930031030e07d81a300ea061c026883d045d0306114827c817f1bcc2e240bd846a23da059c18303a502c625c86670bbd024636382d70d7d00de009897d0e0600dc4b089710002024201bc0b10c26004c4be86fd13021bfc380870301ce2584059896b05ea181c28585a3037e07e40e189f101e621a465d803705cd02ce009897d0c4e087c4bd40b1815e004c38b897c815f004c4be835d11ea004c4be83530091017e48380011471016e5bf816e806b1bb40058012803b0e6c6e74015825a004e059801311ea00543748034802b004c47a801d05621b9c00a401d92d614bc00e40159186017c4bd897f1466116a009c05b00260074057801512e6016c3a982c10e7d0056009805b0ea600540c58720802b00543868960802b004c02d87530e420d0439e870b0341004e02d801512c2004c1548973052a) (ReplayFast.packedGroup 6 0x16a01cc98b17da04b201bc0b303b632da009c00b002500c600d80830002001c00b802501a6002c4b286f913ae19cc107855300621cb444f8ba9165a1c0c4c280370c2e076a01bc20f0e0626142a987010bd62a344e58229138616140bf403193ae002c4b28375070e00e43818985019606a45ef816d02060cd200dc0250002001c00b801b006218840058037003f1be4381801e806f035451788f4806300044eb800b12ca1be410780b900ee270a00dc0170002001c01280d30016004c37c81e7041e1884335839300e202142a9870106a6393400289930dfe005620681f51315004e00d80148003001c00b8025022600d407c80fb14f601940098001039e0142011c3c5032500060128017000e044c000803501f203ec53d806500261be4089803501f203ec53d80650026041c1c98083041e154c0858899113e228c1208ba910ae008c04f89bb078a0d84144828d012e041403a864700622ba41748283006600dc5288101052100de2718417017500c60ec817302fa0402011c03514f603e407d80650026041c1c98673066a00cc01189bb078a04840ba80df02660222011c107060a0cd2009c39300262a0c0118aa7048e202c44f85570a962f5c15a400182ca017c0b286f902ca044c1078001092e009410781650226001c1798017020e00c404f89bb0dda29ec2a98a3315d228440ec807502e61c3c0804031800e044c0b281070062009410782f30cd6005c19a8229049208ec01b89bb078a1bb453d855302422ba45a8817503b201e40514037866a08a418d80c7008e35040c288a502820dc2018c31b0726031a003c031000e00dc000814c806f001c37880070062010401e4031829e001a016c621082212e403f81170896017421a804f1036024c0484007806200b4003800b12fe00040284007805a00c4000820f001600dc04180070df200ee38189610dfe06340734037805a005c01280310002083c0f5800b0d6a199c003871300c20d7431082db0df200dc4448891111e2d2c55c88570f9a31244b1811f018606040ca8069026a00fc0ce810d007605dc4b5804d0336061c060403f8e261ad400b8025007e39640b7822901fd00fe3108667007625ac026818700e62bb201dc4b91b12043c35f40318062244c0f380db006300b400b8025006200ec01e806300161c0c01f40538ab62cfa01dc03d010600d410780cf0076196c02a80530c4a0254045405581ca03a40438055039a23fc0bf864703aa0a0c1a1806d08e9015609480550915021e1a980e50aa603a437f8a8d03722ea447b889f0af606f2029c0e5010603a438b8889157205c402981bd01b223e407a808703e1014e38b8053111100ee01e80cf0076189404a80cf0106022e31e8129011500ee01e80cf01ca083c2a9808301d200d401d83530dfe1c046bd81b91326103420881cd03ea122a01dc071007900c60168017004a00f43898031007601be11a81cc807700c401d80638016029a01dc621041e154c09c4031801600c405781bd0076014637c820e80770d4c333870100b600143898a330bbe1bfc24584b3034601d40c3851908c900c6310866700e200c437f87010e06001402d803b131500c631087130cce1ad438b80b11112223c0de810915721f344b388b500360344018806312c601bc0ef83e500a101c61078553154501466e8829e805b275c038811d0226005c012820f011a020c005896500a2078c07780b501da00b205ac0c5022500b62a9871711262224448878b155a215c0af80b5005a35d2028c1130016259402880ed812a1d02028c113001625940418051018b015408a405182260144107408d8172270c08980778e061c0437f898503d2272a038c0d311f501be0618ae30a8e06b40d94027804e000a026c71718b2222200bc017031201bc0fd815b03c23a8c026406f802e06240c5404d82a60672024c137004900f60b2800d8dda00344884017807a1bc400b403f8df2012200bc03d001601c401f8077007a00940a386f9001605240378083009a005c4b98083036e0672037c395001600dc0c78888807f00f437c803f028e002c012803700de222201fc03f028e002c012803d0df2031432d86670106013437f808c818b051401b8889157231244b180c3032a0db404381b5022101de01f8077018a02f2073c12f0336058a062c703007d01de01f803d01ce1be401e405f8dda019201fc03d0016070a01ec03d007e051c020c00b041e000405f87030de6012201fc03d01da00f43738011039500f60a3820f007a002c01f8235000218f201fc0010af900f601f820f007a079c0128147010a017c03b82cb0082332c278800501161c0c13a86ff018902161c986730c4a2b0a03bc4f1000a002201ec03f00be13c4002803d028e00944ce8a7b0016004c03b8a110e1a006203bc04100ee02140cf407780820e4c33982f30c4601dc6a5405f80be012c65b405f80be00d4008405f8016017c00940778d2e000a02fc6ed039500fe0a3803f00be08d410780010c7a017e0e2820e807f00940a3818303ce00fc2788005030601041658ccb041e078402680830cce017c1ca855f0e5a227c5968703024e0bb403b408b8e06262a03bc98b0dfe0314004405f837a002201ec157007a01dc0df403f841e00040458157007e017c3808910807f00fc0d5408b841e022c02f8701038b)) (q (ReplayFast.packedGroup 5 0x141c0ac813d04da06bc055401b8002001c0eb40138de600260b2800703b60022008c0670011002e0078990800f1bfc00d4005922229ec05b889f17522d142e140038342000c11281b107f5000e0d083f88003000c0008007002e009400289d701a623ec0e08166800b053408980d311f6155415f823106b5000e0008007002e00940058011000a000c3108ad7002623fc05f80b11225004e17986210cd6004c1a9804b13162d5c0588b248007001400b80110e260004003839103ca0094041801f0076008431286ff031a04bc001865b0cea19cc33188e913f6071c38b8c111126224417482eb05e2204442b86df04d212cc2db8081039206ea001c71300de1bfc312839103ca304438b82eb05e2224c4448891111e20443c58b4b1572215c064826909a6014c474891303b6267c1e680030b1216cc2db854d056a026c0a8841500450086509806111fd007e00880250016001c37980270016014400080170aaa137c01280070016004400286f303a202143818038800b0044005801f004200440058001000e005c01280510dfe188433585550e061c046bd840d000a052a010c0210021009e33981e68043020c37f812f006d00460058001000e005c012803b00220082011c22d088e02740ae4021806a29ec08280510ce6014c44f855b0285004601d800b0002005c00380250042004433582f30dda01944888a7b06a201aa008c43f07220794041803501f203ec2c081cf00ca004453d81150ce6014c2ad806b0046023c45288a111460bac17889bb165a20443e38857005e0284015812f004d00ae2c7802b032e06640ba80eb01c60dcc3bb8285045a095c3d2402b80f601f4153841d0bdd00860058051000e008400b80250cd61ad401d800b00021bb453d82db00a6228c42b8045033d00860058051002e0094003803b006a29ec339800100a6227c5d488a50f8e2264120855b00ca020c32380fb01f201d400581e509be00f401589bb007e008400cc70f00310086041864700ea008436c85870061008601a80110106191c03a826505020084019817b014a02a41b9819101ba05aa01fc08303ba006e01a801a80570e4457483c506c22e6401582eb05e20a2c0bc804302c100f653d855b002201941c881e501c2015c09f823b16fe05d413f82e9034e05ec5748373137500ee379800a8063119c0aa846080371c34032400b8002001c00b802502ca006c005808280370334009c3910c42306a000c001029e0004379801301e60002009c1690003000400d80830026007c005c00b0075004e00981e70001004e01280070002006c04180310026014404287030dfe00e409780b30e02) (q (ReplayFast.packedGroup 4 0x2f2005c00f0e06002a007ca330dfe1c0c07b80e5001e00444c5400b8df2002a00ac1230261004e37f870303b603c2003c55b0271000e00280070dda1bcc53d8001002e1be452280131226000c0988123009200541aa81a4802b1c5c14d88888007001c37980131226001400081190dda29ec00b802500060e740918a7700922f7c4cf83550dda29ec08c86f9148a1c5c44787cd11221f3c4448aad11261e2c07080e501ee27ec09286ff034e03f413d8059030e322c0168a128027001c37686f303ce29ea008c1871c2d001e2f88165000a00040568010800b0094009801b010619ac0028019000e076c00b8015003e0e6c05b88a310ae0074010870311ee361c4c540218e021c0c47b899313220af456d401d803a18f200fc1db0131005600c80070012076c01280050026005c00d8083009219ac0f3839b0ab6005437c8028802b28cc7268703002a32da00cc001000e00240ed800506361c0c07840058026002400b801b0106007c00c86ed0009006600d80830012004c376806514f6170c00b80250012001c26f8a330032284200fc01b001200040098007002e009404180030236019437c8a4314f628cc5088187003e074c044401f8106000c08d806503421be45218a7b146628440c3866b02a604ac3878acf14a203840d180d7066a) (ReplayFast.packedGroup 2 0x2437b80010dfa00d403287090003002c00080050012000c00b8025001a003c00a80490df20054041813b000e0d54164400f80020024006831b00250036000800500121bb40018723002e1be408c81311486048c6fc80e1159d002e0018017000a0024006802500020054041800b0e06)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2383842 : (runProg 6 (evenMask 217) (s2383842,get4 s2383842 0) p2383842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  intro h44 h58 h59 h64 h84 h92 h95 h122
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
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
  have good : Claims4 f s2383842 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3609,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z797,Z4102,Z797,Z797⟩,(R Z1658 u92 92),Z2627⟩,⟨⟨(R Z270 u5 5),Z3831,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1899 101),Z2788⟩,⟨⟨Z470,Z3949,Z470,Z470⟩,(R u84 Z1213 84),(R Z2218 u105 105),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z628,Z4033,Z628,Z628⟩,Z1506,Z2376,Z3327⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3654,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z840 65),Z4119,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1749,Z2658⟩,⟨⟨(R u71 Z319 71),Z3877,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1075 u69 69),Z1957,Z2833⟩,⟨⟨Z496,Z3966,Z496,Z496⟩,Z1302,Z2262,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z683,Z4049,Z683,Z683⟩,Z1528,Z2418,Z3385⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z897,Z4136,Z897,Z897⟩,Z1824,(R u84 Z2688 84)⟩,⟨⟨(R u71 Z363 71),Z3909,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1113,Z2033,(R Z2881 u64 64)⟩,⟨⟨Z538,Z4001,Z538,Z538⟩,(R (R (R (R Z1389 u89 89) u92 92) u95 95) u123 123),(R u101 Z2311 101),(R (R Z3261 u95 95) u125 125)⟩,⟨⟨(R u7 Z719 7),Z4066,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1550,Z2465,Z3443⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3780,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z948 84),Z4152,(R u84 Z948 84),(R u84 Z948 84)⟩,Z1867,Z2758⟩,⟨⟨Z440,Z3930,Z440,Z440⟩,(R u71 Z1167 71),Z2135,Z2909⟩,⟨⟨Z574,Z4017,Z574,Z574⟩,(R (R Z1469 u25 25) u61 61),Z2356,Z3304⟩,⟨⟨Z770,Z4086,Z770,Z770⟩,Z1614,Z2553,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3615,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z801,Z4107,Z801,Z801⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z288,Z3859,Z288,Z288⟩,Z1025,(R u37 Z1906 37),Z2794⟩,⟨⟨Z479,Z3953,Z479,Z479⟩,(R u84 Z1220 84),Z2250,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z635,Z4037,Z635,Z635⟩,Z1510,Z2382,Z3337⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3663,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,Z4124,Z864,Z864⟩,Z1756,(R Z2670 u20 20)⟩,⟨⟨(R u71 Z330 71),Z3881,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1089,(R u37 (R u7 Z1974 7) 37),Z2841⟩,⟨⟨Z503,Z3970,Z503,Z503⟩,(R (R Z1312 u25 25) u58 58),Z2266,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z697,Z4053,Z697,Z697⟩,Z1533,Z2430,Z3401⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3750,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z904 84),Z4140,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1834,(R u84 Z2693 84)⟩,⟨⟨(R u71 Z367 71),Z3913,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1124,Z2050,Z2886⟩,⟨⟨Z546,Z4005,Z546,Z546⟩,(R (R (R Z1393 u89 89) u95 95) u123 123),Z2330,Z3292⟩,⟨⟨(R u7 Z725 7),Z4070,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1556,Z2475,Z3469⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3795,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z961,Z4156,Z961,Z961⟩,(R u37 Z1873 37),Z2765⟩,⟨⟨Z450,Z3935,Z450,Z450⟩,Z1182,(R (R Z2142 u41 41) u58 58),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z581,Z4021,Z581,Z581⟩,(R (R Z1494 u89 89) u95 95),Z2362,Z3310⟩,⟨⟨Z776,Z4090,Z776,Z776⟩,Z1627,(R (R Z2562 u49 49) u58 58),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z805,Z4111,Z805,Z805⟩,Z1726,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z304 7),Z3863,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1050,(R u37 Z1913 37),Z2800⟩,⟨⟨Z484,Z3957,Z484,Z484⟩,Z1224,Z2254,(R u59 Z3024 59)⟩,⟨⟨Z652,Z4041,Z652,Z652⟩,Z1514,Z2389,Z3353⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z882,Z4128,Z882,Z882⟩,Z1765,Z2678⟩,⟨⟨(R u7 Z339 7),Z3901,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1101,(R u101 (R u71 Z2000 71) 101),Z2856⟩,⟨⟨Z522,Z3974,Z522,Z522⟩,(R u122 Z1333 122),Z2270,(R u122 Z3197 122)⟩,⟨⟨Z702,Z4057,Z702,Z702⟩,Z1537,(R Z2457 u44 44),Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3757,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z909,Z4144,Z909,Z909⟩,(R Z1844 u44 44),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z386,Z3922,Z386,Z386⟩,Z1128,Z2054,Z2892⟩,⟨⟨Z560,Z4009,Z560,Z560⟩,Z1400,Z2340,Z3296⟩,⟨⟨(R u71 Z742 71),Z4074,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1564,Z2481,Z3488⟩⟩,⟨⟨⟨Z185,Z3820,Z185,Z185⟩,⟨(R u84 Z1000 84),Z4160,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u37 Z1880 37),Z2770⟩,⟨⟨Z454,Z3939,Z454,Z454⟩,Z1196,Z2170,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R Z597 u92 92),Z4025,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1498 u89 89) u125 125),Z2368,Z3317⟩,⟨⟨Z785,Z4094,Z785,Z785⟩,(R Z1631 u64 64),(R Z2567 u58 58),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,Z4115,Z811,Z811⟩,Z1730,Z2650⟩,⟨⟨(R u7 Z312 7),Z3873,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1058,(R u101 Z1934 101),Z2807⟩,⟨⟨Z491,Z3962,Z491,Z491⟩,Z1228,Z2258,(R u122 Z3089 122)⟩,⟨⟨Z678,Z4045,Z678,Z678⟩,Z1519,Z2409,Z3375⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3696,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z891 84),Z4132,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1813,(R u84 Z2682 84)⟩,⟨⟨(R u7 Z343 7),Z3905,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1107,Z2028,Z2872⟩,⟨⟨Z529,Z3978,Z529,Z529⟩,(R u59 Z1348 59),(R u37 Z2278 37),Z3245⟩,⟨⟨(R u7 Z707 7),Z4061,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1542,(R (R Z2461 u44 44) u64 64),Z3433⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨(R Z938 u20 20),Z4148,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1853,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u65 Z415 65),Z3926,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1143 7),Z2059,Z2905⟩,⟨⟨(R Z569 u44 44),Z4013,(R Z569 u44 44),(R Z569 u44 44)⟩,Z1407,Z2344,Z3300⟩,⟨⟨Z758,Z4078,Z758,Z758⟩,Z1607,Z2485,Z3525⟩⟩,⟨⟨⟨Z247,Z3827,Z247,Z247⟩,⟨(R (R u84 Z1017 84) u92 92),Z4164,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R u101 Z1891 101),Z2780⟩,⟨⟨Z459,Z3944,Z459,Z459⟩,(R Z1205 u20 20),Z2203,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z605,Z4029,Z605,Z605⟩,Z1502,Z2372,Z3322⟩,⟨⟨Z791,Z4098,Z791,Z791⟩,(R (R Z1654 u92 92) u95 95),(R u59 Z2599 59),Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3610,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z798,Z4103,Z798,Z798⟩,Z1659,Z2630⟩,⟨⟨Z284,Z3854,Z284,Z284⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1901 101),Z2791⟩,⟨⟨Z472,Z3950,Z472,Z472⟩,(R u84 Z1215 84),(R (R Z2219 u105 105) u123 123),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z629,Z4034,Z629,Z629⟩,Z1507,Z2378,Z3328⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3656,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z843 65),Z4120,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1751,Z2659⟩,⟨⟨(R u71 Z320 71),Z3878,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1076,(R u37 (R u7 Z1962 7) 37),Z2834⟩,⟨⟨Z497,Z3967,Z497,Z497⟩,Z1305,Z2263,Z3158⟩,⟨⟨Z687,Z4050,Z687,Z687⟩,Z1529,Z2420,Z3386⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z901 84),Z4137,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1825,Z2690⟩,⟨⟨(R u71 Z364 71),Z3910,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1114,Z2034,(R Z2883 u64 64)⟩,⟨⟨Z540,Z4002,Z540,Z540⟩,(R (R (R (R Z1390 u89 89) u92 92) u95 95) u123 123),(R u101 Z2317 101),(R (R Z3262 u95 95) u123 123)⟩,⟨⟨(R u7 Z720 7),Z4067,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1552,Z2468,Z3452⟩⟩,⟨⟨⟨Z178,Z3782,Z178,Z178⟩,⟨(R u84 Z950 84),Z4153,(R u84 Z950 84),(R u84 Z950 84)⟩,Z1868,Z2760⟩,⟨⟨Z441,Z3932,Z441,Z441⟩,(R u71 Z1171 71),(R (R (R Z2138 u41 41) u44 44) u58 58),Z2910⟩,⟨⟨Z576,Z4018,Z576,Z576⟩,(R (R Z1470 u25 25) u61 61),Z2358,Z3307⟩,⟨⟨Z771,Z4087,Z771,Z771⟩,Z1617,Z2554,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3616,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z802,Z4108,Z802,Z802⟩,(R u101 (R u65 Z1698 65) 101),(R Z2643 u113 113)⟩,⟨⟨Z290,Z3860,Z290,Z290⟩,Z1028,(R u37 Z1907 37),Z2795⟩,⟨⟨Z480,Z3954,Z480,Z480⟩,(R u84 Z1221 84),Z2251,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z641,Z4038,Z641,Z641⟩,Z1511,Z2383,Z3339⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z869,Z4125,Z869,Z869⟩,Z1757,Z2674⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3896,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1092,(R u101 (R u71 Z1988 71) 101),Z2843⟩,⟨⟨Z515,Z3971,Z515,Z515⟩,(R (R Z1313 u25 25) u58 58),Z2267,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z699,Z4054,Z699,Z699⟩,Z1534,Z2432,Z3403⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3753,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z905 84),Z4141,(R u84 Z905 84),(R u84 Z905 84)⟩,(R Z1839 u44 44),Z2694⟩,⟨⟨(R u71 Z368 71),Z3916,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1125,Z2051,Z2887⟩,⟨⟨Z547,Z4006,Z547,Z547⟩,Z1395,Z2332,Z3293⟩,⟨⟨(R u71 Z733 71),Z4071,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1558,Z2476,Z3477⟩⟩,⟨⟨⟨Z182,Z3799,Z182,Z182⟩,⟨Z969,Z4157,Z969,Z969⟩,(R u37 Z1875 37),Z2766⟩,⟨⟨Z451,Z3936,Z451,Z451⟩,Z1184,(R (R Z2143 u44 44) u58 58),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R Z593 u92 92),Z4022,(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R (R Z1495 u89 89) u95 95) u125 125),Z2365,Z3311⟩,⟨⟨Z777,Z4091,Z777,Z777⟩,(R Z1628 u64 64),(R (R Z2563 u49 49) u58 58),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z806,Z4112,Z806,Z806⟩,Z1727,Z2647⟩,⟨⟨(R u7 Z305 7),Z3864,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1051,Z1931,Z2803⟩,⟨⟨Z488,Z3958,Z488,Z488⟩,(R u84 Z1225 84),Z2255,Z3052⟩,⟨⟨Z674,Z4042,Z674,Z674⟩,Z1515,Z2406,Z3359⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3675,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z884,Z4129,Z884,Z884⟩,Z1787,Z2679⟩,⟨⟨(R u7 Z340 7),Z3902,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1102,Z2011,Z2858⟩,⟨⟨Z523,Z3975,Z523,Z523⟩,(R u122 Z1334 122),Z2271,(R Z3208 u125 125)⟩,⟨⟨Z703,Z4058,Z703,Z703⟩,Z1538,(R (R Z2458 u44 44) u64 64),Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3759,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z915,Z4145,Z915,Z915⟩,Z1845,(R u101 Z2729 101)⟩,⟨⟨Z387,Z3923,Z387,Z387⟩,Z1129,Z2055,Z2893⟩,⟨⟨Z563,Z4010,Z563,Z563⟩,Z1401,Z2341,Z3297⟩,⟨⟨(R u71 Z746 71),Z4075,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1565,Z2482,Z3495⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3823,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1002 84),Z4161,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u37 (R Z1888 u5 5) 37),Z2771⟩,⟨⟨Z455,Z3941,Z455,Z455⟩,Z1197,(R u59 Z2189 59),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R Z598 u92 92),Z4026,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R (R Z1499 u89 89) u95 95) u125 125),Z2369,Z3318⟩,⟨⟨Z787,Z4095,Z787,Z787⟩,(R Z1632 u64 64),(R u122 Z2584 122),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3645,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),Z4116,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1732,Z2652⟩,⟨⟨(R u7 Z315 7),Z3874,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1060,(R u101 Z1936 101),Z2811⟩,⟨⟨Z492,Z3963,Z492,Z492⟩,Z1288,Z2259,(R u122 Z3090 122)⟩,⟨⟨Z679,Z4046,Z679,Z679⟩,Z1520,Z2411,Z3380⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z892 84),Z4133,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1814,(R u84 Z2683 84)⟩,⟨⟨(R u7 Z344 7),Z3906,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1108,Z2029,Z2875⟩,⟨⟨Z531,Z3979,Z531,Z531⟩,(R u59 Z1360 59),(R u37 Z2291 37),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u7 Z710 7),Z4062,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1543,Z2462,Z3434⟩⟩,⟨⟨⟨Z156,Z3764,Z156,Z156⟩,⟨(R Z942 u20 20),Z4149,(R Z942 u20 20),(R Z942 u20 20)⟩,Z1862,Z2753⟩,⟨⟨(R u65 Z418 65),Z3927,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1149 7),Z2060,Z2906⟩,⟨⟨(R Z570 u44 44),Z4014,(R Z570 u44 44),(R Z570 u44 44)⟩,Z1410,Z2345,Z3301⟩,⟨⟨Z764,Z4080,Z764,Z764⟩,Z1608,Z2486,Z3530⟩⟩,⟨⟨⟨Z264,Z3828,Z264,Z264⟩,⟨(R (R u84 Z1018 84) u92 92),Z4165,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,(R u101 Z1892 101),Z2781⟩,⟨⟨Z460,Z3945,Z460,Z460⟩,(R u84 Z1209 84),Z2205,(R u122 Z2998 122)⟩,⟨⟨Z609,Z4030,Z609,Z609⟩,Z1503,Z2373,Z3323⟩,⟨⟨Z794,Z4099,Z794,Z794⟩,(R (R Z1655 u92 92) u95 95),(R u59 Z2611 59),Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3612,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z799,Z4105,Z799,Z799⟩,(R u37 (R u1 Z1666 1) 37),Z2639⟩,⟨⟨Z285,Z3857,Z285,Z285⟩,Z1023,(R u101 (R Z1904 u69 69) 101),Z2792⟩,⟨⟨Z477,Z3951,Z477,Z477⟩,Z1217,(R (R Z2220 u105 105) u123 123),(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z631,Z4035,Z631,Z631⟩,Z1508,Z2380,Z3331⟩⟩,⟨⟨⟨Z35,Z3658,Z35,Z35⟩,⟨(R u65 Z849 65),Z4122,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1753,Z2661⟩,⟨⟨(R u71 Z321 71),Z3879,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1079,(R u37 (R u7 Z1971 7) 37),Z2837⟩,⟨⟨Z499,Z3968,Z499,Z499⟩,(R (R Z1310 u25 25) u58 58),Z2264,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z688,Z4051,Z688,Z688⟩,Z1531,Z2424,Z3388⟩⟩,⟨⟨⟨Z87,Z3716,Z87,Z87⟩,⟨(R u84 Z902 84),Z4138,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1830,(R u84 Z2691 84)⟩,⟨⟨(R u71 Z365 71),Z3911,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1120,Z2035,(R Z2884 u64 64)⟩,⟨⟨Z541,Z4003,Z541,Z541⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R Z2325 u105 105) u125 125),(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨⟨(R u7 Z722 7),Z4068,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1554,Z2469,Z3456⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3783,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z952 84),Z4154,(R u84 Z952 84),(R u84 Z952 84)⟩,Z1869,Z2762⟩,⟨⟨Z443,Z3933,Z443,Z443⟩,(R u71 Z1174 71),(R (R (R Z2140 u41 41) u44 44) u58 58),Z2911⟩,⟨⟨Z577,Z4019,Z577,Z577⟩,(R (R Z1472 u25 25) u61 61),Z2359,Z3308⟩,⟨⟨Z774,Z4088,Z774,Z774⟩,Z1620,Z2557,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3617,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z803,Z4109,Z803,Z803⟩,Z1712,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z292,Z3861,Z292,Z292⟩,Z1032,(R u37 Z1909 37),Z2798⟩,⟨⟨Z481,Z3955,Z481,Z481⟩,Z1222,Z2252,(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨(R Z647 u69 69),Z4039,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1512,Z2386,Z3351⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3666,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z871,Z4126,Z871,Z871⟩,Z1759,Z2676⟩,⟨⟨Z334,Z3897,Z334,Z334⟩,Z1098,(R u101 (R u71 Z1997 71) 101),Z2850⟩,⟨⟨Z519,Z3972,Z519,Z519⟩,(R Z1314 u58 58),Z2268,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z700,Z4055,Z700,Z700⟩,Z1535,Z2435,Z3422⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3754,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z906 84),Z4142,(R u84 Z906 84),(R u84 Z906 84)⟩,(R Z1842 u44 44),Z2700⟩,⟨⟨(R u71 Z369 71),Z3919,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1126,Z2052,Z2888⟩,⟨⟨Z557,Z4007,Z557,Z557⟩,Z1397,Z2333,Z3294⟩,⟨⟨(R u71 Z736 71),Z4072,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1559,Z2477,Z3481⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3801,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z997 84),Z4158,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u37 Z1876 37),Z2767⟩,⟨⟨Z452,Z3937,Z452,Z452⟩,Z1186,(R u122 Z2162 122),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R Z595 u92 92),Z4023,(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R (R Z1496 u89 89) u95 95) u125 125),Z2366,Z3314⟩,⟨⟨Z778,Z4092,Z778,Z778⟩,(R Z1629 u64 64),(R (R Z2565 u49 49) u58 58),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z808,Z4113,Z808,Z808⟩,Z1728,Z2648⟩,⟨⟨(R u7 Z306 7),Z3866,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1054,(R u101 Z1932 101),Z2804⟩,⟨⟨Z489,Z3959,Z489,Z489⟩,(R u84 Z1226 84),Z2256,(R u59 Z3061 59)⟩,⟨⟨Z675,Z4043,Z675,Z675⟩,Z1516,Z2407,Z3372⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3689,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z885 u20 20),Z4130,(R Z885 u20 20),(R Z885 u20 20)⟩,Z1791,(R u84 Z2680 84)⟩,⟨⟨(R u7 Z341 7),Z3903,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1103,Z2022,Z2859⟩,⟨⟨Z525,Z3976,Z525,Z525⟩,(R (R Z1335 u89 89) u92 92),Z2275,Z3211⟩,⟨⟨Z704,Z4059,Z704,Z704⟩,Z1540,(R Z2459 u64 64),Z3430⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3760,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,Z4146,Z917,Z917⟩,Z1850,(R u101 Z2736 101)⟩,⟨⟨(R u1 Z398 1),Z3924,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1137 7),Z2056,Z2894⟩,⟨⟨Z567,Z4011,Z567,Z567⟩,Z1404,Z2342,Z3298⟩,⟨⟨(R u71 Z749 71),Z4076,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1579,Z2483,Z3505⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3824,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1003 84),Z4162,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u101 Z1889 101),Z2772⟩,⟨⟨Z456,Z3942,Z456,Z456⟩,Z1202,(R (R Z2192 u41 41) u44 44),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z599,Z4027,Z599,Z599⟩,Z1500,Z2370,Z3319⟩,⟨⟨Z788,Z4096,Z788,Z788⟩,Z1652,(R Z2590 u113 113),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3651,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z817 1),Z4117,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1734,Z2653⟩,⟨⟨(R u7 Z316 7),Z3875,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1067,(R u101 Z1937 101),Z2831⟩,⟨⟨Z493,Z3964,Z493,Z493⟩,Z1299,Z2260,(R u122 Z3092 122)⟩,⟨⟨Z680,Z4047,Z680,Z680⟩,Z1525,Z2414,Z3382⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z894 84),Z4134,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1817,Z2685⟩,⟨⟨(R u71 Z361 71),Z3907,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1109,Z2030,Z2878⟩,⟨⟨Z532,Z3999,Z532,Z532⟩,(R Z1362 u25 25),(R (R Z2299 u41 41) u61 61),(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨⟨(R u7 Z713 7),Z4063,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1545,Z2463,Z3437⟩⟩,⟨⟨⟨Z159,Z3776,Z159,Z159⟩,⟨(R u84 Z945 84),Z4150,(R u84 Z945 84),(R u84 Z945 84)⟩,Z1865,Z2754⟩,⟨⟨(R u65 Z424 65),Z3928,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1161 71),Z2061,Z2907⟩,⟨⟨(R Z571 u44 44),Z4015,(R Z571 u44 44),(R Z571 u44 44)⟩,Z1413,Z2346,Z3302⟩,⟨⟨Z765,Z4083,Z765,Z765⟩,Z1609,Z2487,Z3531⟩⟩,⟨⟨⟨Z267,Z3829,Z267,Z267⟩,⟨(R u84 Z1019 84),Z4166,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u101 Z1895 101),Z2783⟩,⟨⟨Z467,Z3947,Z467,Z467⟩,Z1210,Z2214,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨(R Z621 u5 5),Z4031,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1504,Z2374,Z3324⟩,⟨⟨Z795,Z4100,Z795,Z795⟩,(R Z1656 u95 95),(R Z2617 u49 49),Z3604⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z800,Z4106,Z800,Z800⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z287,Z3858,Z287,Z287⟩,Z1024,Z1905,Z2793⟩,⟨⟨Z478,Z3952,Z478,Z478⟩,(R u84 Z1219 84),(R (R Z2222 u105 105) u123 123),(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z632,Z4036,Z632,Z632⟩,Z1509,Z2381,Z3333⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3661,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z859 u89 89) u113 113),Z4123,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1754,Z2664⟩,⟨⟨(R u71 Z328 71),Z3880,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1088,(R u37 (R u7 Z1973 7) 37),Z2839⟩,⟨⟨Z500,Z3969,Z500,Z500⟩,(R (R Z1311 u25 25) u58 58),Z2265,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z694,Z4052,Z694,Z694⟩,Z1532,Z2427,Z3390⟩⟩,⟨⟨⟨Z88,Z3739,Z88,Z88⟩,⟨(R u84 Z903 84),Z4139,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1831,(R u84 Z2692 84)⟩,⟨⟨(R u71 Z366 71),Z3912,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1123,Z2048,(R Z2885 u64 64)⟩,⟨⟨Z545,Z4004,Z545,Z545⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2329,Z3291⟩,⟨⟨(R u7 Z723 7),Z4069,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1555,Z2473,Z3458⟩⟩,⟨⟨⟨Z180,Z3784,Z180,Z180⟩,⟨Z958,Z4155,Z958,Z958⟩,Z1870,Z2764⟩,⟨⟨Z444,Z3934,Z444,Z444⟩,(R Z1177 u95 95),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z579,Z4020,Z579,Z579⟩,(R (R Z1473 u25 25) u61 61),Z2361,Z3309⟩,⟨⟨Z775,Z4089,Z775,Z775⟩,Z1623,Z2560,Z3551⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3618,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z804,Z4110,Z804,Z804⟩,Z1724,(R Z2645 u123 123)⟩,⟨⟨Z293,Z3862,Z293,Z293⟩,(R Z1046 u5 5),(R u37 Z1912 37),Z2799⟩,⟨⟨Z483,Z3956,Z483,Z483⟩,Z1223,Z2253,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨(R Z651 u69 69),Z4040,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1513,Z2388,Z3352⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3668,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z873,Z4127,Z873,Z873⟩,Z1763,(R u84 Z2677 84)⟩,⟨⟨(R u7 Z335 7),Z3898,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1100,(R u101 (R u71 Z1999 71) 101),Z2855⟩,⟨⟨Z520,Z3973,Z520,Z520⟩,(R u122 Z1332 122),Z2269,(R u122 Z3195 122)⟩,⟨⟨Z701,Z4056,Z701,Z701⟩,Z1536,(R (R Z2456 u44 44) u64 64),Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3756,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z907,Z4143,Z907,Z907⟩,(R Z1843 u44 44),(R u37 Z2710 37)⟩,⟨⟨(R u71 Z370 71),Z3921,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1127,Z2053,Z2890⟩,⟨⟨Z558,Z4008,Z558,Z558⟩,Z1398,Z2335,Z3295⟩,⟨⟨(R u71 Z740 71),Z4073,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1560,Z2479,Z3483⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3806,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z999 84),Z4159,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u37 Z1879 37),Z2768⟩,⟨⟨Z453,Z3938,Z453,Z453⟩,Z1191,(R Z2165 u105 105),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R Z596 u92 92),Z4024,(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R Z1497 u95 95) u125 125),Z2367,Z3316⟩,⟨⟨Z779,Z4093,Z779,Z779⟩,(R Z1630 u64 64),(R (R Z2566 u49 49) u58 58),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z809,Z4114,Z809,Z809⟩,Z1729,Z2649⟩,⟨⟨(R u7 Z311 7),Z3868,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1056,(R u101 Z1933 101),Z2806⟩,⟨⟨Z490,Z3961,Z490,Z490⟩,(R u84 Z1227 84),Z2257,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z676,Z4044,Z676,Z676⟩,Z1518,Z2408,Z3373⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3690,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z887 u20 20),Z4131,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1799,Z2681⟩,⟨⟨(R u7 Z342 7),Z3904,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1105,Z2025,Z2869⟩,⟨⟨Z526,Z3977,Z526,Z526⟩,Z1341,Z2276,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z705,Z4060,Z705,Z705⟩,Z1541,(R (R Z2460 u44 44) u64 64),Z3432⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3762,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z932,Z4147,Z932,Z932⟩,Z1852,(R u101 Z2742 101)⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z3925,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,(R u7 Z1139 7),Z2057,Z2903⟩,⟨⟨(R Z568 u44 44),Z4012,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1406,Z2343,Z3299⟩,⟨⟨(R Z754 u95 95),Z4077,(R Z754 u95 95),(R Z754 u95 95)⟩,Z1606,Z2484,Z3506⟩⟩,⟨⟨⟨Z189,Z3825,Z189,Z189⟩,⟨(R u84 Z1008 84),Z4163,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u101 Z1890 101),Z2773⟩,⟨⟨Z458,Z3943,Z458,Z458⟩,(R Z1203 u20 20),Z2201,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z602,Z4028,Z602,Z602⟩,Z1501,Z2371,Z3321⟩,⟨⟨Z790,Z4097,Z790,Z790⟩,(R (R Z1653 u92 92) u95 95),Z2594,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3653,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z833 u25 25) u49 49),Z4118,(R (R Z833 u25 25) u49 49),(R (R Z833 u25 25) u49 49)⟩,Z1735,Z2655⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3876,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1072 u69 69),(R u101 Z1939 101),Z2832⟩,⟨⟨Z494,Z3965,Z494,Z494⟩,Z1300,Z2261,Z3095⟩,⟨⟨Z682,Z4048,Z682,Z682⟩,Z1527,Z2415,Z3384⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3712,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z895,Z4135,Z895,Z895⟩,Z1818,(R u84 Z2686 84)⟩,⟨⟨(R u71 Z362 71),Z3908,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1112,Z2031,(R Z2880 u64 64)⟩,⟨⟨Z535,Z4000,Z535,Z535⟩,(R (R (R Z1388 u89 89) u92 92) u95 95),(R u101 Z2304 101),(R (R (R Z3260 u95 95) u123 123) u125 125)⟩,⟨⟨(R u7 Z716 7),Z4064,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1546,Z2464,Z3439⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3778,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z947 84),Z4151,(R u84 Z947 84),(R u84 Z947 84)⟩,Z1866,Z2755⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3929,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u71 Z1165 71),Z2117,Z2908⟩,⟨⟨(R Z572 u44 44),Z4016,(R Z572 u44 44),(R Z572 u44 44)⟩,Z1447,Z2348,Z3303⟩,⟨⟨Z768,Z4085,Z768,Z768⟩,Z1612,Z2541,Z3534⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3830,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4167,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,(R u101 Z1898 101),Z2786⟩,⟨⟨Z469,Z3948,Z469,Z469⟩,Z1212,(R (R Z2217 u105 105) u123 123),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z626,Z4032,Z626,Z626⟩,Z1505,Z2375,Z3325⟩,⟨⟨Z796,Z4101,Z796,Z796⟩,(R (R Z1657 u92 92) u95 95),Z2626,Z3608⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2383842 ok2383842)
