import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2478469 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15033172040) (lf 155653) (lf 155653)) (lf 3557187619) (lf 7181492323) (lf 3227927)) (node (lf 14027071633) (lf 97926681079912863791333380) (lf 136904835916005) (lf 3359063)) (node (lf 1269787) (lf 62128917192777) (lf 62129856946281) (lf 11275395112)) (node (lf 125905424130211) (lf 6376104027) (lf 2056315) (lf 12483723316))) (node (node (node (lf 4630683653) (lf 16107044943) (lf 4630683653) (lf 4630683653)) (lf 169328347742228) (lf 13134568226422339960868) (lf 3211559)) (node (lf 5704425491) (lf 44535120453641) (lf 16040960235) (lf 3539297)) (node (lf 10805829783) (lf 14430150867) (lf 9445818463007429755056) (lf 14228185172)) (node (lf 127005875364007) (lf 68725987057749) (lf 141304224768237) (lf 1597622))) (node (node (node (lf 22541666164741) (lf 131955757547606) (lf 22541666164741) (lf 22541666164741)) (lf 16711590041) (lf 108203214755541699262988326) (lf 3424565)) (node (lf 117110136316053) (lf 1925325) (lf 68727060930661) (lf 3408241)) (node (lf 123705863905425) (lf 121510599237829) (lf 2056419) (lf 12215058456)) (node (lf 1400875) (lf 1135030266232520908) (lf 141304224751857) (lf 1695930))) (node (node (node (lf 1433745) (lf 138554572243056) (lf 1433745) (lf 1433745)) (lf 1597507) (lf 62129454243913) (lf 3375433)) (node (lf 7896026205551489900678) (lf 14832738501) (lf 139104127590605) (lf 3375485)) (node (lf 29139809902627) (lf 9076798002144061571222) (lf 16712130743) (lf 12215189544)) (node (lf 11745452199) (lf 1585320401457250336) (lf 3449251) (lf 15033172035)))) (node (node (node (node (lf 1335429) (lf 16643981384) (lf 1335429) (lf 1335429)) (lf 12148170915) (lf 15772459235) (lf 3408153)) (node (lf 1812127763) (lf 125908377182341) (lf 136904835915945) (lf 3490135)) (node (lf 102265185853586) (lf 101553310987325458780586000) (lf 13577312605488242360368) (lf 1491079)) (node (lf 125906229436549) (lf 14832853147) (lf 1007723) (lf 12080242740))) (node (node (node (lf 11074183301) (lf 16912449615) (lf 11074183301) (lf 11074183301)) (lf 12282388647) (lf 130307766132933) (lf 3408169)) (node (lf 5704458261) (lf 12101532530700077023300) (lf 16040943843) (lf 3424613)) (node (lf 14966579351) (lf 14430134419) (lf 974899) (lf 15301640199)) (node (lf 1384489) (lf 8389402717) (lf 141304224522429) (lf 14228570196))) (node (node (node (lf 40133852274697) (lf 126458870415456) (lf 40133852274697) (lf 40133852274697)) (lf 136351657033880) (lf 9076870068535266394310) (lf 3350935)) (node (lf 1237015) (lf 1925315) (lf 8389533805) (lf 3539313)) (node (lf 3422855203) (lf 990910679573217428) (lf 1859763) (lf 10201137176)) (node (lf 129205167022243) (lf 6510338135) (lf 141304157634800) (lf 15302344804))) (node (node (lf 1433759) (lf 811075) (lf 57731273269289) (lf 3539273)) (node (lf 1261025489527685140) (lf 1695823) (lf 1957999) (lf 3473789)) (node (lf 55528894275619) (lf 123709622509781) (lf 2039929) (lf 11274879016)) (node (lf 401449) (lf 141302345474265) (lf 3178761) (lf 15435874371)))) (node (node (node (node (lf 1597587) (lf 14362001487) (lf 1597587) (lf 1597587)) (lf 12282388627) (lf 15772442787) (lf 3522841)) (node (lf 12013707411) (lf 1630279) (lf 136905372803241) (lf 3277151)) (node (lf 6241394709) (lf 1008921229322190992) (lf 141303419347153) (lf 1105987)) (node (lf 56627600613411) (lf 14698569883) (lf 16980598971) (lf 123157382692916))) (node (node (node (lf 73735) (lf 125358553464916) (lf 73735) (lf 73735)) (lf 12282405033) (lf 1062977070778040484) (lf 3522857)) (node (lf 3556941829) (lf 12101532530700077006856) (lf 9224444023324234498218) (lf 3359079)) (node (lf 270353) (lf 1531274456545771588) (lf 811091) (lf 16107044871)) (node (lf 10920940888539839889416) (lf 8389369933) (lf 1153060609606779068) (lf 15436529766))) (node (node (node (lf 79791760605864921497911300) (lf 126459138850916) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1126003273486450842) (lf 9076870068535266164902) (lf 3473729)) (node (lf 1252047976952643590) (lf 5436448837) (lf 7315693645) (lf 3408249)) (node (lf 11476967587) (lf 1761367) (lf 991351) (lf 117657945423896)) (node (lf 7315267621) (lf 123710025195679) (lf 3162371) (lf 16912957564))) (node (node (lf 2214731785) (lf 1859779) (lf 66527500738633) (lf 3178833)) (node (lf 88520954929301) (lf 909391) (lf 7449960551) (lf 3383707)) (node (lf 29139809902597) (lf 123709622509721) (lf 206716307161192) (lf 117659019165736)) (node (lf 925745) (lf 9445746397716005191840) (lf 3211535) (lf 16643981379)))) (node (node (node (node (lf 2483101701) (lf 15301640271) (lf 2483101701) (lf 2483101701)) (lf 169328347856932) (lf 13134568226422340206660) (lf 3391773)) (node (lf 1220629) (lf 1035941177349128326) (lf 1925227) (lf 3440993)) (node (lf 1279072873855795212) (lf 6107603027) (lf 9445818464107210014896) (lf 1695751)) (node (lf 100616656707747) (lf 6510321755) (lf 1711436586065690716) (lf 136351522422836))) (node (node (node (lf 1237127) (lf 138552693194836) (lf 1237127) (lf 1237127)) (lf 16711606441) (lf 1892455) (lf 3457325)) (node (lf 117108257235091) (lf 12175328519692063703106) (lf 7584194667) (lf 3211631)) (node (lf 53328528744465) (lf 1531274456545656852) (lf 2056439) (lf 16912449543)) (node (lf 11342766245) (lf 123709890928845) (lf 974959) (lf 1523779))) (node (node (node (lf 647185) (lf 131956831289446) (lf 647185) (lf 647185)) (lf 16912982202) (lf 66527500755045) (lf 3178821)) (node (lf 118209782145171) (lf 7315497029) (lf 139104127639781) (lf 3506553)) (node (lf 15235113123) (lf 12618104422856248573974) (lf 974935) (lf 131951596797976)) (node (lf 1351139265060569100) (lf 1843297) (lf 3293443) (lf 1597519))) (node (node (lf 5436088337) (lf 46734143692805) (lf 66528037642281) (lf 3424597)) (node (lf 10268876937) (lf 1958095) (lf 1080995317913600174) (lf 3539327)) (node (lf 6778429477) (lf 136903762026649) (lf 17249018089) (lf 131952670539816)) (node (lf 7583703057) (lf 1859683) (lf 3326223) (lf 647240))))) (node (node (node (node (node (lf 286739) (lf 15301640264) (lf 286739) (lf 286739)) (lf 3557187603) (lf 6913024035) (lf 3277079)) (node (lf 14027202705) (lf 97926681115943859833552900) (lf 128108608659625) (lf 3408215)) (node (lf 155037179535378) (lf 53331750363153) (lf 13577312605488510992464) (lf 12080021511)) (node (lf 125906229436579) (lf 6241869907) (lf 1024123) (lf 12080144436))) (node (node (node (lf 4630814725) (lf 16107823216) (lf 4630814725) (lf 4630814725)) (lf 12685058197) (lf 130307766132963) (lf 3227943)) (node (lf 46732801122323) (lf 44535120437257) (lf 15906726115) (lf 3228003)) (node (lf 14966595743) (lf 14698586323) (lf 1007735) (lf 14362001415)) (node (lf 6715398561535624495238) (lf 6510321749) (lf 141304224768221) (lf 1491016))) (node (node (node (lf 40133852209157) (lf 136353804124246) (lf 40133852209157) (lf 40133852209157)) (lf 16711491737) (lf 128108608643271) (lf 3473717)) (node (lf 117110136283269) (lf 1794255) (lf 62129722662989) (lf 3441009)) (node (lf 88521290481808) (lf 119311307415701) (lf 2056403) (lf 12483493912)) (node (lf 163834346430498) (lf 1826911) (lf 141304224751841) (lf 14228602964))) (node (node (node (lf 1695889) (lf 138555109113976) (lf 1695889) (lf 1695889)) (lf 565315) (lf 62129454243881) (lf 3424585)) (node (lf 1253401) (lf 15906480325) (lf 1080994218402152652) (lf 3391869)) (node (lf 55528088969251) (lf 9076770979996205891734) (lf 16577781975) (lf 12483625000)) (node (lf 16040452267) (lf 1585320401323032608) (lf 3482023) (lf 15033983072)))) (node (node (node (node (lf 1597573) (lf 16912449608) (lf 1597573) (lf 1597573)) (lf 12148170899) (lf 15369789603) (lf 3424537)) (node (lf 3422740499) (lf 1026937276964839618) (lf 136905372803301) (lf 3539287)) (node (lf 119857371898002) (lf 101553901283135817486237712) (lf 13577312604388730732592) (lf 1523719)) (node (lf 810740302977712260) (lf 14967070931) (lf 1007707) (lf 13893009460))) (node (node (node (lf 13221666949) (lf 16913129596) (lf 13221666949) (lf 13221666949)) (lf 12282388631) (lf 128108474179749) (lf 3424553)) (node (lf 29138736029701) (lf 99135754491495030974873608) (lf 16846282987) (lf 3457381)) (node (lf 1318945) (lf 14698569875) (lf 1007715) (lf 15301927012)) (node (lf 26940786647049) (lf 68725718556749) (lf 139104127525053) (lf 14362787926))) (node (node (node (lf 40134926016521) (lf 131956428636256) (lf 40134926016521) (lf 40134926016521)) (lf 136351522816152) (lf 9076870068535266394278) (lf 3375425)) (node (lf 47830433718291) (lf 1925339) (lf 7584194637) (lf 3359091)) (node (lf 2886000675) (lf 972894631594852500) (lf 1728691) (lf 10201194520)) (node (lf 128654538793122) (lf 6376087639) (lf 141304157634784) (lf 15436562534))) (node (node (lf 1695903) (lf 1614019) (lf 66528037642341) (lf 3195211)) (node (lf 1261021641035644936) (lf 663631) (lf 62129856929895) (lf 3506557)) (node (lf 3557105701) (lf 136903762043093) (lf 206716307161192) (lf 11274936360)) (node (lf 3288670225) (lf 141302345474257) (lf 3227913) (lf 15436636262)))) (node (node (node (node (lf 1597603) (lf 14362992726) (lf 1597603) (lf 1597603)) (lf 12550824099) (lf 8634112179769926238370) (lf 3195163)) (node (lf 10403111059) (lf 56630687899719) (lf 1117020816129425576) (lf 3318163)) (node (lf 6241296397) (lf 1080978823360118928) (lf 141303419314385) (lf 1597575)) (node (lf 1324080283297005574) (lf 9224371956933029675162) (lf 16846250171) (lf 125356405981236))) (node (node (node (lf 188423) (lf 126458065109076) (lf 188423) (lf 188423)) (lf 12282405017) (lf 1044961022799544484) (lf 3244331)) (node (lf 5704425477) (lf 647245) (lf 1941613) (lf 3424615)) (node (lf 6509830161) (lf 1531274456545771540) (lf 811059) (lf 16107233392)) (node (lf 10920940892388331929608) (lf 123709890978005) (lf 1139548160517701820) (lf 16107618416))) (node (node (node (lf 139277) (lf 131956697071716) (lf 139277) (lf 139277)) (lf 1126002723126591642) (lf 9076870067985174806694) (lf 3506497)) (node (lf 100615985504407) (lf 6241787981) (lf 8389501005) (lf 3424633)) (node (lf 15235063971) (lf 12618104422856248672326) (lf 8121147495) (lf 123155503644696)) (node (lf 7315267597) (lf 123710025162911) (lf 3195139) (lf 589891))) (node (node (lf 3288473609) (lf 1613893) (lf 66527500738601) (lf 3244369)) (node (lf 10268893333) (lf 1712335) (lf 13503521126143666995278) (lf 3408255)) (node (lf 55528894308389) (lf 136903762043033) (lf 25233924200) (lf 123156577386536)) (node (lf 3288670225) (lf 9445746397716005126304) (lf 3244303) (lf 16644595832)))) (node (node (node (node (lf 4630585349) (lf 15302516836) (lf 4630585349) (lf 4630585349)) (lf 169328347856916) (lf 13134568226422340206628) (lf 3440925)) (node (lf 29138736029715) (lf 8486466157489704943750) (lf 7449976939) (lf 3473761)) (node (lf 1279072873453092876) (lf 5704933395) (lf 8892402629997261095088) (lf 1105999)) (node (lf 127004935774371) (lf 68725718605909) (lf 208915598884972) (lf 138550545711156))) (node (node (node (lf 1368199) (lf 123159664394326) (lf 1368199) (lf 1368199)) (lf 16711606425) (lf 61029808136231) (lf 3522861)) (node (lf 117110136283283) (lf 1695949) (lf 68726792478821) (lf 3285391)) (node (lf 6509830169) (lf 121510599237843) (lf 2023651) (lf 16912539772)) (node (lf 11879653541) (lf 139103322218709) (lf 974943) (lf 1597626))) (node (node (node (lf 148439304372230) (lf 136354877866086) (lf 148439304372230) (lf 148439304372230)) (lf 16912982196) (lf 57731273498697) (lf 3227973)) (node (lf 118209782210711) (lf 5167947789) (lf 139104396091621) (lf 3539321)) (node (lf 8338730055520019054755) (lf 118211661586583) (lf 7986798679) (lf 136349643374616)) (node (lf 11879702699) (lf 1585320401457348688) (lf 3326211) (lf 14227767363))) (node (node (lf 5436219409) (lf 55530236715013) (lf 62129453998121) (lf 3473749)) (node (lf 14563877013) (lf 1712209) (lf 1080995317645164718) (lf 10200743943)) (node (lf 6778298373) (lf 136904298930329) (lf 17249018073) (lf 136350717116456)) (node (lf 132503030849705) (lf 6913040483) (lf 3457297) (lf 1695816))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15435874376) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12282405043) (lf 106993846205060452603936802) (lf 3326231)) (node (lf 1204243) (lf 125908377247941) (lf 136905372803303) (lf 3424599)) (node (lf 120409073901723) (lf 62127843385361) (lf 13577312605488510992432) (lf 12080701492)) (node (lf 125906229469349) (lf 104576584825608357357961242) (lf 8389615723) (lf 13087703092))) (node (node (node (lf 13221568645) (lf 16643981391) (lf 13221568645) (lf 13221568645)) (lf 12148056213) (lf 128108474425541) (lf 3309863)) (node (lf 1677893637) (lf 57729259970569) (lf 16846266603) (lf 3375461)) (node (lf 10671579287) (lf 14295916691) (lf 974947) (lf 15033171975)) (node (lf 8486285992611741450374) (lf 68725987057741) (lf 139105067180253) (lf 1491023))) (node (node (node (lf 40134925950981) (lf 138552827412566) (lf 40134925950981) (lf 40134925950981)) (lf 100067639099544) (lf 128108608413863) (lf 3506485)) (node (lf 810731505810817156) (lf 1925327) (lf 7584194661) (lf 3457393)) (node (lf 1335331) (lf 121510330671253) (lf 2056371) (lf 10201096216)) (node (lf 102816082649251) (lf 53332690034775) (lf 141304224686305) (lf 14362820694))) (node (node (lf 1302663) (lf 581699) (lf 66527500755017) (lf 3457353)) (node (lf 13745439023113) (lf 15906611405) (lf 1135039063399416012) (lf 3416479)) (node (lf 3557072931) (lf 9076798002144061472918) (lf 16577781943) (lf 11274838056)) (node (lf 16040452263) (lf 123710025212113) (lf 3514795) (lf 15301640259)))) (node (node (node (node (lf 1204359) (lf 14227767375) (lf 1204359) (lf 1204359)) (lf 12550856883) (lf 15772475619) (lf 3473689)) (node (lf 5570224147) (lf 954875284410613892) (lf 132506789388457) (lf 3440987)) (node (lf 6241394715) (lf 101553901350691461298487312) (lf 141303419363565) (lf 1523847)) (node (lf 1026913085091496068) (lf 16846151899) (lf 16980599019) (lf 116560312827956))) (node (node (node (lf 13221798021) (lf 117661971955796) (lf 13221798021) (lf 13221798021)) (lf 12282290327) (lf 130307497435301) (lf 3457321)) (node (lf 46730922074117) (lf 12101532526851584983048) (lf 16040943787) (lf 3506533)) (node (lf 270361) (lf 8043744303020015894674) (lf 1007699) (lf 15435874311)) (node (lf 10920688686960707141640) (lf 6241820749) (lf 1153060609606910172) (lf 15033876576))) (node (node (node (lf 40134926082057) (lf 136354475212896) (lf 40134926082057) (lf 40134926082057)) (lf 103916399648939) (lf 8781695141208057757862) (lf 3408193)) (node (lf 1252013892092182534) (lf 1053962173398220994) (lf 68726792429645) (lf 3252619)) (node (lf 3422871587) (lf 990909030104334484) (lf 1126035161941164210) (lf 13892780056)) (node (lf 128655344124075) (lf 12913153249393756520526) (lf 141304157569248) (lf 16107651184))) (node (node (lf 1695919) (lf 1630403) (lf 62129454227529) (lf 3244363)) (node (lf 1261025489527685128) (lf 647239) (lf 7584211051) (lf 3539325)) (node (lf 2751766533) (lf 119311441764505) (lf 206716307161192) (lf 13892911144)) (node (lf 7583703081) (lf 9445746397716005191888) (lf 3326217) (lf 16107044931)))) (node (node (node (node (lf 873787397950718084) (lf 15033172047) (lf 873787397950718084) (lf 873787397950718084)) (lf 12550824083) (lf 1876069) (lf 3244315)) (node (lf 14161240211) (lf 98531217785703672605851654) (lf 1117024664621465768) (lf 3375457)) (node (lf 1279039888104259596) (lf 1728595) (lf 141303419314353) (lf 589831)) (node (lf 1324114368157466630) (lf 1810525) (lf 16846119099) (lf 126455917625396))) (node (node (node (lf 319495) (lf 131955623329876) (lf 319495) (lf 319495)) (lf 16711606453) (lf 1062975421309026468) (lf 3391789)) (node (lf 5704687637) (lf 745551) (lf 62129722712165) (lf 3506535)) (node (lf 794657) (lf 1531270608053633044) (lf 679987) (lf 16643981319)) (node (lf 10920940892388331913224) (lf 139103322218715) (lf 1153060608667254972) (lf 16644489336))) (node (node (node (lf 5167521805) (lf 136354743648356) (lf 5167521805) (lf 5167521805)) (lf 139100906021045) (lf 1908841) (lf 3522881)) (node (lf 118208171548823) (lf 7315529805) (lf 132507057873125) (lf 3449251)) (node (lf 11476983971) (lf 12618104422856248672278) (lf 8121147479) (lf 125354526933016)) (node (lf 1351106279309082636) (lf 1008928926708908190) (lf 3227907) (lf 1597512))) (node (node (lf 5435957257) (lf 55530505183301) (lf 57731139051561) (lf 3342673)) (node (lf 10805780631) (lf 1695943) (lf 132507192090855) (lf 3441023)) (node (lf 55528088969221) (lf 136904298930389) (lf 17249018103) (lf 125355600674856)) (node (lf 7583703081) (lf 9445746397715736690848) (lf 3260687) (lf 16912449603)))) (node (node (node (node (lf 2483134469) (lf 15435874383) (lf 2483134469) (lf 2483134469)) (lf 1387137825643986964) (lf 13134550210374361710628) (lf 3490077)) (node (lf 46730922074131) (lf 44535120453701) (lf 7315742819) (lf 3490145)) (node (lf 1279072873855746060) (lf 6107619411) (lf 9445818464107209818288) (lf 1695879)) (node (lf 127005875314855) (lf 6241869909) (lf 208915598884956) (lf 1523894))) (node (node (node (lf 1630343) (lf 125358687682646) (lf 1630343) (lf 1630343)) (lf 12148088985) (lf 108203214782563847118798918) (lf 3375413)) (node (lf 99516071190661) (lf 1679555) (lf 7315742821) (lf 3309935)) (node (lf 6509830161) (lf 119311307530437) (lf 2023635) (lf 92369177608216)) (node (lf 15637815465) (lf 139103322218701) (lf 909407) (lf 1523784))) (node (node (node (lf 1187975) (lf 138553901154406) (lf 1187975) (lf 1187975)) (lf 401441) (lf 57731273498665) (lf 3211591)) (node (lf 6715326495144419672198) (lf 7315628109) (lf 132507057823949) (lf 3187075)) (node (lf 1351717) (lf 9076798002144061571270) (lf 16712130791) (lf 138548666662936)) (node (lf 11879702695) (lf 12986944728738600452128) (lf 3350935) (lf 14228676692))) (node (node (lf 82209907429036952849055752) (lf 55531042021381) (lf 66527500509225) (lf 3490133)) (node (lf 14563942553) (lf 53331750395977) (lf 1076488969238724782) (lf 10201653272)) (node (lf 55528894275589) (lf 1117015867454570648) (lf 16712016089) (lf 138549740404776)) (node (lf 132503030800529) (lf 7181475939) (lf 3490065) (lf 14227767368))))) (node (node (node (node (node (lf 1204357) (lf 16107044936) (lf 1204357) (lf 1204357)) (lf 12550840499) (lf 15504023779) (lf 3375385)) (node (lf 1543675923) (lf 117111747289221) (lf 132506789404841) (lf 3473751)) (node (lf 120409073868947) (lf 62128917192721) (lf 13577312605488510795824) (lf 1490951)) (node (lf 125905424130181) (lf 14967087323) (lf 8389615707) (lf 12080185396))) (node (node (node (lf 10000375941) (lf 16644694136) (lf 10000375941) (lf 10000375941)) (lf 846776247694688404) (lf 130307497681093) (lf 3375401)) (node (lf 3556974613) (lf 57729796874249) (lf 15906726059) (lf 3391845)) (node (lf 14966579355) (lf 14698602707) (lf 974931) (lf 15033491552)) (node (lf 8486322024707362447494) (lf 6510321741) (lf 141304224653533) (lf 1695926))) (node (node (node (lf 22541666230281) (lf 125359358771296) (lf 22541666230281) (lf 22541666230281)) (lf 136351657132200) (lf 127008828350631) (lf 3522869)) (node (lf 954846693886673028) (lf 1794243) (lf 68727060930637) (lf 3482023)) (node (lf 2617548835) (lf 990910679573217476) (lf 1859795) (lf 13087473688)) (node (lf 129204361715875) (lf 6510338139) (lf 141303956250849) (lf 15033909344))) (node (node (lf 1433735) (lf 680003) (lf 66527500754985) (lf 3490121)) (node (lf 10330320810210796666888) (lf 8707854109071898083468) (lf 1135037413930598604) (lf 3441021)) (node (lf 6778298403) (lf 9076798001593970114710) (lf 16577650871) (lf 13087604776)) (node (lf 1450033) (lf 141302345490653) (lf 3547567) (lf 15302418532)))) (node (node (node (node (lf 1335443) (lf 14228774996) (lf 1335443) (lf 1335443)) (lf 12282388643) (lf 15504007331) (lf 3490073)) (node (lf 10134659219) (lf 1026932878448541828) (lf 136904835899561) (lf 3211615)) (node (lf 2214764557) (lf 132506252353741) (lf 141303419347177) (lf 1597447)) (node (lf 1368103) (lf 14967070875) (lf 16980599003) (lf 117659824472116))) (node (node (node (lf 1105927) (lf 123159530176596) (lf 1105927) (lf 1105927)) (lf 1107986125593821334) (lf 1062977070778040516) (lf 3506473)) (node (lf 46732801155093) (lf 12101532530700077023240) (lf 15772442795) (lf 3539301)) (node (lf 6509830169) (lf 1744981) (lf 1007667) (lf 15436144742)) (node (lf 10920940892388331929636) (lf 8389369941) (lf 1153060609606910140) (lf 15302312036))) (node (node (node (lf 79791760533807327459983364) (lf 138553498501216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1126003273486450858) (lf 9076843046387410583718) (lf 3440961)) (node (lf 10256777027746147745798) (lf 1679437) (lf 8389501029) (lf 3375481)) (node (lf 11208532131) (lf 990910679573102740) (lf 2023543) (lf 116558433779736)) (node (lf 3288637453) (lf 123710025195735) (lf 141303889133792) (lf 16644522104))) (node (node (lf 927837191354318982) (lf 1728707) (lf 62129454227497) (lf 3342667)) (node (lf 1261025489527668744) (lf 778319) (lf 7584211047) (lf 3359103)) (node (lf 6778331173) (lf 136904298930391) (lf 25233924214) (lf 116559507521576)) (node (lf 401425) (lf 8302034753247350751392) (lf 3162383) (lf 16107724912)))) (node (node (node (node (lf 1409359877) (lf 15034081376) (lf 1409359877) (lf 1409359877)) (lf 1482805) (lf 59930162274341) (lf 3277083)) (node (lf 7748434236364146507923) (lf 963883583311200390) (lf 1117024664621449384) (lf 3408225)) (node (lf 1279072873855795220) (lf 5839167571) (lf 9445818464107210014928) (lf 1105992)) (node (lf 96218610196643) (lf 68725987057755) (lf 2072701) (lf 131953475846196))) (node (node (node (lf 581639) (lf 136353669906516) (lf 581639) (lf 581639)) (lf 12282306713) (lf 1062977070777794724) (lf 3440941)) (node (lf 46732801122309) (lf 876623) (lf 68727060930667) (lf 3539303)) (node (lf 2214797329) (lf 12544200348022960848916) (lf 13651140118577370775602) (lf 16644104312)) (node (lf 97318121824421) (lf 139103053766869) (lf 1007727) (lf 16912924796))) (node (node (node (lf 9664831620) (lf 138553766936676) (lf 9664831620) (lf 9664831620)) (lf 12685099188) (lf 62129454243941) (lf 3547567)) (node (lf 118209782161559) (lf 6241755205) (lf 139104396091627) (lf 3473785)) (node (lf 12013887651) (lf 12618104419007622332438) (lf 974951) (lf 126454038577176)) (node (lf 1351139265060618276) (lf 1004422578034032798) (lf 3252619) (lf 1695811))) (node (node (lf 3288604689) (lf 55531042054213) (lf 66528037642313) (lf 3391829)) (node (lf 10805780629) (lf 1827023) (lf 132507192058031) (lf 3506559)) (node (lf 3557072901) (lf 123709622493337) (lf 16712130793) (lf 126455112319016)) (node (lf 62125695639569) (lf 9445746396616225063072) (lf 3293455) (lf 16913031292)))) (node (node (node (node (lf 4630618117) (lf 15436734566) (lf 4630618117) (lf 4630618117)) (lf 1387137825643986964) (lf 13134568224772871192612) (lf 3522845)) (node (lf 3556941843) (lf 40136939708425) (lf 7315742763) (lf 3514795)) (node (lf 10805829787) (lf 5839151123) (lf 9445818464106941382832) (lf 14227767303)) (node (lf 127005875298467) (lf 8389369947) (lf 208915598770268) (lf 1491011))) (node (node (node (lf 1122313) (lf 126458199326806) (lf 1122313) (lf 1122313)) (lf 16711590057) (lf 108203214782563847118798886) (lf 3391797)) (node (lf 117108257235077) (lf 1794253) (lf 8389501035) (lf 3375473)) (node (lf 123705863954585) (lf 121510330785989) (lf 2023603) (lf 98966247473176)) (node (lf 8560081976655523119240) (lf 139103053717709) (lf 1720442135784570974) (lf 1523791))) (node (node (node (lf 1302673) (lf 136355548954736) (lf 1302673) (lf 1302673)) (lf 21475229728) (lf 66528037642343) (lf 3227975)) (node (lf 7895918115861830975622) (lf 14027432133) (lf 139104396091597) (lf 3219847)) (node (lf 2751766563) (lf 8191327264458147414166) (lf 16712130775) (lf 98967321215016)) (node (lf 16040468655) (lf 1585320401457348640) (lf 3416479) (lf 14362001475))) (node (node (lf 11879587985) (lf 97926090784102505085681668) (lf 132506789404901) (lf 3539285)) (node (lf 7969714099905612644488) (lf 62127843418185) (lf 1974385) (lf 11274616839)) (node (lf 99517145063587) (lf 1794139) (lf 1153058410315186392) (lf 12215287860)) (node (lf 97318457376912) (lf 6778806307) (lf 3211543) (lf 14362001480))))))
set_option maxRecDepth 524288 in
private def p2478469 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14f41b246bb8b0616722fac6bb0be9281e3e383c90f891a1618b86850add281618b83328c83160c3204a0388be11dc4024a0182f205ac3ba49ff93fe11f4232877693ff1da4233880493fb1a0436749fb85f20bcc28f49f9862e0d5a4fbc4790ad927d6203844893d714a429389dc93c3278429489ea93e7190410d49e18ade21bc4f049f18b0615444f7c6e30b3927b6386806e93d7086c29186418c8225264a4859c93d303241e1836093cf159c2a649e5895a072a4f1c187086127864988972878b0c741e283528ba31b742e880048cb71b3432d48ed8da61b5436145eb8d9a17aa342c8ed066117861ef85e10d09277e29c84df0b59277610d86e591360cca33bc56f0da21b9433b80b5121225ca4edc34d069e0c841be49d9875216724ebc0a7139d19be33782b893ab05cc23781b493a703b44e8c97904bd273e077889f913e086a4e6c3b7072521b618182ae8dc71b8c436856e937f26fc49a859c939707a448949c9860215cc479c8f30da5271e05780ee938b184420d49c3862e09dc19a890108312706200840310ed26fe1d08332934709dc4d149098a6a0cca47ec96b0c5b23f431648ff926a0cca355c2930881184648486aa8c1f23fc307460b8daa182a2f3c5e70c2126f60f889128be317c402d49bb913e03ba4dcc1f1136526de14983fb087926b60f489ac92df25bc2b840fb8a860d1c07d834c922b245431645e38bc618b24dac05b0ce21b742f741db83b607324d9c1351227244c2b949b18aaa0c5c2b888ed0665221644281b48c571b5431549af88fe10c24d6c913127126ae0548990910b221431549a9910a198a4d3c30107c519b633682b8934b23e431449a387f610624d0c0d706c5267e13b846d084126760c781ae933704ec07449998746264a4cbc41d0a620cd24cac2771125264e13b8338932304bc4c7c04d01dd26362418430931702bc19a498988ca15c24b9c9730add261e4b98572930b0a1421a498382da06d24c0c04d0ae625f4075497f8ae603a44bec6d912f71a7c307487b8a82102443d85ac92f322143054959880e120c4ac45f9827e17e24bbc47b06020aba4bac45502f210824b9c86b043524a620d852b0b351afe35f85af05c224a24b8c13b11a6166a4b7c86b043125961db896492db0eec1ba834e92d702bc11046818de21a024b4c86f0b35259e091807f00dd2596191834c92c7061c144843292c315442b7495f89ea1034224495d879e0c9c1ae495b86460d1a4acc181086107ee0fd806e92af1354204842e92ab02fc1a549538216094a4a8c5510ad9253e1fd841a929b1b7c2e9494b8b06166a4a4c6d50dcd251e25084f903c6093a35fc5b50b62135c26f86be824f049c1c783d4928b0c5c1aa4943855a01d41544941815e086c49fc535066924f6295852f12771074441c883043124e623e8572926f1e640b98854926b1b9c33cc6d50cf124ce27885be926314bc2ce492f86320e6c19b492d89de140a30ec66b057117962f2861c9233244c2b7449f923204520e1c1d503b2127c0e1492b8a8e0d22494c58d0d7f163c16646b18d7e1ac2493c89b06692496203842e8c331b9430c492389b610c2490c4b3072a16b248fc5550add2476091814292370b8c17085ac8c7f08842efc5df0c7d2466447825e922f1aac2b689158bc61b5a489c88704bd177e2ef88c89223160c267859a8cab195412f490f8746047214dc55d0abe0a6a486c53904a1242e34b83e08c73076431c859a92131b1c374490787f6116420e4905843a240e441841c92031aac363867a91ff1a7c37548fd8bc6190a30fc5e70c3d18e637486c70c711a9e43686a691f71b0447cc6e50d4d23de191834891eb0e8c46548f387c617862f0869891270c5c19a46558caa224c2b648f187460ce2309c6df0c2518d6372863491970f8c465867691df21a432648ed90fa1b42447c88f0c3123ae22c856c8fbb1f7400a48e988be15b2473c325012d18de31b86a98daa1aa23ddc7bb0e1a0052472c55d090215fa471c12702151afe37886be91c3016c15c85f10dbe19aa46fc87f04bd2376139834a91b7151c19e843291b3122c2bf48d786ea23561dd834891a7223412f48d18ca61a7634f869c919f0f7c466c6e311971b9434b48c98c9a097a463c32106c5231644586c091871bbc35f48c183e2097a359c6d50d6522fe1d1813507bd1bbe37886ee917b16442a648bb8daa1b4a45cc4070906112a45bc8890d9d22d6092809301b922ce277850491631b4c2f0864f115f07a4456c12d04bd22ae1e185be915319542df85e70df1229e37a86d50d092296191854c9147086c323c5e70c8d2286190835c913f18fc3728608913b12cc2cd489b8cfa191244cc0b9064a0d22365c3af0b3917e60a0806e8a6f1b2c29b45e980b601442f786dd0bd1177602d85dd0bf1225e0b58218912b05e410c48938bce1b6a448c8730dcd19f62f2867c911f1b94326488d8c9a222e37286e291131bc435848878da6221636a864e8baf001402d85d30dbe17c22eac0050bae1752441c64311031b1c355487f8bce195243ec6e50ced21ee1da83bd059921e604c822690ef001415c85d50d9a19b243ac3bb0b5921ce2f0864090e3166c2b6886f8dc621b637286d090d71b44434c6e50c7d0b26164801490cf0e641e283de90cb2194428845f10a52196235845910b1) (q (ReplayFast.packedGroup 6 0x244a558c13307c52abe0c7815d035d2ab60d7801903652aae02681b0955300cc01880ec954f089c1028248954b0bac178850895470b4c1688338954309bc138854c953f0bac17783e0953b010401181b485af0ccc16b833495372a4c1e64a9984ce098c19a4a9781a203aa54ac047026e03ba549c31907020cca548c3c901a1253618b831b129a0342547c5ef0be219642e9831b06660cd416b8280951b0bc417785be921b24343b14a8b8eda002c00980110d112a26096898e94f3188c0ca490d921a29e2543c3c3150b13bc2ab85be950703240744a8189da12d42824a798eb620dc0f4812d015229e253fc8270b6a16c426b84df0b1e25e253cc25f0c9e182c53c4a7d8d3a18ba53dc559108529e64c7880894ef163426c85b2921b24343e14a7591de086238bc00b0e2d29ce0fa889710d219344564a69809a05bc0f481b50bc61944456490d8e8629a44864a71883a1abc35686470cfa087429a898a94df063c064822e94d307a45344a6d8c8a19f44c54a6b806600c40754a69815e04b45324a4b94960d8a533c29109d21122532c16b0c7d2436486878093570fec22e841a932702a41d189931355298e440841c921b1d0c11a890c9327182443e899294c313bc149855b062e19a434586b7055e0ab41a98357087a0bfc13c83cb0196270252fc79d14bb08d43c04a5b83ea22b252cc4e109b228a63c58a2894af05bc20d4a55811e037a529c7a70026002c00886a294a31a741ef4a4f8d02181a526c8f9083523ee47d85049497036c1ea835c949302a41d18332948f05bc41e4a45880e12042184a438152266a520c449089e079427c48a78b7e229c1a94a3f826a097a51ec277083922ce1fd84c502de106c47c86c1116528ee20385f70bf6142c28484b309d210bc224827305220aa251cc5d90cae0a5251bc6630d8528d61fd84408f77002c3dd4979801625e2519c3c711c128c6023813901dd28be026847b036907ae23d880883b307ac02981d8945b212c3f388488d1b00443464a2b86360cca514c0130022002c34f49cd815e086a4cfc4c5133d26062fb82ac90f3057443c47bb802600443dd471780261c5a4bcc01300221b12486c1e9025a097c327860b015203bc02687a28fef07c428547f38902101c3f7c43308620b8c14647eb92f203ba3f3c55d0b821f8e242857e8fbb05bc0da47d98ed61d942eb47d58a860d2207cc0f9037d1e8625b88e0820f165408383cf07251e161af83610ac60a623b3c4090a991d1e10082030ba91cee17282e306991cce2ca871d04a11cae29f890c8e4f1dd426087788e43150c1a544518a960d32226c44d0a76114238ec107058d1c5e00886de8e2709ac1a6470f88fa260200ac73300291b5639386d48d9b1cec36646c78dfa1b1a362c7370d891a8e38486a28d3f1c1434f46df8e421f72349c72f0d251a36395868c8d131c0434446678e2e199a36ec58f13990b3638e82cc8cbf1c6c32f4649805e1922136c03d04d90986388826085370bd414d429785ea0a5a14cc2f505310a56176826505290b3638982cc8027004c166400b80160b32008c011059900563f780148dab1f8c00a46cd8fee0052363c74700291b163f980148d471e8400a469f8f0a0052349c7eb00291a363f380148d131d9c00a46678faa005232fc7d9002919263878014858f0b1c00a426d84da0052130c261002909be1378014857b0af400a426b84d60052138c2710029176e32485da8c0b192430245ed8c9217b202dc69300b500163498004880b1b3420246238d9a188a300c6cd0c01195e366865e8c3b1b7c30e45d38dbe174a2f7c6dd0bdd18c632b86308c77195c31d46638daa198a2f9c69f0be5199634f86888bfb1a7c333407d8d8e01f22fdc6c70d8917de3638664880b1a8c20243858d1a0e1203ec5fb00f917ce2fe807c80b717dc02d45ef8bde016a2ecc5f300b500162ec80048bb7176c00242b985e20ae24e0c2691381272623b89c88d7f09ac35f494785f2251a2f4c0310bd121ee138887a91d7154c47549cd864627324a7c459129d065601a8194832700d40c940cd80660332202c26908090c2e175830a8503098c14044f385e213ca1e6c2ef07990a0e131828284ff098c13f405180620142027c031009d0a5601b829486130bac184430d85d60c32068c03301a1033e01980ce92cf0bdc4b3429b84da0a6a146c26b05190c4e179831286230bcc18840df8072037a06ec03901b9038601c80e0834f00ec0d341a5807606920d1c03b03450f5617b83d4865b09bc196428b84d60a2a147c26b051d13e617c84f889f70be427d441384e2104a1ebc2f707ad0a5e136829689fb0be427e429984da0a624f2c1e313c9049e17b8126916b00e445a4a2585ee0bcc51245f58bea016a4a6c005129a17fa4f9c3af13e5289e101820102e217522e9c5d3000928961f78816944711fc2244a218816056a50fc53308351bc62c185510dc6166235cc47d0ae114de37885368cd7164c12742b9857213cc33586df0d71252637786ce8da71b4c2c18948943b1b9c2ce4a1b87860d72484c90904352866448822091ff23fc2ce49ed8f8227b250bc5470a8612c250ac73d02e61d52509c17310a528462a988e8941f11c42b84a0d82160942505c3cb11c128261ed829d06a527ce05a89f287a703541e9835e86cb21bc2ce435f86be) (ReplayFast.packedGroup 6 0x2b1e3ce82350f021d8c5ae87430c9a21a40b580a7044126ae0b989aa94e3246c536c02d0519297e180847b0a1123be09a80b504be23bc10d49c3898a141235ac4550d692616060825692ef163c1db85b092eb08ec3a1496d90fa0cca4adc6c910fe28fa21dc301009a142451d81b312ee10ec3e546b589021ef43e58301009a14240d9843b12ed1ace09d825e8d5b10f435a86b30cca1bd41a9852d16191a962c685ae84470dac2bf40e58b86088c07287c306ea1a92072c2230b8603943e5855d0afe0dec3a187bd0f3a08e411a87630f021ab43e4890188ea09dc53846ad8b86088c58180e50f9615743868297130a136c26c8407148103963de89850b8612cc1118b030f8a03943e484db0f9a11844b68b6081cb116c07246a596b615fa072c3fb062e039413b83950b571064480833081cb0a4c2ad831707f609dc4e184190d4a1ab434085fd06ae0d4c15482ad07860bec07283ed06f61d0a111c455130a170c386857d0aee088c26d8b47167e1204214848f0f9a16ac3e582990f7a1d8c4ae87c512da256c3e1496d83e21c2c3dc87bf12da1e041208743161e2bfa4b6c16b12da190c2f18a2f16bd25b60b589748447088c3e187c9130a12cc4b686af0c8e297c0bc897592d62d7a4b6cb4d08aa10844ba816f16961e02111cb590445235e32388948447170c1dd89850afa29b42d882230e86090412b42238ec6170c1dd89850afa29b42d887c908aa12cc3e082570446235c4b6816f03d20c8c13982e308421eec35784d70c622b1c3e64a6d8f82150c2c7858d068e0b8c3dd49858b8629b44c287c306ea0eec2d687d50446095a4c2c9850f922d8c52f845516d21f2c24487bd0ec609dc5af8a71815e29c25b4cb6107f611540b987bd04ee107435786ad0c8e19f44a08b5e96cf048c1eb4b638f921ef42e18b030f8a2d8c5af4b658a6e18f25b1c2770152224c33f85e715fe2d863b18b5984721e725a6c2770f7929b63e085af0b6a163c2c683bd0f7526162e187c1168e21ec4c287c314da1d8c2478431030a095a4c2c5c30f8221ec1ba83bb0b5a150c29c8985068e10ac2bf4a6d8b861f0443d8b590f9a122c218842f1606057413987c5062e2d343c0879d04761d0c536896a96b32d645afc74316bb08ec3ce4b5b8ac21e725accb2b0f792cd652d8b350a092d5e14988a6966301345984b55827607d4026830108f603bc306860b0bf61a642848b538b7a0f825a8c5c3160526163e0858f0b1a2cfc4c287ba96731f041db8b38969f136c2d786bf0a8210ba5a6c7bd04821d0c5a48b4b847e1d8a5a4c12d13a307a44e88afe968f1f045a3858f0b1a2cfc3dd83bd0b692d1e2d885af076a2cfa5a2c5f70d352d0e0fa8a2e96832cd412f4b3f8f82136427087ba967b101c2274885910a097a503c7c706d6281a59dc54b06912ce61df87ba940f281c1ef442d869a10b42d94b37891a248a44dc89b04352cd62fd86509667157c1b588a08fd702ac31f825f00321faa598c60b01dd07f60f081fc965f05f410e41fd82aa072a0fdc1fd03f52c9e2e3857f090a0a62592cb270efa202c247885704ee122442e83fb164a218422a84ef098a07c447d84188543192c32786511112182c2fd843d01de0a842844b2d90d221f44a04b2b95fe182c3278a5a964f202c5938b2510c2194c52d4b0f8c1221f430386810bce02a42ad83170526281444982d713f20e7413c80cb13822c3a594c5e715fd2c9e4bd8afe94e305cc53885330a62249c10e4b2588aa1214248848b10ba1df4405885707f61edc13b80a9046a1e6c538c17314e1264e4c9884e964721fc52d49e992f61a7407489e907bd264e4c9880a9643048406e4b1f868e2c761a4872180560a3a052c72105c21f52020c041014a03ba58dc31d063e21da58cc1c902b512ae25584a50a392c5e107821104d52c5606585d69627151c1a548d391a6167a588c5bf1186140a462c94b118a1412587c293009a19a434586b7055a0abc4fc844104f20c1406581910bad2c2658484cf11021ba42cd4b0d8ab20f242df4b0b898205cc2cd88910431299e2ac86810dde0d4c53385be9613133c52b4b078aba113c2248b0583ca068a581c55f06de15fa580c4190a620cc257fc0a915112bf657b859c95f70bac1768aa5146e0aba57cc9490add2bde373867906612bd61d089ee915b21fc4564af383d225c2578c31b06692bbe56e88e095db0bec1fb4aeb86121422574c66d07fe1752573c3af13e12b962b2840f033e112a571c8f910fa09f40ba899695c31b4444586ca95bf12fc2cd4add83e62b6e09b825e95b3013415645998756131c2cc4a9d85d60bbc1ed4281953a0a0255bc3ff156d2b5e5358a9911c12b5640c87e50e522382486c90d0ec52b4e53b858f09c22a2a568c55112e52b3e09689bc930701044c14acd826e1762565c4b501d92abe0da8147036529be557844a898706540d944b594de06ca20bc4c3096a105c33785db0636027419a49b5936a0c22366c82b0026002c00886cc959311f43fe4717901e1c5a486c743121a2b0c23e87bc958f28bc3de4ac589b616b2561c1e915651a363468ac189b6138441180130016004400a468d90a6206c26f801300161a3255fc79709b61e4a55ec58d0b1e28a255dc13b12252ae63a3866c956f058c20d4ab58402080c0b885d6916322c44b04ab3825a))) (q (q (ReplayFast.packedGroup 6 0x116c20d4733842a003c003873296bb1184149868111122d741ab4c2384221b12610c19d0aca2cf62418b3c95a716d456985b0983f13642d74c1d830e0a2421b4b6d880e112452082c109422db25ffc179098a2ffa4ccc46109de1ab2465c12f0746232c0548998946b116c51a4c1b851e0d3260cc2730865305e19480d906cd2ac61818ab0982b0c0c1f046ab88b60fec3554975970e25d2609c27504f621da608c34b06920b841474a4d8d8214ac5264c0f8a8e0d32358c6b10a093036259842e981713244a54125812604924b6c135074625b2602c0a91809302612a80e4980f1644103825504a1248e0c2892293b3222c4ec4c05875e23fa601c349068e02ec1354c018dce1aea5ffc3fb08ae106a4b6c96d07bd2ff612a87ce824b049406f48d586d223525fdc20f04d92fe6007800703152fde05a80a70e9d0a5e01e829697eb0f2409a8bf38b060ea44674bf190fa23e44cb4bef958a0e544ee4bed841a15742038481089e2904224819f0b261284256854d148a10bc1298095005a09ba356c2930ab20f24356852b0a62229a5f5c32106d20eec58f4be9904e1364270897897cf209c26f84d712f12f962c885950d992f8e008800b01892f860b5876097bf05cc101809b04392f7619a853108311a9e29485330d4e15c25edc399078e0f7a574c3fd15d12f6606b856706da231a4e2c9c51221281e1cf8a068cb306bc48a85708ba3174432c827e97af21bc4a54bd392620862353c6a708352f461d1867692070d241a3809904e6240c11048d797a605e407287cf0f7a11c446b870b0f722f1436d86d10c8e23e410c8221083a106c1008203013202d405380b104e609d42ea87c30e8614bc5e286d90d3a1b4444586cf0dde1c2c3dc87bf17a21f1c09a8bd5072a0e641a7866d06da126c58687c497ab0f8c03d85d897a705e407287cf0f7a11c446b89b30f8e2f1436d86d10c8e23e444582190442107404c80b5014e09cc3e1874317a30ddc1a78395077624c43e848d781ca1f3c46b84710f79235e292853301ca1f3c2b688d70db52f3e04f821a979b08645e5c53308392f2623f8924978f05cc2104bc581ca25843e74bc389ea10342254bc180e601d4285443b8876166a5dfc55308ce15b25dec28d05822cfa0a3c14704312eee190836b06912b7e2c28ade9773134c4704bb784be193444583a10d752ed626787c8976713c447047a183f2131c3d04bb1825203725d3c21b174e16725d7c13b07420f7a5d6c32106d6157c59988c716e204a41a48bab870e0f525cfc5c716052e5e075809d015a174a5bec39b11c1297644586288d07161c1e286830b39281e2c3859c92eb16742cd82dd072e19b2072c0e50f3922a62ae87e28e1b07cc5b1468391161a0a072c0e514b910ee295841881cb2e5c07287d10b062df44ba87c304761d0c2b0870b0f721efc50387cd087607d43e387bd06ea11ec0268b9f0f9223943e584ef118a131c25b88a90f8a0c8438686270c7a192c0da8aaf15ba05c45d048a98aae13bc23d81f516ae28dc5778a0b1151281e4ba87c304761d0c07287d117561f1c09d8bad0752281a5d6c56116fa1ef411d874317561f1c09d804d0afe122c3e48173014e26ea5d5c56116fa25d43e187bd04761d0c02683750afe122c3e481731753029c09689bb937608825d3c099072a0d225d2c22104322e8e0558746974317c42ec85d30e8e026c10d4b9f898205cc4ea862910d223e435aca1f043110ee11c876304761d0c2b087bd03ea04ec12f864f0cc618ac328804d0602275435a843b0f911ad609d845501ca1f4412f86510d6a17ec3e484c10a152e761d086e492eb25d407287d1173a1b9605786e50dda1b9c323867912111b9605789310b3a273429686e4973b03941d787d094370e5435d470d8dde1f2c2ab80e50fa2160c27785bf0e1a286a5bfc46f16fd2e6e3238b9982f225aa5cbc2390ec52e5604c822096af0c741e5855909de2d5a5c8c4b717212e4e3d088e1172316142cd4b8f89da23825c6c221144e086a4dfc3a1137d233e467859c9717191c10c4a0781ca1f442c18a07119b23342ce492d860211844964b7d8f7a2df43e6823b0e86171c3e3813b0e161ee43df8239046a1d8c3c0804d1713029c4e780ef0c12182c434864f04422b7455a4b878976252a5c1c9e90dd525b64b6869696fb08ec3a182390ec62df452d48fd91fa2d0a5bec2390ec608ec3a1864f16fa18ac0ae8b430f7910ee2fd847b087528de0258305170628dc2844b85810e03325c1c46105260aba5c0c60101992dfe0b981ae936f156427789b68d6b19442fd864f0cc618ac247876303ea1ad25bec6510bf61934445864b0dde07d407287d10e161ee43df85831296167425982dd096e13043e48a450f96118c2ab84ef0a1216fc1c088e1060a1ef25bdc3a90d752de6139841896ef13bc4624b75841e15940cf822e96e70c041f04b7186c60d74094808f01b92d560538b5491bf237c3504b6f880e0b0426c8b6d948a29b6536842e96d703041a44b6983f2097a5afc58916bd1986444866096c704f412f4b6186420d1a5afc58b11c12d76298843c96b710342a64b59876e0d225a6c58b0b7d1c36386829881cb2d640724b4b911210f25a3c1e911092cfe245842f05be2b1e290851703be13f2072c0e50f8e1d8c5ae874302762b1c587c1e904bd) (ReplayFast.packedGroup 6 0x6d409e80450e8e1762273c82709ce160c411855108aa234c3b6848d1036133c43848d38b0611542b686d11116167446983af101d234e22a856d0b061b44445859d072a205c0f4856d0db621fc17982f704be04ac1f783770f821d3228ac2f305ee079c28a825f02560fca28fc13d0bb9143e016828e89cf0f642cb809310460bcc17c85cb0a3a209c22a806d00c6139c40d848d03fd139e2a88159986a15aa0abc3a913e1024e16184b30126209c0ab845502b22b04628882a82b3055c049851f103605bc413881b08aa12cc17a82f903d215442b681590db61b4440f863111f206bc52b818f07f231b20abc093104e147c0ab881b08e612cc0b781e90aa205642b6881f0db62514318899c82af024c413851f09660bd416182f9158220ac2c188fb0f4e207c2b289f48127147c259882305860b14049881b0d1a12ac24581a900da018c0ff81e911a627ea049c51f02ae208c16282bb082a139c287848501261e9a31bc8f91345024e2b0856903521f3c1068591058601b403582530216024c00781a5045d143e20a82c50576139c2e081a900da018c287451f8eda147c630882709660b0c162896910561a342a887a7033a18dc0ac881e92d312cc5eb896898c707bc470496992c2209a3e0c12d1231147e411851f18d220ac635881f0966319a28fc82318d6207c0ab82c3058a1a3428f87c08c6f05e4118878a8a3f12cc31b85910a3e1e2c48bc207049d18de25982550f16147e0bc87a70472209c0ebc55702b3116448b415790460b0c03682c5038225a434681cd039607f40ab8159096631943b6816f03ae251440f863711f21b443b6806d00c60bcc17c81ff0a3e17045df88268c6f01b4031894f104e1704287c1ff13f5075e3b6816f0b2212cc162850f18de207c63888270ff618dc2d881d71356268c3c5880f046a31020ebc6af0c7605bc0f481d68c6f09543c589ab0c6e318a638c76d129e23e43688bbe98df0bd417c8c6d88a615943d34c6598ca207c635c4871289245e48b894e98cb3194634cc61104d319600785910966154c22c856d0da223e44a781790f16095412882c300d6042a4b4c4b310460b1415d882b12d2139c632882718cf252c37388bb0aa615b423287fa98cb01b40e084b300c60bcc17c848b18ca1e2c11f876d03fe07a428f88d38b8e205c09a83a911a53196259894b0dda18ec6318c610ed9318e0f4816b03ad318611c87a698bf22ec2b5496990460b1415d881f09ce0b1423f81fd128923ee4b48bbe88af07c42628bff08ae23ea62ec36f052d316e446891098b313bc62bc95110b524a6321887311021b9c49440f381e62dd262ac5590f1d314e37385330d52106a53cca790bb131465eb895094271de45098796989f1e5c0fa875e989b1cfc3cb8787145e1d7a625c29708a5310e3b987690ee2310c3bb4c499892312c428846310a5312e22e846f10b131263ba877908ae1dda623c0a7025a18fa622c5af05ca16c2436c04b10d9310e4cc8778926321a44458931043531061db83bf14a530fe2ec8c3d81621d1a571c0af066502b60568ae2987702745154c3988f215cc48a8a2e986f0a242284c3590de2442608c1770e8d2e8e0c1822696e31354218466b894e19aa592c5f50c0603424bac04d01d91f8e434888b044208645d189748fbb05c40b085d48957137426a86cc895311d43ee422b8456104e3cd83dd846a1eda1eac32111422dc40948c11000e0372115cc350916215c242885d07f612443be8299101611543f1855f02e61edc06b875d120220e419088a104560f54440841d04e60d1c1f2838714950f5617d83c306421a6c592809906920e541f2884f02760f72115c7b7047630d4248877d0916215c0b98217090a217414c880b08aa1f8c2af85690eba0914480804d01b6036411588390642228420983d5164a02643e780a5814a2f921eac38d02e60fec2f18881036a10740f3827309560d1c36683b907a9104e42b875d120220e4190804d02e6085c42e83fb0a9a029c59285e3110206d44d5841d03ce12cc139851d069612a42098009018930d62af857e964b190c11047e38abe1f8c46388390afe2c945b6c75d167f08ec3db48798cfe1abc19a887908391f8e2af87e305312c9e2c984a704a52c662a3842e94c311845304a378aba2db20fbc1f7146d253626e8b3e8e67099c4a646858aaa1a1214dc29b164d0036006873291ab0c8446a4a0988222c624a2c2f505f2113232bc3a10b06167437086ef161a1a0418b855907920d4c373867906621bac34e8a09128a0bc401983df07b601e42ec8657052a0b442f7867109de0c2a609c1f917250a8623082a0951f2a645474bd5953e2f5251bc47b146d2e3e1318c1296af0bc45c74b1580662c52505c2ef1415229e2ac88a694670bbc51945d184c617422c5c58b16ad2c6e1338b1a929b00cc4a64a4b8ace292a3ecc6ff0fb107ae23c81ea936f115c4db4b27807a2c9a4d1c45b134526862b389a0935f101c4d74b1984262c62083c329020d305e2b38c169793136c5e44ac189b22b023ddc7c10f7525e6413897897cb164c5f2429b807a0a6a14cc03d05311f3e07287ce986705540d24c318c5a08625dec189177a10ba46ec09911b930be12a85b0985b0ecc1dc8012985709ec0be841c913f227c0744c298f0e26643c74c27906e0c844214c2587f6)) (q (ReplayFast.packedGroup 6 0xa2e0a485590aa20a2c431884f108a206c40f428b901e05242ac855711be0a2c41f88490b862c0c3c5885109161f5c42c478b8aae1564145878b0292212441f85c3160611542a885250a5205cc10e86431102106c25987fb0b591e2e04c80af0f150a2e0a485590aae0a2c42588fd16c2208c4178a2d015e26944238901100126962038481086620040ae89a490470a2c2ac8149109623f45b087e70b862c0c472845510461f5c42949a58a5208743168b429047155c4118173009a240441a81f5102d23f63f385590fae2102425c84b107631741ba882d0ffe240441e8481179228da425c36f06d620bc4008901108e101c2408bc90866212c0ae88fc85170524293852904e60a2c4d2836f06d6251441749a58ab2149c294883b06ea20b44a2c98b0f8f19fc32389cc851709cc0a485590a4a153c3f3828b107621042e188e50afe20f422a8173083a1ffc33dc9a516850a2e0d480e3042e09143f382730292155c3e3828b145a0cbc293854f10020134480847b108e262c203848116de19ec52085f705220ab2145c32f0aa2170c472828b12361fee2c887ce8f8f1f9c139814901c6085c29287fb0f8e170c58188e508aa20ac41a87fd106207d4026817313aa269420e482b905623523e3c54f105e0c845dd802b0daa083c207854d0b221f1a3fdc1490aae153c3fd8445865203641b182110b862c0c222822e91bf06a40718217049520ae01580c4904f0834117480f829215642a885270a520e54407881b105621341dd8827106d20ae1ca81490ab2149c294882b10760dac413882e90570e54293852906ea0dbc4168827815e277240dc863109e0dbc422480f8ab21544407881b10c6211440fc22b0fae2182115c5c70455206e1ca83bb0aae154440d881f106d206e2e1881b10471f5c40287e7100d206e02688230fce239440d81f510a6240441a48239066207e05789ea9037153c2bf84550fce239440b81a9042e1f5c50948178a5230c40da480f8292155c2a8884d109e1fee51687d78a5229ca3ddc34900562c5a3d3c1e90e311e2e41f8bbb106505260b581488e9b04ec2938ae30cf21a643a6476d8a4616ee2dd88ce8293029c0a4474d8b760f7a38cc52914ea097a169c5230a522c2a0a4c13b03d218fa036c3df05a60f82031c2771315003e3fd800f104e018c23b857300da209c007cc61001d01b6036878b0f4e08c4007406d82921b6c43f87fb00da018c23b81f104be26cc095812d102e28941bb874c80db01b44158063072a0eec40b82e9826a27220a4c6db101e191c43f80630fae1c6417481f1016a097c10d82210262052410181770bad0bde0fc8ada85eb04f45b4400f801e1db2162c55110e1024e0f880928587154c438410b85260d4a036c7a700da207c031800f0eda042c4a586e71176284411c882680db018c007876d05ea06742b282c3167a2514413881b08aa01b2161c00f0eda067424489448577132443841cb898e0ec42cf406d89823142007c06d001e042e264806280db018c17b8827001e11e4628400f9056003c3d3406b96461b6a007c2c505860aec3dd8591041a208c1278251058a0b0c036806b0216003c0e548c9987a0882411c2c505860aec3dd82f7104e154403181f508f21f5c38c82e904aa1e2c0b5856d0db621fc323825f0442225c0988c3e902704ec0fa88df16e506565bf8ab7032915de277846303da024a17bc7a705ee2d8a273c15d11090be60aa81a285ef1e9c11d874d00c60bce0fa80dd82d6311a049c4c91189018e27380630e9a08ec3d3406393b21db427380630f1608d43d3406389ce208c06e85c7102e04ec04982f305f215e428d81e70b8220ac2c1806310361f5c38c82e902e61f8c46440dd80c6206c273809310461c6417482f305f2145c28e8455092212140f3876d103e1fec1fd804d01ba204c2ad82930f4e08d43c58173036a189c314862f0d02222443488f90bfa110421e8bdf1356107461582af0322126c16a8b1b171e0f2c1a940dd9046139c3fd84910eda15f42bb80e300c6206c17a806b05ee2ccc1ae835f101e0ca448080dd16c708d43c54a27809a2ea24fdc0c906b127d622e83fb0b062c22031c0630126208c17982f909ce122c28d806d03fe276663084e68a2b061459b44e78a2a1d3417c82f30126208c273851b03ce209c4cec5510f81172e513896a8a2b145441582f905e6024c41184e70a36209c03680630b9615444ce837706e2204c0ff87fb101e0be417980931046146c0f387d70e320ba42b789f112321b4436c83ab0736222c2fe8adf0f4e2384038807913b2207c1498465055d27660ce8c6a933b20ac2a881e705e60bdc4f88919072a04ac1f745cb8a2a0be417980931046139c2e5851692d315bc4ec86d091a705ac1104515904e139c41182f905e6024c28b85c50a36154440b81e7026a2462273c82709ce20ac4698093104617142a8845505860b1415d856d0db621fc3dd859110ea203c28a83950b5e095433b878a8a2b0bcc04982f91046171428a851c91a7209c22a85510ad6234c36d48fb83d226ca469c817104e208c2a888d30f1621fc09a825f03d21db411887a691a7205c22a87d70e320ba42b686db0da221fc323863111f2234c40d817904320884299841d00421d1c2ec81ef16c5234e22a87d70e320ba4246876d0ff605ac44b81e9135a) (ReplayFast.packedGroup 6 0x1d4c2bc857b0a9e269450a8c2b826a1c624d2c321080e26942d38bd70a9a16342c785a118472d8c49245a78e420a242d38924801f0ecc0074c0d89b210d25f7c483080e258c5f7854c8dab0efc36a4bfb97f6214c238880697f711dc235880297df06745eb8b3c97c72d8c2194bdf865215325ebc21117f5003e1dc8369001e002c008826d11412ec61b48b6316c124161dd832106d224123ddc3bb06420da42a687bb16c11b56008800b00261b525cec47d08e6200a5c7c01303152dbe005818a96c70a2414282cd0022004c1354b4f8022004c00586929647102c2a6492992520862581c3bd076a25e2333c0130ccd2bbe1078c2295c711f423c8806807b00e401e836294eb02640744a73829e068a516c1f10d6527ae0f382fb0a4127561dd81e28faf148c294817304321f5c4ea42a5854a106a4ecc47508ba20124dfc32315150f5619083d506c510a61a784290b590d765d8835c91fb2e1c470400f801e30b2465c00f17c522460078b4e83f7003c0fd400b801e002a008c00f0021004e00780128d7f003c35f487b801e21ea2fcc00f0bf101be007806e8f8f049c1b0478b883e09cc1a7476d815e266a0a4c8730dce2442048c0910aa205243bd855710b620243e388630a4e14a43b689cd0c8a19f4031885509061e2a3b6c55101221f1c2ac88430eda14a441b8c2706d2029c10d87cf0aa21ed410688630aae216c2a788730dce1aec1ca83471046244442a4823880e0a142a685930b2a25e23e3c5510f9e154404881490ef61ed43e3854f0aae216c2ac88431012149c294820d0b222734322867d1316018c13988550906101c492854d064e2fa23e3c5510122156442188370eda153c2ab8c270f6a216c10b87c710be0eec2e28a7f06d2111412b47c78aa202443da88370ab2309c421876d0aae202442d87cf06d20eec2a7820d0b221534203885508da05e4482476d8aa21f3c2a880910f6a213410680a70aa202440a4877b0f6a04ec2ab885b033a14a42a7821b0c8a08bc4bd8a828e430d1c0158348888b08342c8854d080e10340f1821d876e0efc4bc41e3868e0d2448d87208123111404881e30f6d024622280910ab21eac1b587a9015e0dbc3b687ac83c7111404885590f560dac3d480af0f46154429385290af61f3c2c881e30f662fbc10e87ae83c7111404885590f560dac3d4836f03c61eb23b6c5270a4626fa222c09102921564222836f0e9b08e43b844458472111404881490ab2149c29187710ee61df41b5876f015e26fa222c239012205242ac85270a521dc43b9836b0ede1da4057874d0ef217043b1859117de11123a6c149012215643b8836b0ede078e294813b0bbd02460a485590aae148c294809103c61ec43d587610f5212243a68b5113e61eda3a6c09103c61ea43d683a30e99177e0f885df1399078e0a48557143a08e43e381e30292024429385290ef21dbc2e3876d0ed11f1e0f18149012208e43bc876f0ee61f9c5ce877c83c705240f1809104721dbc3e38149012208e43b780af03c622443be8a750eea1e2e203878a8f8f1da429385290b861db647284458eea08763e3806283c7052411c80910ede02bc293852903c627ac2408a7500c619fc3238a010439078e0a482390ee602443b784ff0a9e15644ec857f0b9a1d8c1068591088a101c2a6832703c511163b4830111961dd20f1c76f0a4e14a45b78a8b09c223f458c412f83c613e2048c1490ab2155c4ec8091088a1ec43b087b309122e7c3f387ad025e1eda222c1490aae28740a4855913b2024411c8779090a2e7c3f387730efa04be09d83a90ed90246291852901220e54222812f0776208c3db412f888a05242ac89d90a9e02441ca83210a5204bc3d6444581220e540a485230a5208e422283bb10461df2222c239029215644ec8091072a0c840a485290a9e1dcc097c0a7025e27a4322821a8123155c2ac814913b20c84294854f17760d1c04c8a2d088a1ec43b084890afe02442e18aef0f6d02462ab87b1177600ac27f83210aa2153c2e687cf0b2202442a6840715c61eba048c09104261a8a222c55702922874539854f01c605242ac89d91776026410b8b03088a22462948b2309122242222c321088a0d1a591c5290a9e15fc11c85c311231df4260821b1122252a581ca730ab205244ec8bbb013214a42a78a750afe08e42e1877d15df086c43986e7181529ce2ab8149143a15640a489d9145a13fc5398ae388da05e44ea4a73829229cc53ac48909021dd2539c559029227645dd8321068e00ac2a7857f047217343ba8407134a00f43b18b17117928b63d18a2584721da250ec2390eed27ae244876893b31dc411c87aa871b0e342a649058a4a14a41a389050691275e29486418c8208624eac36b064214942948bbb068e241604c827312091116222882a934b231c116844e928b00ec22748fd84e6251246fc15d1489212e292884a914711bc20d484b898a11bc52b48238b3a1bb405388a28293237c0a4804d0a5204b44eb481f8dda206e32388968faf21cc1ca8a1c8f17149c29480af139a1914439867d0dce0cd44a5827318190a2e2458b9e8293155c40285590ffe0524145880106de200c47285c70fae201a145c28b029214a40b982d3043221cc32786e712962e1c26688010ab21ffc3c585c7101f1214581478b90421fb43988a0715dd)))) (q (q (ReplayFast.packedGroup 6 0x259c4aa8c558f2220543f087250ee630fe2b786db0c8e30c461a8c3d123207ce0f985d8987b04c42ec4c358fba2322618c203013e25ca616c0b511a5022e5c280cd011625ca51cc2ed147130ae019803713f21c8a4aac96712aa30ac0ab877c9857055c09a89ad101525564b38b5b12ce15bc36d864710fe2e4c3b587650dfe04d448c81ef03e217643bc88c902ba255450048c9919208625c9c1e9147d2d6e3af8787161311f447d4af585c22992577c58315e929965e484db051a00b44d749678466259a531c6110841259e11b823b12cd28f61e48a3a91071dc43b783c911050ae615c85be946f120451b4967909a259c42187990ef620241e487350fe2209451dc13503d205ac12f863f0c9a194c05888690d3a225c1f08747060617624f9c799106e220e18b888293af05ac23a89a59612133c299892892db07a453248ff816a160c4f9853511fd259e1b9877b06e61e641b9884d06da20dc3e3c1e902d61f1a4aac4db135d1f1e09a80b50c7d16ee09d8523074216ea04bc211065203643e38096927716345ad42d3881e0b4a482c0bb01862a82477c07118a9220e05a896c903f0efc294436586ca15ca40bc02b086514a600580130a511f5e01584348f4f00d453c40718aa201c238cc28912a916e62ab885c8b4f1564422452980221b1a041c0830a3111161dc897885a7067c22740918ece2d8a038c0710f6a02443a082430b46111417a87610b4e14a422a8481090a1ebc3d987a302e60b4c3db89050f52220c3d345a78ec2168c22282f516a22e7c3db87b303ea0b4c3d787a308f616e423d81f50f4a1e7c38385290432205c439804b0dce252c5c884c7140e23822d1c5570f6111163b084450f5a120424287af187a1eca222c7ad0ec202443a082f506e6153c2bf85a30f5a1ecc0fa844518561eba222c7b303ea02443a082f506e6153c2bf85cd0f5a14a420384448b4717043db83a917c2275a222c0e50b22168c2a6821504261a8c2d384448b471eb4190844591de1ea217ac5590f5501c60488071029308e411b875a80e3085c29480710ef60bd422288630b46215449b81490431168e038877b05ea111443185a302d614a410c88730dce252c259855710b611fc2038523086224940168aef0e3227cc41b47198ab2210c2ab885b0a9e0c8441187ce8b4701c43bd85a310bd111610b8529088a215449b82190c86220438c883710121e9e29287d68e331564421890508ea2022222c0910eb6156442183710aae216c39b854f080e168c222885f0b8a136c5e4847f135e00b414683bd061e14841fb83ed0a2e077c4b345a381221d6c2ac884301ae202423d816b03ea14a42a782190c86178c0d7818f104e1f3a222c3bb0f762d842c6858f16c50bd6038877b109a0bd443183a902d6275a17ac071109a1564421877b01221d6c10b85250a52168c17a871910aa24dc10c86431102207c2ac855710b614942a7880908ea107413b8837184e111238cc55710b6136c203847f0862057409a87a685eb1dec42f81f5109a156442180910eb61cd43f888250e320db417a88088e33217c0fa884d0e6a1fc441288090e320bd641b8c3505e91c662ac88430aae216c2a78321088b11143e745a380e21564421855710b61dec048875b042e149429485cf0e32215449b82190c8622042d1881f86da202441b87d788ea28f22d1c8430a4a153c4048475083a09cc13b8837184e2d841a585a3076e0efc05f897915de2d6a38cc5591086155c42d80910eb6149c29484db179211fc4d7827302ba0864322867d0fae0db438c47d784e61564421855710b6149c2a789a50e3320dc05a83348447178c0d940719276088c04885250a5208ec39e8c310eba15643a8836f0e9201c44728755142a11d410c87d7103d01c6048823b0df61d143a585c70af21d640fa82d308f61d5451d874f00e216e60ae8a45096616e4462407183ea14a44eb82190e32205c1cd83ab10e601c43738b92947702441698755080e07d42ac87510a9e0c843a185b9041a23142a684b30b2a164c611493b844602442928529047630c42ac875116a21d2422a84810eaa28544828219103f1d3c321827714c5088e49d8c2d0122153c11d873d0ea630c43ae85590ea228ec242881f142a275c1d082230e9d207e04885590ea2239440f836b135e1d3c0ae83a113ad28ee11d8a3a927730b404885250a5208ec39e8c310ab21d443a48a3b0fce0dac3a78c3f0eaa285449d4c3f812215643a887e706d6136c5e489af005a0a3448d859101c928ee04887490ea61cf4294875903ea28ec50a82190c8630d62fd8c34947702442ac8751186230b4472836b14752bde57b86ba927709dc23a893a987b07d4615c173185530d62dc8a5e94771204048854f0e7a1d2c3a286fb0ea61d643a78a3b05e930c62ab8756985b024411d85570eae1d4c39e8c2d0eba1734618874f0742275c0ae8a15103e2912618c091047615643a887530e7a1d24618875508ea1f5a618c0910476155c3ab873d103e26bc0ae83a913ad207e29484b3103e252a616c0910476155c3ab87530df61d143a5873d0af214942a785c10eb230b43a782f5110228ec3aa8a1508de107413b874894771d640fa87530e9211ec1808a3a85eb14a4328864305ea086c10c85d901461f72616c09104761cf42e0875903ea15643a885570eae) (q (ReplayFast.packedGroup 6 0x25cc07782010bff01cc00c8ba08ba704ec10c8221174a080410180ab0bb2174c03980770bfe2a440764c9d8e8e0862133c26704c61f6c4c587448edb00cc38f876d0df532062a185950b26320244dc0a311362bc2645c489081e327208cc1191915327e29682d716bd325e4f1828c981b10246064b5986462d620d2c4830865046664f81a502321edc0ab87b4823304640e181a51931248e24389228233070c1218118963b1ec43d987ab13321e8a493cb1d16c1046664b81c3034a1ed46528ca3026a0c843d2879f0e0e15bc61889190db61b64323861f0d3a2f6c08c81ef03e20e542ec8c710f660d2439088c90f5e02e4351815d124d04661f18bd500f623242fa86170206073c08c4ca5834a1ed464b836d19471eac3d183c90ade1b6434e86db0c8e1e943cf8707186204cc2f885d9119205dc0b285d29943049c1294b2f8f362bbc3cc47f788da131418087f6924f102c59b4923880e248a13ec40909b210c205bc0b704fa249c59749dd81462772597c0b7165d2bc60518af0992f325c64fc24303852eee0c38bba993b066c2274c97834a325c3d44c9b88e21e8a64bc1c3192e326611e877e992f2f443da4bbb83021a8a5d5c74702ca08620e1c1a503861eb2094c55f17760a64599836302522eaa643c2150a99070e0d28761190e069464481a5026a2c3c32688690f4a1e7c38381c2992b103c10988bc99270edc5b14c9188e615b2647c39513e1033e18b831b019d28ae0518a2a97ff170446c4009852e00220cac46f098a2ffc0ca49dd86362772448c5c11121321e0d28c870ec131ae635856c98ff05d463f4c8d8306062436246d5876e1b52448c48b1121322e0d287ac991309043bf4c87834a1ed4642c135135a1e8a641c58f19032d8c1a64b0585ba0e0457440098aba120400449f393fe27cc42d47f3889e11240a78b048f8f081c45e4009880e2c1c2278009029e1fca03bc0770f8d31fe13e841c98fb1ed43d48aef0f6d241e13b890698f707c448c41a5846e069263cc2ad0bef17dc36b4c7782f2088222bc4ef08ad31c62ec8179119110a63ea8428834b08ec0d24c67875e315661a86ed0d7526960b989a4982b0c541a9491f9192176234ac6950f29225e2c189d69107191c43f8c76834b08cc0d243a7917625821c8c647172a0d2a0d2c1a518aa21320d2c23303490cb61c8832c834b06941d3877a8c670a445bd43a78f3204d4587864d10d21cd43f888250387270431988690c6a07a40b588970bb2080402981c2852330d437641a58466319c1488777034a0e9c3b780bf017203cc34443a798ce0e9a301c6db0ad906961198c670ebe30543b8891f0db21a7436d887f0d9e1a041e486ff0ed606940718883026a0f841ef825f00f60e542fa83490c060c54638488398ce3054441875e982b15bc63382910eee1b444458763182a1d7c0d28bd1088e1dba635cc6b0db531de40887230fbe2f3a223c565041a035c11788c70642111c45e4291852221343b98c7704661e4263bc7250fc220545df8c738db630d643f8647179f07cc4e0cc3504062f3a0f9cc3d03e6097a433c06d10ce238245fc5950a99174609a8c7285230a4406b85d085230a444e08837034a22fc2e84c738dda31ae43f8b0e8ba3270407185d093e711a440445d193e6210a16cc2d90ba127ce39a87f1104a015440448bf887222fa4e0c29106f21dbc37f87650ed610e40d289c10ee2035c45f49c1826a0f2448f89190d9e1b64377869d07c201b44338c72917f159c14c88c68f8f01ec1f043a797a21d7a0aac20d02a90a4614883c904660cbc4f983c9074e15ba148c233065e0a446358842852308cc0d2856701ae1f1c38187830f121d7c3cc84670ade1b3c36886d9111221f434e8135074622fc5ed83e307860d841af831505220ccc19880a101660b444e08441087a0644278887698eb0bec1f147c797a21f1c3bd4c298a962f5c4d046618cc20ab20d2c23703492e0621e85090a56100418282ff14162a1234acc290f2d19962e9862103250e9e36c869d117d0c7e0bb85d480ab0f2414980550dee199434e835906a604cc5c04055826a0f24149869506b20f141a9852d063e2c3406684f10bfe180c309861d0bea040c1d3805500da046430f86a08d2b04d41e486810d2a2f6c099806d11c22d7c2788b0c98e701ec5af893311c131c6045835498db0a4c156471384de1c4a62fcc5f0de91b4e369856a98cf31944b0437988ce23ea0d2c233034a0de463348ff875e23fa633c23b10990de60d28379147b08ec3cc413d8b060f2435d88cf0d061bac09e869d11c20bf41ed4379834a0de411d877a86f306943e38c6d06e60de4633880d0e3e1f6c51e87fc98db20943f88735106e20241b68a3d10852426434887d1211319e4218379105930ce0f08c3297030c7c5c085d89767099413387df07920d4a4aac5b30b62136c2e741a592aa31520aac15503492556633895518da1ddc3b587650dfe1dc409a83c912c21b644ff87690d3a04cc356886700da2eca637c033006e0d62636cc650add31ae3c78bd1105925264a4896098d307bc12f4c6786da319c3af8bd10edd319e4aa89ff11f5319636d887f172505561178155049d0696117824f03c206924aac23312a931865038adf161e19bc09885dc982b2dec3be4967961e1d8a4aac23712a904ce0998c1492ab) (ReplayFast.packedGroup 6 0x17ec1848506925f02bc1cd859d0dda1b9c3238679139a24bc597c0230e8d2c9639e8afd84761d8255ac2350ec126d64da873110421fb45178a3094ff02bc2c1859d12621bb43268a638c8e2b744e68ab512d528be11a87b2936b298c53f823b0aee1cb440e87e90f2a1d5c0fa8bd08d8318a43608a2f036a142402389b491872a344618aa494c7160c120857714c529fe3bf87a50e0e1e7c6334a7d8f6615dc3d84a63911a1d5a307c60f01d1024e230809294af222c5c88ab89167118c4594a438b06223652d888d0d9528c66338796941b1d642bb875693870c5c60249a7830a0f724bcc3bd0b591a9653f83bd076a25e45f386a487bb17141ee48b7862e22da4d1c911099e1b9c35489a28c6f269c26286370d81269e0f889c292eb14e429d85c5091a136c487891b192d243e2e2848d09b621ec217410d821a0cca466c27708ea2444267816f14c522de1d78afc8c2307d414045e98306062400a45d184ca09a421e43dd89b621ec59b43a395c215aa140c29309de11842c585090a0a10f416a8305080223820d5c2cb0b2628320b6c56b116e1aaa03dc911099e18444a7401f87f6117452b4017802e0cbc2e987910f5a08d46534017865e174c08c801f002e1cfc09d807b0f3215bc36d861f1232073c054890e80f7046419785d3002e007c39f877f00f6034611c875e80f704ec3c4878301520e8c53e816d03d2057c4478a3101d2022458a803280a3196c1404017803e046400b87430f9e1e7411881ab0ec5005e08c801f00f603440ae820707ba04ec2f485d111220954113809900a208c43d280170f69014609d85e9003e1dec3b580178ade1b6c36886d90bce21f434e80ef00320e8c09d801700a122463db82310ef9174600f807b023203441ee85d1074605741038255044e02646038101027607a444746578d3a2a7a2e8c863035702a409d856f0db6179c0d580ee87bb04643a0875b046215bc632873c835706ac48c40d182ba0394103823f046a1edc3b08255180e089c06883a30ec21ecc0fa809902021d0409d888e81a322440b787ae80f70cbc2e9807b07420f7403d832f0ba61dfc3c481190e7e007c11c80d10ebd0f764f8879880f701ec00f83dd0742165c19789f118fa209411880d10ef50f7611f82350f4a1d84068c13b0742195c35d86ed0dce21fc2f3867915ba1acc61d81ab006603b203dc597023232a408c8c62803f0cbc2e9801f12ea034403d83dc806700cc592407b865e25d42e9801f01a201ec11f85d080f70e842c1813b119a0f8c521807b134d290e5d783c9074204ec54f85830b3a1bb437385e70cf22aa461d8a42934f167444686b28ba3007c08c875d0e7a0e842e886ba81a304643bf823901a21e6c466c3a10b062332068c79b07421cfc09d89a70ebe13fc3cd83a10d761bb437385e70cf230ec068887f15b9034609d83a107c62ebc1e487890e06034417e878692eb174c00f8b2f12ea08c463e4aef84621eda4bac119003e32a44ba877d15de1dea4bac13b03d22edc0f4813b1232218a41fc04d08fa06d2185c22f0aca159c41f40d18bb21774300867501a225d41854ca98eba2bbc3ad461b98ea147200fc01f0c3632a4655c2350f5932a630d8ca7909a328c4b086db10fe007c0968b0f0ee6313611887ac8c373134651813b003e0394603810101520e8c447811703e207a430d86190c1619e434b80ef194e0ce2626c3a31946007c62687b50f9e08c43bd81e9180e040409d80a9111f097c4478116989b04ec2f48c4d03de2462626c13b0ade1b6434e8a9f0da221f436d85e718760f7c1e48a438bb218040688a4292fb136c246851a91e307a425445e98e6a2aa44be856e803f174c626875f003e0c1e11c877e803f313465185d30f2204ec3cc89610db61b4436c85e70c3e21f434e891901520e8c478811d03e2007c02840178276258436d86d90d3a1b4443e85e707be0f8c61d89c907920c1c2ec860101a203b407480170bd1329e00d8050989b328c2e987910276329c53ec60b0c9e2c3a4d3c797189e1e1c6268a7d134d329e57f8786994704642e9873f18c6174c65181190e7a1cfc652c2310e81328e08c875b0ade31943a940978ace025a631c2350e812a8e3a08743041a164412a8c070b5e16c462283890cd614a22f6c4c716ad01d6274851a80a30ce41f180ef00ea2a8c151830b00a217b433a427d891e09f2600cadf18c52f5611c877297a32df40b0817117a2252c376887f0c8e2b745d04bd1815e131c25b8ab90c9a2b745d088e110e60e6c6004ab990d224c410d839b15712df62c180af12d618fc43981370dce1aec2cc8b9116f92a463b7876d84721ea22e9c76d0232174c417874f0f52029c09d896d04721dba3b6c5d302321db4548875295eb2b1457a8bc8952302bc096896d0ee608e43d64909939a30444b5476d97a204ec05781190746242432686090d2e097c3b68a9097a3174c08c874117ee04d44b682390e7922e62b2819d1171174e2e9884d106e0e8c08c85d30eb6213441b80af02761cd4484864d0c121a5c12f8a9193360f7c5ea83c90c02034410189dc8ba704642e98753102a1f84392882f015e15bc36d86d10c8e179c43e8973044214d44c580230e8e04b448c80ef00e617622e9c1190ade1b6c36886d90c8e179c43e869d0eda099c5e8874f101a04ec48c85d3014e))) (q (q (ReplayFast.packedGroup 6 0x8e412187410f6613bc05781f1025a177c12f85330541172e2e5828c81cb039449787ae81cb005c49080b705ee0394248823916a21e8c31b80af0f562654320cb9b0cfd039617b8921016e039449e8017016e08e431b864116a212243d8464184ee2cb432680af042e1ecc3d287ab132a19fc3238640929b08e44a0c23f0efd24f611c87a2925f08e405b40e5816e08e43d180b7047203943d949219242215c49788ff0f2524be1fa8921816e22dc17b89210c6d0bde05b823905ee1dfa490c583173221cc37386ca922f0574323822091fb08e43d948c3816e22de11c87b68c831dfc383879f12d627340be81690c7f1d1c5d08acd16d118de05b8243090b08e43a042f7847e02da072c4ef08c218da05bc017065e0bdc24280b7001318fc00440b7816e0cbc00b82f7090a03943af8b25015e1de42e1812d03e2177c12f85330ed21ba43bb84e389de0a82072c5c301ca164412a8ad30b5e31141da84d91515121605b801705ee1dd427184850ebe02bc32086450c8619f4440876904ee26543b88b5108aa28044cb489b940207c46234641940225aa242c4e301c6005c17b85c3065e22dc00b82f70b86121407244e3816e2c92242c59104aa16bc6228484832b07a40b581af006a2a940f986230329121627184a7122d02de05b812d016e1214057896c890b02dc00b82f7065e190444d87870012121244dc8c3113518fe2e1863e9187170c60480e50b2216bc2d883b516562b02320c0b701c6005c17b85c3065e190446188b70f0d199e008800b0ccd230e00b82f711861e4c00b85c301ca09dc23a859101522bfc304887d11f20ce44908bdc91870cbc2e180e3116f03940c6c59104aa081c2d885af188a0ed426b80110016004c0c680c7044d190632088ab8f0e226e11a87a28c8302dc265c485046a2cac3d943898f3a16441038c07049e16c42d78c450712129c529448596561e5a1fac2350f5d02de00b82f7065e0fd42658217001202dc1bd823b0fce1e8c3d884690f5e05cc13b83fb066310743578647066d02de197801705ee0fd42658217001202dc3a440098b86122c26d828b10f60a5c218842f005a0a3416083bd129a277c00482d3031502de3a587450df6005c17b832f0eaa285423a8277127a190431e86450c8619f44408bc7083a0fe4299853107f61d5c2ae87e7090a0dbc44d8331016e1d445828a668c832fdc11044cb899608ec644463f8916136c145823510f600245de84308997005c17b85c307ea1cfc3a184138b2209542d785b1188a135c1da852887eb005c17b85c3065e104c32086e9116e0dec11d87b30f4611ec00b85c30f4a1c1c3cf87b109de05ac0fa8017186a02d436486f90c7e1414284812b0262132c17d8b5f11560fd245bc32f002e170c37487590e921d0445b87568dd31ba447248b78ac211ec0fa874b0e8a1bec2e184ef01ca083445b84b30a0a30d436448b78b221d2c3a286fb065e21ec2d6854d072a0c545fb8c350cfe0cca320c8b704761e8c45b823b0f6608ec3d287070f3e1ebc0b98640916f1d6437d87450e961d243aa8a150c83267c61a86ae8827190417b8c89002e170c2094641802e0bdc2e1823b08272a8c39f42f788260bdc320875d0efa202c453c04d02d62ea2209c2f70825190617b8b3e8b970b044a642f791fe0bda283c5830c82167429986e70d52107225ac2ed05e20bbc45342f785ee2ad43af42f785ee172c25a88b7090a005c11a8b9f065e00242c18506896b172c17b84b51186005c46fc48b173e160c4e187aa918708d445bcb490f0d19e631881e9130621fc2f3863115ba2abc2f88b15172d12d625a87af0f62268c3d144b5846a12d2283c5070f5d172e2e58c890e81141e3d587a304ee22da25ac7950f26268c3c342f78cf2141c17b877d015e20a43fa87391186193432788690c1612d454a85d89187296c43044c3955e130a393c46f04ee2d0c5f886288cf30bdc209467598320ab2283c2f716d90cde05a822085ef141c17b8337145e1e5c05787ed10421cc43bc8a7f07560e6c33a84810cf219fc376894b09662914492815d04e625ac449864510e625ec3278add100e1764026860115e22a5a33cc87f14c519d63cb87ed10421cc43bc8853142625ac439864f0dce2b7447e43378fda208439887790eb2090451842f78a0e19d44618ab50ebe02bc3b587650dfe160c17b8481080e0cdc1d5839b0cf2252c60984b311be2df233cc40709021bb437386470cf225ac0ae843304e6250217bc7270eea252c376887f0c8e27344b58201040605f417b87d89187290c33a46e998ba28da33ac5830cea1dac0fa88c308f61fe233ac67516491b062ae8481080e29bc52246758cea1bec11d87068ceb19d43a0879f0482319c3bf46758b9608ec33a43378b3a1bb437386470cf2088410d815d0a6a10cc13983368ceb1d1463345cb846a08ec39f45078a0e1df439c87f51052218442e87b70ac208d411d879b0eba039410680af09de118c0fa80e70bb212d432185fb0a0a142416a8674896b172c4e640e7826e2b74023864f0c1618ac25a80e68ceb005c1ec81f508c613bc057816b044221a43604507802e0f644da86ff0eca1dac3bc8777156a1d7c59281f10a0e0eac3724507815e141c09b825f0c9a1fac52b450796fa13bc2c185d90bba19d449788e1096e2e4446286e908c2) (ReplayFast.packedGroup 6 0x1b52133c56505a5078626d84aa8383317414d410d83c20be2059c56510b5028e051808b8406086a000c00100f202cc3a0810d047a1dfc04586db10fe191c0f581ab816a086c383879f0f4a099c2ec410d8ec211e42b686db10fe2c3c09887a50e0e17643ce85910f3e1d8446f877f040e095412781c1180e040423c856d0da221f436d863b0c3e21fc36786ef117607d400b83d904be06ac23c856d0dae17ec368887d062e028416b8355066502ce00080b3021a08dc18d86db10fe07ac1af4031806200d437f81f508f206ca1afc0b50c8e086c1018201044205ac0bb87d8863715b423c88c2821b04340fc81311231043637d874b0bb2043423b8748821b1bec3a280b50ada1b6c368864710fa086c072893e816702cc11b810c850317bc33884ef05020a7e282850905aa0c22086c2310e7d02ce05980db8f0208cc3a140a18c0217ac2b686db0c621b3c34080a08167000403c80db04661d7c62784790ada1b6c43f80b3019f04c458740b381b608cc3c487030bb208cc3af84790ada1b6c43f820d002e0f6412f86010bd611e42b686d70bf61b4443e86db0c621b3c34087890e061e0c067810d014302cc0508111170a175434289f9155e0a7c027410d862e26c416b839d16ae238425c8504819f11e42b686d110fa1b6c318861f0d9e1bbc45d87890e061e0c3c780d70ace08bc0c781af155a057c2ea80a10636043406740db81b61cfa1aac395073a16cc5ab83cc81b71cf423c856d0dae17ec36d863110fe1b3c4448591041a09541278c07154607d43a586fb016e005c1ec81f304be17ac311813101b6130c3ab85650e7a11e42b686d70bf61b4443e86db0c6204043a286fb06aa0d4418b8125045e063c0d78aad02ba013c5538099140a224c16b839d05462d5c284435588f215b4368887d0db618ec30f86cf0dde070445d874b0e8a1bec0d5c0cf0132043c113815d03a9033e2fa8691193e2a6c2df81ab16ae0eb4067833883570c641ce838481b71d2c37d85ef0ce207d43a2820d0b22005c1ec843909de141428484b305aa16cc18483bd076a0fa41f386110a520a643a88c1706be036c0d5400180f202dc3ad8001016e0b6e4c5877a83d707e408dc13104bd03964648b2f04350076323861f1192086c08a801d0e8d033e16d811a800302dc3ad87b504661e6405a80010c9a21a44694001816e1cd4412875b0f6a08cc3cc87f1186a1b2433f80b503ea2f3c0f9825f0c7a18040988c9f01ca033406780030002080c4ee82d70a6e0e744708b5707fa1274547847b0a09039605b8735104a07d43e787b504661e6412f81310bea1a443f88bcf0c86178c31e81f3186a1be433f80b5041a164400b83d901ca210c54d80d70ace2a142df822f10b613b40c78b7f10aa101c0f5854d035e2ab418a81610e8e101429b40e5816e209439a85ef0ce21b24345867f03ea0c5c4fc835505ae0cd42de80e5147211ec14e850881cb1b2435b81f5016e209439a87f1002e0f64231861115d501e603c88610736039405b886310521fd439c8018879b12cc2824019815e15bc36d85e70c8e21fc09689c712e625ac00c863e81cb01e43cd80e500f22bba1d5c12d015203a21d1c47710150e6e07280790eba0a5611b87b684cf304446440798b061b2c05b80790dc6217a03cc9210b060cbc4cb807901c602bc4b986e50ade14d41d586cf0db61b4437786470bce21f44458a8d12d629ac13383351722008c55c40798b061b2c0728921132e01e437388bb011715b423b87a280f31b8c1d186bb0736252c5c885830b32005c1ec856f0d9e1a043778a8d117219bc30e80790c0a197434784770a02022c14a85bf13f20f3245cc2370e8901e62c186e3129613041d1856f0d9e1bbc546892f0dae17ec36d887f0d760e6c5c885991826238412f80790a1213a411b875711721d524cbc92101ca02dc3f88735104a265c4cf875a8c7f080431f499f83e2302c5be86ed02ee059443f864715b62e824cbc0b7131708dc3da498395262b5a49ac6ed10fe2302497c2370df524860728ae7016e1e6431bc2310f69039605b80e50c6e1df439c87f51052218c43088df88f21ba6639856c8c6f039431b88210fda1de43988c668c6f18dc05b877b0dd2230e23b87688dd302dc3bd82bb8b060aea1d1c58308be0e8a31bc63708f213246284637816e1fc439a882518cd0396072877d10c21ba431b47338bb202a44bf80c9045e063c0d781630baa1ccc61d82d7073a2382374c0b710c601ae23c806b0ad918de07285df8f361d742e5c2330f6d039607287790b061b2c05b885f0dce22ec571856c81cb02dc0728a43016e03942c185cb15c227da2e5c0b70f320bde3ad82a184661ed20ddc06b177d0396573877a816f005c19780b701ca123c2e585c705420f7426d890f030e0a3418781bb0a410a8631b8017016e03942e585c704720a2c24782f70542157420388e518ba2cf40dc87b70f560c5c2ef42a1816e08e415087b08b970a8405b80e5002e0cbc2e585c304721ba43d845cb918618dc17b82a101ca02dc497848f0f621ecc20384c912961bb432389cd12d614d40ae85de8543039405b8017065e10e415085c711be0f7426d890f030e21ec2e548df816e090c11c87410f6e02dc00b82a101ca08e446f45df886210cc2598273129624d44c542a1816e08e43d182f7016e)) (q (ReplayFast.packedGroup 6 0x105c3a9829f0eae04d4472856117fe1d640fa825f03b211ec3a441d98ca217ec327862b080e12042b081d909d21b0422585a109c213641148488853f07d4277895b03b3297c3a44055882e1d4c3aa80550fce1d640fa8135053e097a02ac4170ea601c405b874f0e961d1437d875703b20edc3a4829900aa0e6c3a841d98eaa117403880b70e9e12dc2e081d8896f1d5422b8758882f158403880b70e9e170c1dd857f08aa105c3a1820d0b2216b421184e109b212264528528882f01c405b874f0b860eec3a587450df61d540ec87570fce1d6461a86af0d920a7c0cac1950c5a2f3a0ecc755035228543a587450df60fec48185430b5a12cc4d586af0c8e18ec4e081d90bb10c2e0f281a90e7e1d2c3a286fb048a0c2c319875287370c84525430b8ac20c2c199839b0e921d643a587450df60cb623d81f5186a0cb43768a07129617b425981310096139c522439b8ac20c2c50683338b8e2362196c1f5118a12dc2638c350d921bb42848a07060a2382185c5830eaa275c3a44291872a0a442ce42f78b0611bc58584c10a66271216bca5d1295079639f8071016e1d3c1ba836b0ea61d443a483c90e961d1437d8a3a827b11a414986ad03ca13c41d2813c854325145f641e585261ab428084f111c221b44d4870c82c7058c17b41a78392282425881e5034d0a7e23781f504461d22120c2430ec1088e262816f0c9a193c32888f90c5617ec21081b50546142a0ddc0c301761b1a059c561016505d6573875c806f00dc01a8440809f2efc36888f908ce0fec63f86db0c6221fc0b781e9161e241c0da8131009d058e1208c62818f031c3a082a10efd031e0638a3d0e7d031e11982350eb502562b2819d045d01460448032803314bc546400180020064096855118f500660288019013a000404a864d10d2186403880b7104a1fc439a80a3814602a409689090c2a17640298115023a02b61ce8102813b0c1c3cc409580d6000200cc00100a202a409680950aa215bc36d86d110fe179c43e8aa915322c3c3af876b003102560008051015204b403c80b700e21d7c595878680f31e644b6877a80d704b4460405183e200044ce804780d61ed40238079000202dc29385a305ea1d842448b51025a1e8c02887ac80d708d4023863e80a30c0447a8a48808f000407181a9008e01442b4824880a3011c000821709fe1ed426587a2808f011c2a8800100f208d453d855710b602543e74047808e01ac3e7404780a208d40008079008e0254035c06b0001025612a85910aca0814071832f012a101c30087c7044e0ca419380c717d21f5a04ac855104a1fc439a8809015211bc13b8aff0e4e18240b1817510fa23e419a8bdd0632105a023c079180e09542c880510aca10e400b83d9040a00040fa80e3065e0494117818f012a1534203809d08f215bc32c86cf0db61b4436b815d0d02179c318887d0bf6089c61581b3155a2a9404c804d008e2a642f78671053e13b41cd883d025a1cca04ec0510aca01e42c88205065e301c04a854d080e00040718125045e063c12a8235013a210a04ac0950659027611a88250fe21cd40288439040a215404e846f000207d409681bb0bce010405641bb800202a4237831703ea19fc34586c905ae0ccc540839d073623843068047044502b605485e70c620eac54a81af02c62c5204ec46f062e00040fa804d04ee06cc314862f0c6221f405685fd10f2265415883ff013a0c142eb405180a21f3c0dd87ca80a308d400081a900f2164412a8c07020201442b3815501920c2c33b46118016004c550430b8ade1b6c2f383aa80a306a403c8255040a16441278c33180e040411a800103ea038c09286110cc2105433b84790ade1b3c36d86d10dae1a042f3863110fa17ec6158aa503760c2c18b80a9152a0cd416b80510bb106ee0dd80008cef01e42c8800103ea216c2778463025a19dc05485b3072a223a33bc1f509662cd2330c611035201e412a82050b22093c619800101c6301c092823503ea13fc624866110b6207418588510ade1b3c36d86d10dae1a042f3887d0bf62a04054839b862e2a5416b898307360d4a330c235000207d40dd88b310a918460d4807904aa08142c8824f186600040718c07024a08bc29d823503ea13fc19784950c2219dc0ae8c390e6a198442d4677844e205c3f74661800211ec0fa804d15f61fc4421867914c11846000823503ea184442d885102de30e2308c00108f6013411a86110ade2ca436d4611908621544db829304ee198203cc4ff00f201c42a886110f321dfc068861109fe01e403880010a4622343cd461189fe01e42a886110f6a19dc11f87608cef000427f80790a46184444687b68c2313fc03c8551046a184431fc2310ef5184627f80790aa208d44318523111a0002150c2410f69000630880010aa201c431f82a10f3118fe308800100e218fc32ec23b0efd18fe1208611800201c42a8875b18c61cfa300c563080e2f7c646400189fe00022acc5670f7504f62ac813c8b332a7c43340e584c60392280c3970d05130e2aa87c0895701c433b44138b8a104a24ec071186109a61348ae8888f0db422344058aca2fba1f4c55b16b90f4e038896e879b171435241a5880e06921cdc03714710e162ad86aa84570dbc115435580e227da18dc37107a50be62ae8c8a85a706a44f9429b8776) (ReplayFast.packedGroup 6 0x12de2c1848993b226921fac89701a10ab6026860b0cc6264446e82ac81a303441fa8792890b1c846014457878a0e5c2f0442587c22d1415740d181a2109422b445d8f562fd43d6445792821d82068c42501a1111e11a875e888b08d43c78bf50f21034611a80d0884b1094455442b8fbe2fd43f04425804a105e23a8a68874305bc5a341e586ea07921cdc36b0abe0f52198c36b06422ccc52582bf070e249a09ec55702790b6e1c0831d06a503fe07f8071016e0b6c548424387f6116c12142db804a01c405b87fd045a20c216bc071174a1d1c5b2422d82e6289a07fc02501fe08b43c6879b0f2216ec05b422d847e03fc16b8523004a0b6c41c88310ede08b441742db804a0b6c42b89930ef90b6e16d8024865b16ec3d642db8a4e0b6c3ba87690ee609dc1d08af685b70b6c2dd884685b7148c466822d10010b5e01280ff016e20e4418876f105e160c116c4cf15e503fe07f822d029202dc11183068487133c4e2422d81fe08fc3c680010f2d058e11887a881ff009407f85c702c6155c11188ef101e1e52111c5c7046a168c40782f482c702dc0a4c78d046a1ea207fc0ff02920004429816f0ef10526418816f0edd03fe07f8525029228bc3cb414980021ff441c88310ede130433d88a281ff02dc3fe883910621dbc41a84c105ae2d0a079c40916e101561d98444804b009402a8242804b01540b187990ef605ac01280550f69012e5af85be808b164412b4025829201543bd81630f3201c43ad8119009601141dd80250f9e16440d0885f03ea0ddc44c81910d8a088c14b80f31086202419686b70d921b6c37c80fe8343171456240f381e6067c1338b59069e10ac5048b6283230a2416d40ff88f61cd43f8885b18b20a4c5c040258096058c02a879910aa1dec02280710eb604641bb88250e6a1fc43e7859101fe125c61a85910322111c14b802481ff0eec2e281e310ea0c8c5f340258aca0eec1bb88990e6e099c36280bf12560d3c2278025034208b42fc80fe8323202442d829903221adc35789b71356217c25985c510e90cb60b180550ef61e6441287350fe230d216dc0bf069d012e02a804b0487262c3ad419589de118421e419197b2210a025c0550eb6058c3cc8071023201141bb87cf0f6a06440ca83950096088e106832117b22d842b380c790460a62025c16300aa1e64431877b0e6a20943f88c350dda252c259819507621d6c022819100e204641bb839511322024063885f0f6a1cdc42182970476216c16982230802012a11dc40708fe26bc2178267045300b4135422382c601543cc88630ef61cd441287f1186a1bb435b819507622024038885b05a60a4c21e84f1009707a4025419580aa058c3bd879910c6209439a87f118a9064602a81630ef6202443185830f32275c42a40c780aa058c3bd88630f32209439a87f1186a1bb4605404b940e23840258131110901160b180550f3201c43ad8119106e000442f80c70446218c022815d07ba05ac3bd404580aa088c43180c7106e000442f81630f3201c43ad81190b8a136c43d8045091a0f7448789e312ea0a34160830f0a42145c56381b7032a064459e404580aa01143bd419186e20a5a022c0551012058c3cc875b00e2046441b800110be088c43183370c86178c322867d0b8a031c41287350fe21f3c2c88af5158a07a442d82d3072a06d40d78045009606442ec8a2b0ba9088e02a81630f3223fc41b40c780aa1d6c16d8055018e20220ecc12b161d06562e2873709ea13dc2fc8b0307ed031e02a885502c61e6441b847502e609dc19883ff066e190c2f180c7104a1cd423a81e9095206bc0258a78818f01543da805510aa01543ad823700aa058c3cc88370ef605cc22e83fb066e190c440841d04ee202202ac0550486031a049c4ef01261e8a063c19502c60154063823b0ec21974038811903b2088c32e80710232076411485c311ca1ec2114c7b30cba08a43db42ab89422912120c869138108a63d2879f0e0e1ec419687a2818f058c02a80c7032a1974038811903b208a42e183bb047609043b082ab0f6509062e18240855713bc0fa84630f9e16445f088750966138426c850514a61b245ac8647172908a602a8b3f00aa2bf40b18055018e065432e80710232076411d85770f660a2c3d5822900e204642bb87b3066614f42e387a50b060d241a380f704e60fc41fb83c305f61e7c38387a3186a11a414986690dda1be4155894b0d76281c2df804b09360b74470437b868e10942a6430b8a86164c2ca829196c60d1a120c3330a722b120cac195052201520cac0550486058c02a865d048208ec3b081d9032a0c2a1b9c1e903690c2e03881190f66088e2e388a90f61065623781f50f4a1e7c38387a3186a1abc364822303290906120816300aa031c32e823b06161d841fd8071023207640b9845d0f3a1ecc3db85910b8e0eec43a890309be135c1918a528617058c02a84570cb90906120824300a90a7e05f801484830154120829184761eba120c16300aa1974038811903b20a4412085c7115208ec3d84241853e08ec120429f8cba05cc17b823b0f650a4602a823b13ea1d82114c7070f3e1e942c1829083cb171c45440c780aa031c03880b704761ea20ecc37306f623bc08c405582c60154242873c80ab1cfc0f2830b0eba1d0402a8071016e1d3c2b08bff0eb2))))) (q (q (q (ReplayFast.packedGroup 6 0xdd406880250ac21f3c10680eb02e20a64203800f11c905c6190895d02520ee43668be50ecd04a6185828a81d7202c14b85a7108a158407f883906ea0ccc1ec82350f36218423d81f5009a1ce43fa88290542217427781f70bb204a45a18aaf02e21f7458a809b07d2181c07541298c4e18ac44486c3050103fe00080b710c208ac2d34093804a03fc049812904720bd41b583210abe08fc3d6813b05ee1dfa17ac23908b905f6053860f16f504f626e842e8253024c07f80d1004a04f43e780e3025205f4190855f175a0a642408407048a081c2a685930b2a2d8c1a58225086505f6094829702fa1574240840711ca11243f985cd0a1a29120bec2f50b461d843d1879f0e0e1eac3d687b1009a04ec0fc41298ac208340be8321007a1204203823511ca15342e685930b2a2d8c492834b086613740148b8e807b1584190803d041a0a6409488c71666292c04783870b2a2d84390854d081609aa17cc20d0ac2120420388e50892173428684f5124a2d8c0e0c595114905f60be8444827b024c07f80d1004a1f3c1b5829703820bd42d182f907521d843d587ad027a1e8a1d4c1c107510be62ae8481080e11243f98b07086210cc46d821305f10ea61b582f50b460a5c3b0877f0f461e7c38387ab0f5a081c026813b03f21ec42ae8481080e11243f98a4511b610cc17cc4a10a9a0ae62ca8b6283f30f24149846908ae109435682fd0b4107060fc836b02f904f62c1813b0792233c1cb83a500e21224026813d04ca098c5d987e90d0e11a44c0413d8792204c0388583038204f437686f90571090e200843c82fb01c42d1842b02fa2fd45bd877111061bb20bec725100205f43b941f986d61112049c0ff01a207e404987cf091e101c4b1837511ca07942ae823902920a5c0078215042609b20a4c55d05f2290435185930485024e06880ff03f208e40a4802501261f3c1ba82390f660ccc09680a70e0e1e7c3d2821704b61cac080801d03de014c24f401d8bb20074376894b15be281c5dc41f98f9e052410b80ff01a20094071824506ea1584106833303f2101c472800f052e0a82007c3210a9a164c18583e7001d0a8620384810ac20a820fcc3750ac20ccc01281f90ef20cb640388210fda1cc40bec04d02f907e6120820d03f20092145c32112ba1d9c5d8424184821ddc23d880484831184231876883f30a642b081f90eee20743f4872d03ea029c52d80e70c9a09042ec41f980e2160c27781f90c96193444486ef10d2222c2e88a8d150a252c35d8b91098e0e043368623014e086c2998201087e00dc4e0819283f3160c52d876b0dfe1d943b4812d014e097c0fc85d90be2184c145877116660f0c54286f3111624c450383b118250a2e053812d09de162c3d0894b0dc21bb41f4801d0196040a0a4c94d0291090e1928c868127024c3d841498f9e03fc068802502920dd412181e509160a2c19987610a7607a43d187b10f5601342348293025a097c442864f02ba198c33a424384861d843d98439099207d43d187a50e0e013423d812d14b62214327865102be18ac2fd81b30a160c1453c424394fa1d820a4c0ff01a20dd42b08333041a08d4382875f0f2e090c0a484070a9a0c8414b8bec8487164c2ca830b077228a20a4c5770f2903fe07f814900e2174a0a4c0ff004a0524121823f0f19090e05b82390659052607f8025029202dc2dd880116921dca07fc0d1004a03fc121839b80e20dbe05b876c848701c405b87fd0ede088e02687db101a1c7c0be41c190fe191c56e85d9174a1f7404d8b8c82fb04b45c4416980021eca07fc0ff0f521dfc00080b704461eca07fc239088e158407f833302fa00040b4417d846a1e320b4cb49100d03fe1b782350f1a23bc05b40d181fe034445b877c81a3034407f88570996202a09bc1f5188d03fe07f87af07ea05a207fc0ff026e0dac2af832101a20094071817d07361e8c0e083a90f5907060e087b302f211b20bec0ff026e03440be802506d6157c190824317aa0ea609d82f6872324440f786ed0bb2191c5d242f7814e0ea45c18b7a848728941b5832102f211b426683fb08b6240c1ca85070d7609cc1c886ec82fb00940be822d09cd05f60b982f7112e201c0f284b6826f0fd409b87af02d308e43ba413781a203fc01284b504861e8c03885a30b061e7c38387ab0f5a04ec1e488cf074a0e5c09b817d02d212ea09bc46d026e140426042438f4605e423687b303ca090c3d844b587ea03442768a2502f212d22d1c583151a205437b813b0cad12ee2d18b8709761bb437589710c8e1a7403b8ba08b4719b447087470baa012404d89ce896b00942c184b50b4608e43b244b580e22a3440884b50df214d45c545a388da01c43a6824317aa04ec1e48489098204de09b85830fc60f24181890a8a03116c149858300e204ec3f183c90d5a140434b806d07c21686278830311c113b61fa80d101fe28940bc84ec89e72c542ec8747113d13b62368243099b13340f28a1c899b08e43bc44c18b0601c42ec805b174a1af431e88730dde1b9c4a58b87099a13cc50585be88db1304236849b9296314c49443f581a20fd427642b9961a0ae424d894a89db200c01281a91402289a1fac0d107ea132c273c7f90fa61c543198800899708b401244899552293c63743f581a205cc17b858301fe0fd440381e50911) (q (ReplayFast.packedGroup 6 0xc2c8800914f601041dd885510121dec23a8025052e210c0718255040e0f342d9894710be125c25981f501261ed442d87370166099c22489050a8e2a9c1a6873b0a1d024e4db84ef0d610106004877b10aa2024001802501c620dc00080171202217c2e28799031a1f3a01ec7fd0002201a007c5430b1a163c14840098006009407187cf001e0024247823f0082157c0658b51064200f45d68299080e32544b188bd042a09b2020c591052e23bc05b83070eda08e43d187ab00821eb409d83c90126170456283951882029c1ef827d122e1a82049c297091e2c742038963029101062c885c3077621d40758ac509661ec43d9812d08c213bc0f88b410a09002601280030f9e003c071804101ba0024122803d86420dac2af8591041a22f42038299007a0eec14540098b22002403885570f1a1e5400087970b822bd2020c02500061f3c0718041048a003c02088ef0012024c2c880e30ac2083408180e7091617045ff84db158a0efc1db8341067610dc217811302a62dba073c20d0ac20a5c1508c43065a310c09681f50482049c3fc87d30ffe029c6238a5b0fd6039c0b0864f162a182c074412783ea013457d8b5503ea04b441d87250fc221240538c4709de07dc3f5816109e5040e2e18375077621d42bf84e109b2108c21488a51195024e2c8877f0ac208340498791020617045ff8ac5077e0edc19d81131451040e14b82a10d29024e2e18375077621d42bf8a5906460dea004c0b70ede1e342e9800905e620d2020c2550125003e071800f047e01042af80cb06d608e43d7877f07aa0a643f387b301ff07c40bc8c4681970e6c1834041801e24f4007823f00820c1c09380ff025a08e43d787a50e0e1eac3d6804382f20f2405389bb0442010c322864312f61a7444080e900da2f6c1f080cb04d20a9c151841c81ff16441ba80ff0a7a08e42bf8491025a040c3d94127801e08fc18385c111fa04b4081c1f104be1fac327860b014e311c07780e902f2059402487e510322c5441e4041847e23bc1b7400f81c6003c06e80410ed21e1c401807102e602dc3fe81290b8204dc403404181c6003c06e81270082040a094c59106d60c8407f855f0afe09141068331117a110c14c40ff8b862752020ca0106420dac2af8591113601043bc812d014e170411081e301fe19141ca89e8824f040c03885d3016e2d44418876f08aa29a206ec235180e037438488b50b8617042bd812702d21e1419087a881ff1dcc3bc8375077621d40f184df09ae26fa06ec235018f09541c44093852e164411a82070712093c2e185c10aea15e40868cab163a113c22684af025d003e00780930f5e1d843d1822d0efd024e00780930ed21e1c0f480dc8127003c47780c7012604ec1e4848901fe280451387750ed61d940538c47175208840f780430c8a190c4bd869d110203a403683e117b616640658269054612f420f40ff8ebe1e4c23a804d0741024e00781030126211c20b87728127003c47780c701fe08342b085c306ea15fc22a8a010ac204b40538c4712da08840f887750c7a024c26641038ebe105c3c940ff816e1dbc111878c818f1dc43c78a47008307a4623400f846a09543b087a30f560e242e185c119561ecc09d83c903ea1acc4688b728007003c00187b4803b0dfc5b14003808203fc0078863004a1f3c106800306a2159c00e8837184e0154426813b046205c43cc409d872e021a00ec8ff04620272001c00f01fe010414b8c2110b62024012884310c6209439a87f1018e1e6409680a7000603bc4e78ba90c1608040bb864f18d213ca001c0a7025a160c02180490bb217d4279801d0c2e000c0b2840302060c7416b40c78462010602087ce810f134c25f866e8083003c3bd817d01fe08340078809004a0134431882501c607a4020884d02761acc4e9864b0c9e194c377860b0c561a744c88099010e031c1a88567064200cc5658ab105a60e5441189da818f160c40488250e6a1fc44218a7b052e0f240fc8b0d16e6216c05984e910be101c5114041801e03fc10680410ace015619080c700aa044e2c98766818f0da41908b61018e04a2020c1e9001e20240128843009a218c41287350fe204b44e9825f0196193432786351116182c31580ef0082252c35d8adf140e134c089866f0bb6057c0d6814b03a905f60078809004a20dc5a4877a82e3159c5f9817d078603241b38095053103fe00787b5001e215407f800f04621e6443180250fe21cd4412891102f21bb41c8887f0c8e097c5d28acc81ff003c3bd800f1012218c42a80ff004a013412e891114ba12a207fcc5b161d03462f786710619024e14983fb0d0222241c2843d031e16f44fd822e801f024c45b8093001e0344012877d01fe1f3c3be87b70abe213c405820d02e2120420381b910720dac190857f0a9a17342c9859503c2308a0dcc13b13a105c62dc80b710720dac01e40ff804a024c00780d10f9e169c05b8839109e0a5c07f885d0f6e101c240855d05f208341508171124a07040f04171850a0cf45f2854c81ff21141e485a71016013409d87390fea20a414984691332109435688610f6e0bec17e830309d213c42458561041a04ec470837f078a0784345851b0bce18c40f38aca801f024c45b800e81d7123c2ae840703ca2cf4520844903720aaa007c0930efa1edc04980ff1072) (ReplayFast.packedGroup 6 0x834050878f06e2035c2b389a1063608bc1948c3312a5028605089b0816b29b4218403d84661eca002c04f00a600040628779007a001411e8796800b000c2a8856f0da221f436d86470d9e2224000877910421cc43f680b50956127419b80c7012e2b441d6839d02ba19b413982790a6608040d2800510b2189423284f1032610fa062c0930006013c03180c50ec6171426d89a7121e095c35f40c58b8a136c2c881a10b5e0e541de8255018a12ac3af40c589b6171443d890f091a325a049c0c501261df439c87f51052000c2a8856f0db630d42ef40cb8d9e1bbc54640c7816a039404b40c580a6024c14a40b38b1e0ed40d0405380a6013c000875900c617140018aa30e861cfc2c881a1072a12aa03ccbab0ba901562388748809f013c3d4874f04661e3441880030fb61c7c406874f00fa01e411b876e809f01540318001009e1ebc3d985c5018a1dfc0018551016a02cc3d140c5818e1e72027c0c50466013c3c980030aa215bc36d88190fca1ca461a82370ee9013e0628233009d02de05b86da809f000c2a8807d0ada1b6c323804f016a31da027c00300fa1e24381878704ee08dc3af80030aa215b436d887f019e07cc2f580030aa215b436888f90db618c40b781e9009e10740d783ff14f1031600185510002015403187550e861d64209873f17ee02cc3a440b78c8e31da059c47104ee15b4368887d012f0cd429a8ad081272b9c00140638006154465140558006015442b8ae71061015602a806280f3000c2a886e880c7000c0318079012611c403e87a28127000c2a8856d0da223e4445891110161e6c13b817917960f4a03ec47308e208dc3b440558006154403c82330f4601543db40798aa21d7402a874880c7154441c87fd00ab160c267847110e1014e0ba8002808f2d2c36740438b2209542d9402582ba2e2a006c547081e1212004c1f10ef1000e3e78009004a038c001800d001e010c0238055109a04ec2c8879900a625541db821d17d2102405385af00f2173c59b848d030e060421786c506820d1404b87b480ab164419083bb06d223542d983470e420b8c5f58be9020e0312023c009001e1e6403885d3000620dc000885f079a010e0078257001201544268053008e003c3cc80250006029c0968591001a010c190807110121ed42b3820d080a22f43b3885b05320fe4205806310be123426d807d01b23074362407d841a159c117836703fa3282031ca2d03e2138a02ac053004a0024001800d00860c8400780e307760da446a8721018a085402a85670f69014e0238009001e1e6401280a7025a00341a88809104a21540bc82210c8a190c4bd85e51102311c07487b503de0324106809500a2216c08a81d31849011e004800f0f320094053812d00f1010e00782570012010c3bd8003001e1e6403885d3106e000442f85c51012209439a87f1004a16440238855121e29c41ee4047815e05e413b8ba90442012432286430cfa220403183390a620c641d6841f097a2382021c009001e1e6401288a71011003e04980090086003c012800d0006038c02380530f9e0c842c8820712aa087408985670491014e0048809004a1dec026800f109a04ec42a84750741011e0048043001e000c0068809004a038c41b8001002e217c29285270aae216c3da8205008e215426d89af0c0216444864047840a1dec026884d0276038c23a827710f2179c318898f01322a9c0ae8372801f000c006835100121cdc01280e300860f3442f8001106e309c1dd8369090a0d1c0238a77001e102c5b18559079e1b7445a8784808f002400683510006010c1e6885f0002309c41b836907760d1c5f582e30ff616ca021c0b70005003600687ce8083150c2c68c82801b0104004884300061644006884d008625541ca802502760f241ef86a10c3e21fc3da820d04a2040408b825f014e07a43cc86370ef5010e004800d109a009409d8a7b008220244218297104a1cd43f8800304aa1e6405387b500f2308442d83c9008e0a4c053813b008608840bb816509e5011e09d804903de0c0c029813300fa1a6a021c3c90c7a191434086ef0d3a0d4c2cc852d12650036004800d0f32009400180a7025a164402088431012209439a87f100f2010c42f890f09b60f742e2891b030e21d41464043814e04b40f88c4704be1fac0b2865309e6012418280530be5003600480030b2201044048025040e09541e6885f008e20dc1dd85b317d207c40068c8d044e0264096825f0126193c598877a808300244048855004a210c02087990166213409d88250e6a010a059c7cf0012215442180410f32032c41b80030b220094004880902f2029c5d482210c8622043da820d01fe217c2e2887509662f9c6128323016622f41fc82a5083d032e012800910120c5c3208062816f09543e740418082024e00486368083002440480250ef6013405b87cf00121dec049884d004a202453d804101c60df442a8475040e000c2c880090ef6009409d884317fa20241e480cb10be013439b80e3180e1ed409280dd0aca2dd41178905031e2a9c5ac815d17ce06c42d9862f072a294206ec0030b2200243bd802502762ff41e48809009a1cd43f8885b02aa0a4c356853d055a1094278869906061662065c02500121dec409880881271f3c00488090ef600940268093016f1e6449b8ba88127))) (q (q (ReplayFast.packedGroup 6 0x19e21c829880cb11fc002405d8872125201dc32f038100e60eb8023083100be384806700ca01744f6802f007200ec41340c783821b7a017c7090ac21cdc0d28565000a00bc118870108ce2b0a017c7370e221c6c01780c6834b158439b8565000a153c388871b005e1bf411982370e0a1c0423386e8818f0634382407d88be0b0a002c7cb0372031c12d81a501c6001400187b103721e542b4821d034a07cc4248377018e2174397820d00fa06b40e5824f04a222642058151038a025c2fc83f107de17242898511086101f6063885d03721e540d2885102f2133c03e849a843b0e543d880c710ba06e43ca81a5103a1fa439686bb0dda30d411b8776839706940f9884906ee064444c8692818f07cc42481b90f2a000c2b480c70b8a21640e5885110ca087462b41cb83e621240e583bb034a0ddc44c81910d26051400180c70b8a21640f881b90f2a15a4038881d0fd21cb45018c5712321b6c32381a1893a30f418f88c8818f072c00181f310920eec0d283770f96164443a84b3018e087c42c40c78f9607cc424859110ea0eec0d28377018e068426b8b4f04470c8c0f1421f83721e540f9884900e231ec501812b15da04e204dc3550db6191c04d41a583721e540af885b034a1d5a10ec6db0da2191c47c81fd912a05e42628a1e83f30a0c0108023043d041e23886a7020d07de190836d069107ce00181b90f2a0f64038881d0fd21cb408c818d0ead079610d8201044201c409d80ef0bfe24620dcc1b90f610756064870e83a7133c21d4005800a20ca0e5c8330383005c00241b9837208cc3ab41b983821b6c43f81b88383057c4b0885a837304b41188b0f0eed01f603e88508363154450741ad835a1ddc03885810f9616542c981b102ea06e422a848d10e2132442c41b98a8210bc07284b310b2252c43785691406315a0d6c1a913fe06b20d8c5950b262d3a0d6c0710b2e06b42b686d111161b6c32385810b3a0e540b5822101321f2c64083af106506b642e8851035a11cc038858110e106b642884cf10b902762ce809d0b3506ae45d8950834b20743f4872d031b04b4053807112c22b4448c86db0402191c2f382210bfe03ba04dc47900e205ac0c6408b8136022a0c6c4c9043214bc438411b880e2632078cb91140e072c4708c130235023e078808f164105f603885550f1d02b623580ac827307c42b988ed0a1503b6166801300160044135826f068d0126024813901d905d62c982b882e7196c33941718b2615320b6c22104320264299878a82c3158c190854d04121212031c0630e7e1d240b887528293329439e406380061d4c3a286fb0e96258436d86470e92154409a81571232018c0f7891e80a7014c3a740638eba05841ec806302e21cfc0bc87550e8616443a0820d02921d5c6108405012a0d6c14b414982be1d6c2a881710e7e15bc36b85fb02f21d54232814902da1d620b8cca502c105260b0875d0aa215a40ae8b3709b60524246853b0a82151c2a4840b08121cfc21b817702ca15ac36c869d0aa20f6437e874b0e8a1bec2e9809102d20a243a1871d07261b1c1e180850baa04cc2ec416d860224b427781d10a1105263ad83d900c605240dd840b0a2a1d640f8815588ee26ca0a4c155029105a61db881e82c3057c3ad8b090e79057e2b4800282a713ac121414982921b1c105815282ab08240c18153844e052e12a8742829306241448c0d12ca14a427083bf181e10d209ec961000504de0e489e4825f21ac11041298b2216c2093c46f0d5222ec425856c822f0da45b0410788e20f4a081c189030609ba004c1e9001103fe5da859e81d7155414984650881039e2a9816c81cb2d8c09e40dd85ca139206dc1791849031e26f8978818b2b0434684d710a502ce48d84e1124902be22f843e815b05e4054c6a707a5028e238880a81430b3400886108033204400c4097871e238a049c189044d00663ef872311c1005e001801915ce000c2a8856f0d9e1bbc00b803d0da221f436d85e70c8e21fc39c879b0fea02bc4b589cd012e0804011809317422b3412f8073138d024e597896a807b2a342c188288033005c0018ae70126224200bc03d002e00643c0403d802e00f4044c2310f3901462ec8acd18d1005e0508591007a000c2a8856f0da221f436d861f0bce191c43f8017025a02a41d5825f155203bc0648073016603141068095018e022400c87890be2014430980ad1409006600185510ade1b4443e80a915321b6c2f3812d1552187c32386cf0dde273400c80a2818f02a408a811703a6073c1ca896b03421e4c0eb8794818b06ac3bf40b3800615442b786d110fa02a454c86db0bce04b4554861f0c8e000441080a30f2d028612a803d0006154400b800104621ecc2e28388807b000c2a8856f0db621fc01e812d12cd00f601e80030aa215bc36d85e710fe04b4054825f01de01cc049835f0ebd024e4588002807b09542c880030aa215bc36d861f10fe005c000812d0152301c0808117072a16c42e28b0f0ef1001602980030aa2000400280930fda1cc44108ae30ada1b6c61a803d0f2d024e00280930142036c3ce40a1800615443df870b0f7230fa049c063009e024c05985c509b600140d48053000615442b4859103422bd42d7839505a60a6412a856d0db621fc32380cf185a1e1c3c487030f0607a44d681f30efe) (ReplayFast.packedGroup 6 0x3c19a85728033204400187f9001e119400c86cf071100662ad82ef0d022224039810a801f1fe40128789001e09543df400f8ff2003c001802d08e2154400c8c5f066d00b60128789040a1e9200cc00f0ff2000c2388551005a00943c482270ada1b3c36c86810dde17f4546852d0f7e003c3fc800308e215440128789056e0ad4159805905de0bb417582a906a609dc00c880d04820c8415582f8805b000c3fc800f005a2084238855102ba15b42388551004a1e2436786d10db21bbc47c869d066e2a34295841b0f7e12cc12a80430b5e0e5454e833a805b11c42a8815d05de0bc417584c516222934281400f8ff200943c482b7056a0acc02c8ad5035a003c2c7802d0312060c163832b04160e6c2a6402d856e016415982b515aa00b43b587f90662208423d80ec805b1fe40128789030a0a9400288210966000c17882eb08ee06ac281400f856e016415982b515aa06b43fc80250f12003c3b58235030a10cc00282e309b2045a007c2b700b20acc15a8ad5072e0a5c12087f9004a1e24007847d01da20841348331005a060c063839104160ca414c40ed8ff200943c4800f023603b21cbc7f9004a1e2408d800f072e208423b80ec873708ac3d24397835a1fe4012878909b61454134806507220ae412283190456043410e439196c603ba0d5c1ab0d850e3e19e85b08157156c0554035806a1992056c4c50159039615f80e48217156c08543898ab62622073c45b01cd06562ab8194870f0f641e0437d87b20df21bdc3d90b9d0c461ec8310817b0fbc05e437787e602f21bac3f101790dce1f680bc86e30fdc05e4141828202f209fc13f01790dbe1e780bc86d70ed405e4369876602f21b3c36901790d8e1b880bc86bf0fac05e435d87ca02f21adc3d101790d5e1f380bc861f0c3c05e4355877202f21a2c3bd01790d061bb80bc867b0eec05e433b8b8a02f2028c5c500a10cde17782f10b0216fa08bc0130022002c32f40ed8ada1b5c2fd81f11549032e076874a804b032c3b58337017a057c412802505de0bb4038821712c21b3c34086ef007a1e94546852d06a61efc408820d046e02543a580d9002e20344158116867317dc15440cb82be209423e807105d60bb4157874b06720aa413985710d9e1bbc065880d04ee2064012833b04d20004410433b80e200f2065c15f104a01c42b886d90d3a1b6c32386cf0dde1a0413982ef05d601c401e833b017a2a341ed8a9f0a5e032a19dc2ef05da0ddc08b83bb102230541a3433980e2057c412847d06710abe23e804d055e0ce62fb857080e714c40394025804a000a19bc3d900a1046609a8a9e8197044410d40ab821627f44c44025866e14ac03880251042032c474402586720094055876a804b0cdc1fd88190a660fe408c8b37004a1b6a19cc071007a1bd445d8118866f01c408c86cf111201cc19ac4650ff1046603889890ff103be0e0880c81db005c40640ab88ce01c45df80ab0d9e222403940ab8a662efc40d86da80e70bb4178843c80c707c441a4051800602f4031813b00e215bc36c869d153e1b6c2f386470d9e1a0448c808b00a22ecc07680a706a203bc039803280a302f40388063027615bc36d887f0db21a7454f85e715520144038813b123207bc2b786d90d3a2a7c36d85e71552191c0f280ab17562e82031c0710232018a184c56f13e21b441cb83a51116300213fc58310e105ce168827f02e60c220eec1dd14e507e61e5807108ca15ac368888b15be252c269866d0cb6021c30286d90bfa1b6c32386cf03f2127406641f98d020a4c03883570a6a282c0fc89428667123426a8409022603cc2178325030208a210ac40b04e1070e0d6854c817b000c2a8821503861d4c3b988af0c9e22ec49c8800812702f4049433189b609e2196c477159d0c7e11c821c842b085462687908637102c28a43198b1a06e412284b0862f090c115820f0a9908560af884d00e204643a987250fc220540c6416d8c8e23e40b641f7818207da0ebc3210482153200ac213042a0052081c17903ad00be017810282c300bc0b04229805e08a2006c02f001908ee017823a861b00bc2424307805e1c4a17cc02f12090bde0178c0285eb00bc58b41fb805e07ea179c02f0e3909ae017826a84e300bc13842c7805e0b1a164c02f059109be017826e857b00bc15e406f805e01ba0d1c1dd0345045e1dd811685af066c10e40ed814e266a063c02f04c21b1c15e82c70592046c08c80ed018d098600189610db6098443f812d0d4608c458786888537095409440ed87b20ddc14d80ec84c31a7c32f864904c20632169c239045606740e542cd86ba0d8a08dc5510005001608d800482c3058400240b381660012006c00d00090ae64af8004812b025400241a78872069a11dc23b00090ab661080048557325400242a795ea0012152c92300090a865328004853324ec0024291880a0012146cc4b00090a2e21c8ac685072494002428196ea001213ecbc3000909e64d7800484d32f24002426795ca001212ec43913fd096e4ac80048337066c002419f833e0012128c4f70009091627a80048487103c002419d833a0012120c563000908e62438004846b120c002422d8872124a115c5650009087e2298004843b113400241f3889600120e5c44f0009071621c84fa8373103400241ad880e00120d2c43909f9)) (q (ReplayFast.packedGroup 6 0x1bc05e43af86420d9c1a443ad81820d3a10fc4ad043d0eae0288352875316142c380ee874f11f455541c38052070a199c20f16450b660c98440828f123429e832316320ccc5b1408b811600d41008146804308645e686b50402080c01082d8837300d40734171837205c2111c3b70b1e088a1cec33d03c50e4606c838b86ce231a170c341057a0cf4114834e853f13c40d541e583de0bb20b6c1c10ff904fe1eb80bc81d71e5c2468792805700ac17a4015827e0e2c43087cd007620d40f287ed0e621ecc00a884102da0cf419083490b222f6414f8067062d00563d98015014e1d641cb86db046e0b8200ac7cd03ca005403887ed0e6215bc24e8ad10d9e1b6c29982011112191c17082b318ee0884429815d02ee0014403803501d5079609f803b106a1fb4398834102db06343ac4015871621842c8803b106a04fc19e816d10a603141918b59100e0d1c3908099084e00542a687b300e21fb4398822b0ace1194420856d130e1b3c36d85330402080c4448647056603ac1108177006905b6259838b10c200ec41a813f067a01c420a817907221b6c0b686d0827f079409f875883cb0e5c36d85e70c8e1fb439880a703c90e5e038856e87232fec2b6438b827e1d6410dc071014e04b42b786db0da221fc323888b04be088410d852f03a307442cd413f80e204fc3bc8ae30ada0b8436d41418c8e222c1108adf02ee0bba09fc2370f6501be0a0813f00dd0c06192826e85c3191c43f87ed0e620ad43bc42d7802e013a14fc0b9053d0b361eb8376857b0d0419e8898857706b411a896305ae0b1a158c4db0b6501de1e48076854b02ec06182bc8547152c10582cc850701441bd41ed830a03ca0cec239033a09f2011c87d11f22c02010c023004208820b9c17700f1058e19e85ac808f11941c48293008d04662b680f18db621fc07840638232018c0b98839106a1324001816308be2dda0b9c003023220d40b1845f02e600a43e18255050616c426c89b90545058e0018119106a1ff423b855102c60aec41c416382c60a941a281ec854b05cc014839683db05cc01481ed09b21c5c1b5839683db05cc14187c282c7000c08c883502c61dbc23c81ed1365058e0018119106a05cc0b184770ff908fe09d8c7a82c720d43fe8185000a12cc1808138823305cc001823f0232155c38f87db0ffa11940b1876f0f860a0c41c827f84fe254426986db0da221fc44582e2850700a412a85ae847f000c08c855702e612cc26d88390ffa119413f4119800608fc3a78173035a019438f87db054a10c414180b5030a0b843b7838b056204641c842a58aa21ff425984db107209fc23e823d0edd08fe0b9839d054a20e411f8837030a00141d2c4b30743252c1d386e6873b1dbc0f4800305622b2455d4173809e05cc1cdc1630edd05ce418815f106e11cc13d817303d22aec15842a386d60d1438b427b8ffa1ea40dac15f106e154c418823104661dbc3a7804d141e2454478417b82f609ec20e41738736000a00dc46b003615b2093c46b12a2006e09386db0da21b0c31888f9098a05bc0f681b50842142c5e0801b054605ca1cdc83500c620c4027846b1565045604c81148723046c0018ac90ad90e2e41c8353009e0e2c1c8878d072f30bc3e1439180060e3638f87db03190e2e41c85910f850d4e0148ac486731e3416ec2b30c050ac656482b101c6013c2a881a90f521f0c19c88390b0615b436d86d110e2222c35d82dd10fe1c7c3ed82e286730194014833b04662b14059833106560dac01e42b19592154402982b1106215b436d863102de07a441f87fc866f0dac1a280808563019427f871f0ffa013449c86db0da21b6443f888b0bfa0cdc41c858306ca252c56e82dd09660344158827305050cde014833b054d04662c186db0da221fc445870d0232027219ac2b30db50cae0d6824501e6255c26a859309622fe40a88228865303cc5f14161840a08ac2a6400d801a0582078c6d1111603c2184c061034a147217cc1c10f19003e007830883f3003c0fc409d801e02720c6c00f0319068600781a083cb003c0f242f1801e1e9a025c00f009503c600780f0810f003c04342ef801e21da068c00f01a10bb60078c7085d7003c6004033801e00ca171c00f18c10ade0078b5e856b003c5e742b3801e30d2155c00f0a3d0a660078c3c844b003c58d41ab801e2382097c00f0c39046600785dc822f003c2f8405b801e016a077c00f0cd903b600785d880e70c3c1b84029805216440e087c280b3163c2c680808053163c2c6854116c603b40018073077e16342c78b630052150c1a68059030602ec15e405980e60efc02c84550b1a163c5b18543069a15cc36d86470132057411085910f0101ce2c6858f16c600a40088013018d0166039858d0b1e2d8c2a18541085e10cc02c85a5044a0d32014c58f0b1a150c014800b077e0d32039c58d0b1e2d8c2a0807301db10d4065c4e101030044009800b018d01ce0c2858d0b222ce42c6858f16c616442a1834d00061e0404c815d025e258202cc58f0b1a1504217843309c200f60098b6e805b0e2c1c6400f801e000c2a8894900790096187835506e500661ba808106e5003e0018025001e0cf4077400f81de0064016800f16c209cc3fc846505da0bac19c8572805b009400c836306ce032a012c003004a1b6434e8118804b) (ReplayFast.packedGroup 6 0x51a0a4c48d01e5051e008800b028309843634139809a0e9c0e881b280f3134c03c83a8825308040a040a582be029442f40cd8822065c0e3815a81970db41908b6111321c84135409d866a2efa046c26b0695021e06083ae80df01bc039405584122e8a029c48d0169008636d86d910fe1a7412f81e70485007647586d111f21b6c3238459029a05e4010400d8e8600743ae800d000615a402986fb0e8a015439f828312c21b6c159873d0e82083404381e50eaa052c0aa40878b2204a42d7866b02d10156001800d12c21b6c43f8135161e0522021c4d709be020200ec0030b06003408d8968801f000c4b086d111161b6c43f85830236003c04e82ab04bd00363a08003001a1d744b086d11116252c26986db10fe1bec3a2801d05c61cf200ec743041a00343ae800312c21b44445894b09a612cc605875912221d5456f86db0c8e1b3c3408583023627bc1ca8053065e1bec3a28147091a08c439f8749003a0d9c1648297055a07e4149810b06b20b6c04680cd0c0a021a00ec34706922e9c04c8203040208840ae817701e60074177400d801a16443a1400d80a60cf402a875503fa1d64006873f0006258436d864702361bec3a28c7b03420a640b288c8801b014c19e800d00861d0a006c13900a60cf402a875503fa1d64001811b096607c43a484770ad61b5c2fd850509de032c00682968273014c19e80550eaa07f43ac832f0006046c37d874506ce0b2414b874908ee15ac36788890196162c149874302a6010c25982710271032e029833d00aa1d540fe80030ad21d040d682ad02c2087c19184d9019507f619d8ac480ab014c19e81fd0eb20cec0b184b300aa1cfc14d874280ab000c0bc8055015107f6001811b08d615ac36d86d10c8e23e413d81fd0e7d09ee08d800300a60cbc00d814884e30bfc18281aa84db160c1628002826f159c09b425386420a5a0aac759000607c40aa874884870e542d4861a83cb000c09a811b0df61d144b089190db6191c3a1825503ca1cfa0a5c1350006046c26d848d02961cfc02883ab12c224641ca86d903ce1a7463a8520843b0cf460d4219867a16ca0f1c15f12c21e620dcc2370efd06d600a879680f709a41a98c9300f5064e13e824504820a5c10e41598026002c008826c812f090c138408b8f2611c43c3407b80520a9a02dca0b02160c740d5403b87f6154c04b8a0f0db621fc58786cf111211c432a81ef0326154c238865503ce016c0bd8097141e1b3c44486db0c8e1b4447c887f161e00ec04583fb052610f40a6894f00f612cc0ac81b5067622420acc0970aa6283c36d887f161e056402d817b0f6608c43bc41b589d21474187889100b301640b1405b87f6154c04b8a0f0db621fc58786cf1112191c23881790432195410081ef00b505ee04b8553141e1b3c44486db0c8e1b4447c887f161e11c401d808b05260fec21e84e902f605340ac87970caa079c0f7805b02ce253c03d84b3036a0cf419d85ad0a3a0c3c55e41b58fea1e6c0bc8219040608040dc419382ce016a0acc3fb0aa6283c36888f90d9e222436b85fb08e207c4262894f0a16059c182805a81170fec0bd87db070a1054027808b04f61e3204bc03b029a0fec2a98471053a1b3c36d86d1111221fc32385e711f200dc587817b0caa07c40f78193012e210441687df02b221143e2833b0b2206d40c6878e836b09541c7413786ce228204bc1ef03e2079c0a6855308e2078c1fd817b029a154c238841501da056404b87a90fb606d4188878c812f019c1b380970f3a1f442b3833d118e04dc1d7409780ce025c052c0150f6608c43cb409786ce0294190809706761edc2b388a1118e0d5c0648a750691029629c80a5118e04de04c8a82812f0c841b38415073a1edc2b3820d1142231c1b780c901b203a404c834906aa0d743668097164e094c09b851c83c710543b7800906ce0c840ac877d0ec60cf419d859103c5064e0338383032603b418883808707064c181823704621cfc076831182f23272181c7710e7a2f643b742c98e9e0d9c3a8429d8aa615b20c9c76511721e7a097c4bd09a204ba0bdc47102f5053609a855308e215ac36d887f161e0b240c9855308e215ac36c869d0d9e22241fd8303029a0c420c9c3fb08e2154c2b586cf111200dc1648263070607bc0768623026a1b6c43f8b0f053a09d436888f9035612f44a7816703250a761fd84710aa615ac3678889026a0b2436c869d146a10fc14e8b52870711c44d943818ec232643a04311853a10f2181c31107c50b661e38b4c829b154c238856b0db21a7418183fb0d9e222401b80ed0c4616f42db83df07c20e0c14e8537146a053416c430395620c0c188c38107c1016e2a98293006e0b6402d862485930fec23885530ad61b4447c84190622134425e841d02ce05bc3678889006e1b6434e83990c420b240c9843f035616f409943998aa611c42b586d111f20fec20c831109a212f409782c987320b22188c4cf0966154c238856b0da223e41fd82630fea10740bc878305920e5402187b88593154c238856b0db21a7455886cf111204d41ef82c90b7a1742164c4d1097a11c42a983fb006e28ca041c0830621087e10285470a7a0c841928323005e10c421a8b6305120b2414b805d033e087c51043bb8b1a307a1dac34d076a0d3a1dcc56706650ed6190837c8767)))) (q (q (ReplayFast.packedGroup 6 0x1dfc2b6820d0db621fc075814d01860fe401f804881d7001c1a08143036901261be823717261d7a01fc0030aa215b436888f90db6179c3c187030ad20d9c1b6873f0276015c064897f0092026408b834d025e2de2000c03f035a0afc000879701d60a82000c03f035a000400c80eb86461dfc061c22b00b100fe1bf87830e06000c3c38465007e13bc0f880c30a12141418282d5097206aa061c0030d8622ec508403f80061e1c23284150f061c0c3cb800701be078c36786db0db21b5c377887f0d3a17ec09a8b0f0ebe1dfc07582370e7e00fc0618187082a0a2421b8965157e02fc0a1cacf0e7d030e001846506fe154417986dd0786030c0a58007136604d403681ef053e012a061c4ef03e22a140f585090a0a162416a81aa807f000c00b80190f0e11940f186d90bfa1b4444581810332282420584150f061c0c2a88433086209cc5b1817509660dfc19183b90f1e31b4149803f037e079c0618abf12961e6a092c36911ed0086010800680730fec01c409d813a000a091c411034d03de07b8002808f156c023412180ca0caa020c041085902be2a980ae823f14fc151411d891a07b2089c30105ed011620a80448117022c0dd410784560672082c4d70631040e16b801881fb06dc0ee40b7854a1cea053c3410759020e29e8b6a802b000c10d80150fea1ce40c640158106005405b8071000e0eac09d856f072a246436d86470c3e029c08e81cf044102de05b87e50e52063207dc935181502de0538071016e15ba076c019002e003204fc0b1013e0bba072c2c101c903860328409048a07ca06fc1c1003103162a9846718d502d623c8118812b04d463d408f88ee01c42b686db10fe191c0f58089938203b200cc0190ede022400682370f51022600187db0e3e06343c6839b0033006400185510fb61c7c19c801900061ea41198ac30019021e00c89cb0005020e038812d18f501fe041851680e70c8c1a08369069101be2648a191295017e1db83aa808b03140f088608033000c23e84730032200a013c3230b1e058200cc0030032000c23381ad004e08ac022835108fa115457182970572039433383230f7a016610688be80a711f4571804f800e202a022c027000611f43ff800308e611f440180450642000c23381ad045611f422a8ae300a61e1c0b082050f7a044c0274053835a06a410b87bd041a0cac0eb804f81ca165433340458032000a013c003004b11f43d1401983822b22003c025000e1dfc013833b00320dac1a98045001a0d0411140458006001c3cf870703190066003833b004e0dac1a982d70f51001e19d802706d60d4c0018025000e014c0274007808a0d04006802706760afc02c84b306d60d4c001802500be009c19d815f06d60d4c00c8045000e0d04012806f00ad001e1a08323057e0494003835b0db901be013858f06760e3c012820d04ad001e1a08a5501be001c10e405f825a258436d85e71552017c08187e50319017e3c3817b0f25015e04a824a808b0cec013836b06a6088c022802500060cec013836b06a6014e16b838d0f19011619d802706d60d4c111804e8033009c1b783270ace006400680d706c60d8200cc0e3004e0dac1b7858f064e0e4c012800306760d4c2d685b10966095c082804506ea00640a1404586ce079417c8179020e05b2012c0250676009c1b5858f0b620a6c0018551025a24640f480890341009619d802706d60d4c006804506460d040438024808b0cec013836b06a6013a013c33b008a010c029833d00b2058c18785410a861644037805f00fe01cc05a808f01c201fc2da82c1038e050c034811f004e0d34473828700ae09aa07bc5511231015e12b81db03fe05fc0cd815a804f0d0c173802700ad038648e8372816b010c19d805302c6164419e85b5068226143ea407380de017c0218053067a0cec0e38045016a01cc07e80f6816b07ec090809480e701fc0ff80690285017e03780430676014c0b18581067a0164187804506e20ddc1b383c307ae01a402f80730a2e08e40ff4073800615442748af90b7d01be19d804300a60cf402c830f008a057c290851d0472094403780730495023e090808f075e0382039c33b0086014c19e85b5008a01641878521047206cc001851d04a201bc0068455158501be1a0806e80a70cec02981f900a60b5a031c241052d014e022833b06a6136c0d68065068a0cf405a404580060cec0228353067a0cdc03181c105f21c7c3ed809d00a61dba031c04506760d4c19e81c100c5011619d81fd01020cdc26f85b501f607e40b1804503fa020426f833b02be03ec0fc81630a860c3c145822d066e06f428e81a500c201a409181f706ce01ca091c33b004a0d040a182cc80e70c3c26f8337067601cc1b9812303f60c240a141fd86760b0426b805905ae07e600180630f1a1c7c3ed818d009d079616b883080a7135c160840900a507461fe84bd0835071e2a285ac8377057c3cc41b3800606863b0876304aa1df40d082330e79068637f8765025a15444f889611232065e1cf83b102d31b4444582ea81f70cbc16b40f7867a058c02c87d501f60b7c07b416585fa06aa0a9c2ad04a60a42061c4ef0d9e1b5c44485fb02a609c428440bb818202ec0618261037500961a38721051e0afc187802516ce0dc20aac2370f5503de07b8370829702943bc41478026) (q (ReplayFast.packedGroup 6 0x62043c1850031003e005879b001e006411b875f03761c0c11581ad0aa202d40da806501ca1e1c23e8c5109661e0413c8059024200f2007c01903c61b44445873f002206ec38181ad001e302c3c08a1b036a021c04b829705a501661918058812f006403281ad01ca1cfc3af81bb0456160c4b086db0da218c4445878708fa04e40c781931452022e19180590f01002e3db877f0116003411e80030aa2023c00587b30e0e02d43b0400b803203040398341047a06b403283290312060c089800b032609140d18012811f1c1c007408b81161eda046c01900ca03ca045c0030efe258436d887f115e00642c186d111161d840c2889d0009021e00c81ad06ce0c2c0eb40778aa201d62b6886f1435013e027880680572cec0158b60803b1cf411987608033000c00e8019099e0e82035c7830e06003a02bc741002a1dfa029c9c90ed1006e2a383210519002e1aa800a8033006442b801b0f261f943948003027a27c424e86db0da20ec41cf864711162b7c0778173119101160f480710ada195436d86d10c8e222c469811117a500fe0388b93110e27da00dc00303ca00fc00d823d0ea9006e00e87e50e52006c41e84c313e2065c4b0401b803a055c096801b0fca1ca41908367163e27c407b8961059e0e7c0b4403f8aa21dd40f4803f0f821d5201fc2330f5d006e00d833d191e215a00dc157003900662cb801c802f0cfc14482f50121004601f8207040a014c1ca80030022005c00d80ff00d61b8a00bc011008a00fa008c00300a6038c01f82090416050400b80190a920a240c4843508661154008833d076e26e45604011807e038c104820b028206242a4801700320a242198455086a014c0968003040e26f402b80110f99015e104820b028202ec02b406b8a461edc3d78c9b06c9015e10382590412152c2a48289031210d4219834b016e15f41c38aa70596123406e4053800600fc1048017003202ec071820b028230dc00d80170032038c01f82090416050410380bb186e1f2422887bd08e22f14368888b11f209cc0e940458b2e006a01fc015007e1e02021c01503c622b436d403f802a08343bf403b802a1e3a01cc0150f35007600d801d0e721fd442b879b002a1d7401c87b7007608dc3be403b8006154416e40398146000a00ec01b020600740458793007200ec02180010f0100ee003878700761e3c1e48003000e15442b686d90d3a1b6c43f86cf0dde1c0c3c1813502660f8403682fb161e053451f875f03ce012c11c807480771e1c0018007026a15442b686d90d3a2f6c19086db10fe15a4587814d0ebe1e043bf85910002083411b810700ae075c04080d907f2025c1df803f0e4100e600181b5003a022c3c3879302060cbc00185510ada1b5c2fd81f10fee049c32a875f025a00ec3bf401d803a1f9439480030aa215bc36d8015001a0acc3ba82370f5d0076022800300a606d446b810300a205e42c88015001a0cbc0018551026a00e403b806b0b5a0efc1db8081010e1c543ff801d06420904082824d02e1021e0a68a0f048a008203bc0510966010c111836d015211c43ff406b8b5e16d44bb858d077e0202029c0ad000501160018007036a02b440187af0fca1ca4001808f0eea005401dc237001900e609a80030aa20d441e4839701ee1b3c36d86d90d02191c34e8bb318de01dc176401b8072040c00185510ad2023400d87a30ec21e743d7859104aa081c1278c910db621fc2f38045044e09240a88b9305c1006e081800304660034096801b013202ec02987690eea11c401d897f01920a02029cb9d1395006e00d8233001a04b41028255044e057402980870ed1014e001855100a61b6c50789390ee9014e09680030aa221fc2f38aa9161e014c3b2877504be001c50781ef0da21b6447c869d17b601aa00dc103065e000c2a887630f92324436d887f161e04d4003801a808b0304022800c811b06a401c82170006154411887a30f3a1ebc383879f070211c412a8207180e283c09681010db61b4436c861f11f21a745678655014a07bc0038bdb00d605740e78115044d01ae08b812f000611c40e8842104ea06aa031c6db10fe014e096806b161e052a00dc7c900361f3201cc5cb0006154401c8aef0ada1b6c43f877d115e1d72022c099151100e600180a310ad007e3fa87390aa2007a011c5510fea1ce40c0877d003f014c16e4013802214641af851a8023001c17280c300461b3425384a30942129427f804510ae000c25983950026007c003880b08e215442b686d111f200e40c787b7020e036c3cd80e7108a0c8400887b680731544003880b08e215b436888f909321ce4031806707f6253c01c841902ba059c1398275019e036c422808d0f35033e1fd855108e215b43678681044a042c2de8046811b0d9c190834b0022030405d811f02b5018e11c831f00c609f200fc0070966000c06184ff0046011442b880b08e21df40b7808d0db61b4443f863111f2007c55b81e9019e0bc40d7408d800e13fc02288570362202a011c00309660e5437840139016215c41c847104ee008c36885710a4a149c2d54011840a279a005c369068203040058013002209bc04640c386d2037a059c5510da501fe0d6816080f723cc2b74049800e00a403d84db00ca02cc122807e80030edc191837f057e000c2a885690f0e00043c9808b163e) (ReplayFast.packedGroup 6 0x21c577814d017608c40168226800303b4002800d0006005c01c8007002a00041bc875e8003001400680170072001c00a81e30db21a7436d887f0d9e1bbc38187830276025c02b84ff0aae0094000803b07920f8403682fb04be079c0f7804b09d2042a000c00d000600540f186db0bce004409d80290ad20d442b3832102e61534021878103de00040488009015a0efc06e83b50d3e0264042803301d1005e002805709fe000c00685570056019c05184650ad61b6c36886d910fe222c2fe8019002a286c381875f009a005c01d829318da0abc1688add01a1005e2b3838b002e0eba00cc005000600340158557014611942b586d111161b3c340858300ae005450d87830e062b7c2cd84d3003200ec26181ef00b5006600284ff004a019c2b38321026e0d9c1c8872106de05040bd80188057003400a806a804f052c003877c80371e6c00387968033039c0b1401781320752007c0050aa615bc24e8ad10db604a4368400b8a5e01f2004c5410a9202a4050400581be057c001800b0052009c002822b01160064015803d02fa005c19e8341057a001c088800f036a0024063820f033e0c5c00d84e90ada195436b812b0bf6142417d822f01a604fa01ec00b003208ac102804100fd00ae013813917b20db419081d702062f5a00bc00b000a0064115802900560e5400b80ff036a00f41748786807b002c0028029003208ac015801701fe06d41ca808b007e04d4029402b8016001400c808b005200ac14b803c808300a4031403d805200f42d6806f06f500ae013813906da00ac0eb4019845600a40138323076e0c5c0b88211058e02fc0bc40058016009c00c833d0682044400280c102260154016c2550f3900160058019000e010414b8005001e046c3bf856d0db621fc32387070f3e0ad43b04005804e0cf41a08111000e0af409c813d005a00f4002812f045202da016c13d004e0d041658125058e059c0cd80e700590106013800b057a0d0419e80290272090419081d703ee032c1098257043200f41b7839306c20354084403d819e03bc040401980321e7401380c1047a002c10382550126089c02a830100820edc1df808102de0dec0328105021a064a00cc00b0efe00640da811b012900b627c81df01f100660288048802701c404d87650231002e09c80130456000c0058217011600b43be87390fea1f4402c803d036a0cd400c403d82720194072803c805b002c0458217005a06d4264800f04d900b60458217011e0234032813901ca022c115802717b2035c1908361020630a4016816302b2062c0cf80e0811f022c10b802706da02361d08297096601ba045c237004d002e01382330f06002a037c12717f2047a009c79f0025009e0af802680c7033c07780a0804f023c01387f10e8a1544031802902a601bc3b24063804e1d1400a806280df098c132808d0fa5018e01387f10fea1d143c189610da2222c4a58c0b09661fb40378126804f000c0068015011e018c115800d004e022c06780ef028e0c8c00881708117001c0148153001e01fc5678796804f023c031822b005204e405280cf01de022c10280270141022e04580f6814b023c014815316b601fe014815300fe0c940b6802f028500f6090803d02c5023e3cf800300c6023c00680070f460cb43d940a3802a1e1a047c08f190a1d82047c08f010e015a047c00d00c6050c0528551047d023635c847d009a31e2037c26304ca258404387d30db21d942fe847d15b1009605180a480271edc031800b0006023c046815d002602e40838761004a0112009c15d0006160c10b8073002606d426480fb03e201bc087863880270d0409c806501ca294c0b08193048a030c0a780fd0d46004c44c408d8e0e000c10b80710f4602340da83a5024d023623b811880c7002c00a800c80330e8c4a8400f95c6052c57188c28017057c005800f00c6218c00c8861011a08cc006408d87462b3a00cc13900ca03940468019060201fc5f287d080c708cc001800d01b2018c4b040d9811a08cc075408d80ca0814115813901b2067c133815b011a058c1288059039903ae06d8003001a04e4032801904560c0403f80eb12c21b6c3688631111627c44a5839509660c3409380b706ce057408a82970396063c1d387bc81d7000c11889610da202ec44587631436045a06dc1570005006606180db01d5005e00b80188047008c00c4049809200620bdc215003101fe03f801881cb039400c405f80be00620bccc370031038607080188293052400c405580aa00620a9c153003105d61d5801882e70ccc00c4171838600620b7c3bb003105b610f8018805300a400c4169856200620b3c2bb0031058e1948018823b047400c4121824200620b0c9570031024e0498018829b0c6c00c41438662006209ec235003100160028018827306b400c41338bd20062097c25b003101960328018824f09e400c411f8476006208bcc81003100be0178018822b05d400c409181220062088c1910031042e4be8018820f2eec00c41038e320062080cb63003103fe13480188083010400c40f794b20062079cac1003103be26c801881d710cc00c40e78302006206ec1870031036e0c4801881b3060c00c40cf89c20062064c2850031030e1448018816f10bc00c40b588620062056c437003102a620480188147123400c409789b6))) (q (q (ReplayFast.packedGroup 5 0x8e00281a90aa627dc36d863100621e0c078879a803f003400a80130046007c002800d0067119c03b4023800a0054006846700ee006a009c001000a0054006846700e6154c1a0889902220d3c1838101002605ac0f4802d0cb2063c0118a090fa100b6002816b08ce0112010c15f048d004e0028001002a0d041a48315069e09cc1d7800d08ce154c3c3878f0ada02ac14986db0db20f0c43f85fd05520bec0ec80bc801b0004002801500e60d040af800d000e0cf40da83af06922cec495845f0a7a010427780130ebe01743b48771016a011c0ae853307a5004e0028001002a0cf40398341069e040400383490a7a2cec02082bd02220c1c07380cd046e071450b81c90f390036002800d08be00843af877d0dfe004a010c001000a003422f85530ada1b642fe8021052a001422f855300e900860028001003200540398341113204441d7834f06922cec183815504e6040418a80e705260aa405580cd05f60f0c1d9400d800a00442a9832f00ce00843af877d0dfe1d9412e87690ada1b6c368864711161d84181802d072a0032016c001002a0d040888001002a0d0444c802d028a0c1a010c005000200541a0802102ba039c06e801706020d241ca801908ca0a5400285530ada1b6c368864711162f4a016c001000a00540398341069e0d240808315093202ac05983cb0762027c0074021836a0094000801500e60d040a4816302022c4a00ac003000a04d40628011003a000c0028379000a154c010845f026a0052010c0050aa606d409a802d0052025c00b817500a2017c1ca83bf0b5e00cc37f87651516126412e87690caa15b40f786cf00f6008437782fd09d20b640d54033826a00940028553123227ac03d402d8002036c015c2950ef9007600e8027847a000200cc001046e1e8a00bc00103721d7a008c0e300010036002849d0aa627bc4f0859f016201e2005c00508be13240058986800300142ab8003001a0004096801108be00560f8865480230014062814a801300140018a110d9e22242778533040200d4057400181da001427f800d00060024000825d0ae61b6c43f8011115e009a008c00500060034000825d0ae61b4444586db0bce21fc4a584d3025a2c3c503891315521d9417540018012001c0008aef000a000408e84ff004a021c001800d0aae15bc36d86d10bce222c4a584b309a602b4080837f046204b448c8aa90f3e0baa004c0050002003400180db00120044014801502d20de40d94015800a000406d800d00120044001813b072a0efc1db8147093209742b988fb13661b6437f87650ed207bc34e8bdb02ca0f8a008c00500060de43be40098022) (ReplayFast.packedGroup 4 0xbc3ce84b30245002e008801d001300142a9800d01320024233800b001e261c4fb85330d9e222401b84ef0ba20272007c005002a003c19e87030f06002c00484670aa627dc36786d7018a1bbc2fd812b0262000400281f5002a0d0427785090a0a0bec16a80bd056e2a1a007c0090046002e00080050012003404c8015036a001c033800b005a234c02787b710d22f6400f400b800a005400484670aa61e0c381827f00350026002800d013200540058007036a117c00b89871422080c36d86470442003c3b281770011003e0028017001a026400a800b000e06d450886db0c8e088422f8553130e14cc3678889006e00640f881770caa0a643a382650329002e000802b001a0264007800b002d003e002800d0132154c00b80130dfe1d9412e877d0ada1b444458931140e0ec400740138002004c14a401f8da20e24422401380020014012800d017202fc0bd80990aa60064232856d130e1b6c297864705860884259815d016900360028001002a0d040af8073001a06a40098029000e0af419e8111075e0d3c1a48b3b1256008402e83070192040429e8041016a05440a784b1038a0184034822f062603d409f4013800a00340d48553003e27dc36d887f0c8e18c4018801303d600d401987f5011100ce0198004806b001423380770f35)) (q (ReplayFast.packedGroup 2 0x541a0815f00120304039800709fe009c00682bd067a020c1a48b3b1256017401780410169001e0008005002a002406080730682057c00581a9001a001c15e833d01e604cc495805d01690036000800b0012172c000800508ce06a400a8009018201cc1a08077014e226408887d506920c1c62881010466) (ReplayFast.packedGroup 0 0x37c0018001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478469 : (runProg 6 (evenMask 217) (s2478469,get4 s2478469 0) p2478469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h22 h28 h31 h32 h44 h58 h63 h64 h92 h100 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u95 := (R u31 Z1553 31)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478469 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4107 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u57 Z1244 57),(R u57 Z2499 57),Z3425⟩,⟨(R u71 Z369 71),Z1735,Z2675,Z3716⟩,⟨Z599,Z2028,Z2860,Z3900⟩,⟨Z894,(R u37 Z2278 37),Z3105,(R Z4018 u29 29)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4124,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2567 u58 58),Z3500⟩,⟨(R u14 Z447 14),Z1825,(R u101 Z2729 101),Z3764⟩,⟨(R u71 Z736 71),(R u121 Z2093 121),Z2911,Z3922⟩,⟨Z961,Z2341,Z3186,(R Z4037 u27 27)⟩⟩,⟨⟨⟨Z155,Z4143,Z155,Z155⟩,(R u92 Z1436 92),Z2618,Z3566⟩,⟨Z482,(R u101 Z1892 101),Z2764,Z3827⟩,⟨Z802,Z2154,(R u121 Z2939 121),(R Z3943 u27 27)⟩,⟨Z1023,(R Z2379 u78 78),Z3301,(R Z4055 u29 29)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4163,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1659,Z2653,Z3652⟩,⟨Z544,(R u101 Z1936 101),Z2796,Z3873⟩,⟨Z866,Z2219,(R u121 Z3029 121),(R Z3982 u27 27)⟩,⟨(R u71 Z1167 71),(R (R Z2460 u44 44) u64 64),Z3333,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4111 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u121 Z1270 121),(R u121 Z2519 121),Z3433⟩,⟨(R u1 Z398 1),Z1758,Z2682,Z3722⟩,⟨(R (R Z646 u69 69) u78 78),Z2033,(R Z2884 u64 64),(R Z3906 u27 27)⟩,⟨Z910,(R u101 Z2311 101),(R u63 (R u57 Z3116 57) 63),Z4023⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4128,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u92 Z1369 92),Z2579,Z3509⟩,⟨(R u14 Z453 14),(R Z1839 u44 44),(R u101 Z2738 101),Z3778⟩,⟨(R u71 Z749 71),(R u121 Z2106 121),(R u57 Z2922 57),Z3927⟩,⟨Z970,(R u14 Z2345 14),Z3200,(R Z4041 u27 27)⟩⟩,⟨⟨⟨Z159,Z4148,Z159,Z159⟩,(R (R u92 Z1445 92) u96 96),Z2641,Z3613⟩,⟨Z493,(R u101 Z1899 101),(R u22 Z2768 22),Z3832⟩,⟨(R u1 Z819 1),(R Z2166 u122 122),(R u121 Z2943 121),(R Z3948 u100 100)⟩,⟨Z1067,(R u63 Z2388 63),(R (R Z3312 u96 96) u127 127),(R Z4059 u29 29)⟩⟩,⟨⟨(R u71 Z330 71),(R u37 (R u1 Z1678 1) 37),Z2657,Z3660⟩,⟨(R (R Z569 u28 28) u44 44),Z1958,Z2806,Z3877⟩,⟨Z873,Z2250,Z3052,(R Z3987 u100 100)⟩,⟨(R u32 (R u22 Z1193 22) 32),Z2473,Z3351,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4116,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1277 121),(R u121 Z2532 121),Z3439⟩,⟨(R u65 Z421 65),Z1765,Z2691,Z3754⟩,⟨(R u14 Z665 14),(R Z2059 u100 100),Z2899,Z3913⟩,⟨Z921,(R u101 Z2320 101),(R u121 Z3138 121),Z4027⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4134,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u92 Z1422 92),(R Z2589 u122 122),Z3515⟩,⟨(R u14 Z457 14),(R Z1844 u44 44),Z2748,Z3784⟩,⟨(R u32 (R u14 Z772 14) 32),(R (R Z2138 u44 44) u58 58),(R u57 Z2926 57),Z3931⟩,⟨(R Z994 u28 28),(R u14 Z2349 14),(R Z3207 u122 122),(R Z4045 u27 27)⟩⟩,⟨⟨⟨Z164,Z4153,Z164,Z164⟩,(R Z1496 u95 95),Z2645,Z3617⟩,⟨(R (R Z519 u15 15) u27 27),(R u37 Z1906 37),(R u22 Z2772 22),Z3859⟩,⟨(R u65 Z843 65),Z2170,(R u63 (R u57 Z3000 57) 63),Z3952⟩,⟨(R u22 Z1089 22),Z2412,Z3317,(R Z4063 u29 29)⟩⟩,⟨⟨(R u7 Z339 7),(R u101 (R u65 Z1704 65) 101),Z2661,Z3689⟩,⟨Z573,(R u37 (R u7 Z1974 7) 37),(R u63 Z2817 63),Z3881⟩,⟨Z878,Z2256,(R (R (R Z3076 u28 28) u44 44) u58 58),Z3991⟩,⟨(R u32 (R u22 Z1197 22) 32),Z2484,Z3384,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4120,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2562 u58 58),Z3452⟩,⟨Z440,(R Z1814 u100 100),Z2700,Z3760⟩,⟨(R (R u14 Z676 14) u30 30),(R u57 Z2070 57),Z2907,Z3918⟩,⟨Z945,(R u14 Z2333 14),(R (R Z3179 u58 58) u64 64),Z4031⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4138,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u92 Z1429 92),Z2594,Z3531⟩,⟨Z470,(R u37 (R Z1888 u5 5) 37),(R u22 Z2757 22),Z3820⟩,⟨Z776,(R (R Z2143 u44 44) u58 58),(R u121 Z2935 121),Z3935⟩,⟨(R u92 Z998 92),Z2366,(R u63 (R u31 Z3229 31) 63),(R Z4051 u29 29)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4158,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R (R Z1550 u78 78) u86 86) u96 96),Z2649,Z3632⟩,⟨Z535,(R u37 Z1911 37),Z2784,Z3863⟩,⟨(R u65 Z856 65),(R Z2195 u44 44),(R u63 (R u57 Z3011 57) 63),Z3956⟩,⟨(R (R u22 Z1102 22) u30 30),Z2435,Z3325,Z4083⟩⟩,⟨⟨(R u7 Z343 7),Z1727,Z2665,Z3710⟩,⟨(R u92 Z586 92),(R u101 (R u71 Z2000 71) 101),(R Z2856 u127 127),Z3886⟩,⟨(R u22 Z882 22),Z2265,(R u92 Z3096 92),Z3995⟩,⟨(R u32 Z1202 32),Z2488,Z3390,(R Z4103 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4108 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u57 Z1245 57),(R u57 Z2503 57),Z3427⟩,⟨(R u71 Z370 71),Z1737,Z2677,Z3718⟩,⟨(R (R (R Z625 u5 5) u15 15) u29 29),Z2029,(R Z2880 u64 64),Z3903⟩,⟨Z899,(R u37 Z2281 37),(R u63 (R u57 Z3106 57) 63),Z4020⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4125,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u92 Z1326 92),Z2568,Z3501⟩,⟨Z450,Z1831,(R u101 Z2732 101),Z3769⟩,⟨(R u71 Z740 71),(R u121 Z2096 121),(R u57 Z2919 57),Z3923⟩,⟨Z964,(R u14 Z2342 14),Z3187,(R (R Z4038 u27 27) u100 100)⟩⟩,⟨⟨⟨Z156,Z4144,Z156,Z156⟩,(R u92 Z1440 92),Z2623,Z3568⟩,⟨Z486,(R u101 Z1895 101),Z2765,Z3828⟩,⟨(R (R Z805 u78 78) u96 96),Z2158,(R u121 Z2940 121),(R Z3944 u29 29)⟩,⟨(R (R (R Z1049 u5 5) u23 23) u29 29),Z2382,Z3302,(R Z4056 u29 29)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4165,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u37 (R u1 Z1666 1) 37),Z2654,Z3654⟩,⟨Z546,(R u101 Z1937 101),(R Z2802 u86 86),Z3874⟩,⟨Z868,Z2220,(R u121 Z3039 121),(R Z3983 u29 29)⟩,⟨(R u71 Z1171 71),(R (R Z2461 u44 44) u64 64),Z3335,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4112 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u121 Z1271 121),(R u121 Z2523 121),Z3434⟩,⟨(R u1 Z401 1),(R Z1759 u100 100),Z2684,Z3724⟩,⟨(R (R Z647 u69 69) u78 78),Z2034,(R Z2885 u64 64),(R Z3907 u29 29)⟩,⟨(R Z911 u86 86),(R u101 Z2313 101),(R u63 (R u57 Z3117 57) 63),Z4024⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4129,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u92 Z1370 92),Z2583,Z3510⟩,⟨Z454,Z1841,(R u101 Z2740 101),Z3780⟩,⟨Z758,(R u121 Z2109 121),(R u57 Z2923 57),Z3928⟩,⟨Z982,Z2346,Z3204,(R Z4042 u27 27)⟩⟩,⟨⟨⟨Z160,Z4149,Z160,Z160⟩,(R (R u92 Z1446 92) u96 96),Z2642,Z3614⟩,⟨Z497,(R u101 Z1901 101),(R u22 Z2769 22),Z3833⟩,⟨(R u1 Z823 1),(R Z2167 u122 122),(R u121 Z2944 121),Z3949⟩,⟨(R (R Z1072 u69 69) u86 86),(R u63 Z2394 63),(R (R Z3313 u96 96) u127 127),(R Z4060 u29 29)⟩⟩,⟨⟨(R u71 Z331 71),(R u101 (R u65 Z1692 65) 101),Z2658,Z3663⟩,⟨(R (R Z570 u28 28) u44 44),(R u37 (R u7 Z1962 7) 37),Z2807,Z3878⟩,⟨(R u22 Z875 22),Z2252,(R (R (R Z3073 u44 44) u58 58) u64 64),Z3988⟩,⟨(R u22 Z1194 22),Z2475,Z3353,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4117,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1279 121),Z2537,Z3443⟩,⟨(R u65 Z424 65),Z1773,(R Z2697 u100 100),Z3756⟩,⟨(R u14 Z670 14),(R Z2060 u100 100),Z2902,Z3914⟩,⟨(R (R Z938 u23 23) u27 27),Z2325,(R u121 Z3149 121),Z4028⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4135,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u92 Z1423 92),(R Z2591 u122 122),Z3521⟩,⟨(R u14 Z458 14),(R u37 Z1873 37),Z2753,Z3787⟩,⟨(R u14 Z773 14),(R (R Z2140 u44 44) u58 58),(R u57 Z2927 57),Z3932⟩,⟨(R Z995 u28 28),Z2356,(R Z3209 u122 122),(R Z4046 u27 27)⟩⟩,⟨⟨⟨(R u22 (R u14 Z261 14) 22),Z4154,(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,(R Z1499 u95 95),Z2646,Z3618⟩,⟨Z525,(R u37 Z1907 37),(R u22 Z2773 22),Z3860⟩,⟨(R u65 Z847 65),(R Z2191 u44 44),(R u57 Z3001 57),Z3953⟩,⟨(R u22 Z1092 22),Z2415,Z3319,(R Z4079 u100 100)⟩⟩,⟨⟨(R u7 Z340 7),Z1712,Z2662,Z3691⟩,⟨(R u92 Z575 92),(R u101 (R u71 Z1988 71) 101),(R Z2829 u23 23),Z3882⟩,⟨Z879,Z2259,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z3992⟩,⟨(R u32 Z1199 32),Z2485,Z3385,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4121,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2563 u58 58),Z3454⟩,⟨Z443,Z1817,(R u37 Z2703 37),Z3761⟩,⟨(R (R u14 Z677 14) u30 30),(R u57 Z2074 57),Z2908,Z3919⟩,⟨Z947,Z2335,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4032⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4140,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u92 Z1430 92),Z2613,Z3534⟩,⟨Z476,(R u101 Z1889 101),Z2758,Z3823⟩,⟨(R u32 Z777 32),Z2144,(R u121 Z2936 121),Z3936⟩,⟨(R u92 Z1007 92),Z2367,(R u63 (R u31 Z3230 31) 63),(R Z4052 u29 29)⟩⟩,⟨⟨⟨(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23),Z4159,(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23),(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23)⟩,(R (R (R Z1552 u78 78) u86 86) u96 96),Z2650,Z3635⟩,⟨Z538,(R u37 Z1912 37),Z2790,Z3864⟩,⟨Z859,Z2211,(R u57 Z3013 57),Z3957⟩,⟨(R u71 Z1158 71),(R (R Z2456 u44 44) u64 64),Z3327,Z4085⟩⟩,⟨⟨(R u7 Z344 7),Z1728,Z2666,Z3712⟩,⟨(R u92 Z588 92),Z2011,(R Z2857 u127 127),Z3895⟩,⟨(R u22 Z883 22),Z2268,(R u92 Z3097 92),Z3996⟩,⟨Z1215,(R u57 Z2490 57),Z3395,(R Z4104 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4109 u100 100),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u121 Z1265 121),Z2511,Z3430⟩,⟨Z387,Z1755,Z2678,Z3719⟩,⟨Z641,Z2030,(R Z2881 u64 64),Z3904⟩,⟨Z905,Z2299,(R u57 Z3110 57),Z4021⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4126,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u92 Z1328 92),Z2570,Z3505⟩,⟨(R u14 Z451 14),Z1834,(R u101 Z2734 101),Z3775⟩,⟨(R u71 Z742 71),(R u121 Z2100 121),(R u57 Z2920 57),Z3925⟩,⟨Z966,Z2343,Z3192,(R Z4039 u27 27)⟩⟩,⟨⟨⟨Z157,Z4145,Z157,Z157⟩,(R (R u92 Z1441 92) u96 96),Z2630,Z3569⟩,⟨(R Z487 u78 78),(R u101 Z1896 101),(R u22 Z2766 22),Z3829⟩,⟨Z811,Z2161,(R u121 Z2941 121),Z3946⟩,⟨Z1060,Z2383,Z3304,(R Z4057 u29 29)⟩⟩,⟨⟨(R u71 Z327 71),(R u37 (R u1 Z1672 1) 37),Z2655,Z3656⟩,⟨Z548,(R u101 Z1939 101),(R Z2803 u86 86),Z3875⟩,⟨(R u22 Z869 22),Z2221,(R u121 Z3040 121),Z3985⟩,⟨(R u71 Z1174 71),Z2463,Z3337,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4114,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u121 Z1274 121),(R u121 Z2525 121),Z3436⟩,⟨(R u1 Z402 1),(R Z1760 u100 100),Z2686,Z3737⟩,⟨(R u14 Z656 14),Z2035,Z2887,(R Z3908 u29 29)⟩,⟨(R Z913 u86 86),(R u101 Z2316 101),(R u121 Z3136 121),Z4025⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4132,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u92 Z1375 92),Z2586,Z3512⟩,⟨Z455,(R Z1842 u44 44),(R u101 Z2742 101),Z3782⟩,⟨(R u32 (R u14 Z770 14) 32),Z2112,(R u57 Z2924 57),Z3929⟩,⟨(R Z991 u28 28),(R u14 Z2347 14),(R Z3205 u122 122),(R Z4043 u27 27)⟩⟩,⟨⟨⟨Z161,Z4150,Z161,Z161⟩,Z1478,Z2643,Z3615⟩,⟨(R (R Z514 u15 15) u27 27),(R u101 (R Z1904 u69 69) 101),Z2770,Z3854⟩,⟨(R u1 Z825 1),(R Z2168 u122 122),(R (R u121 Z2945 121) u122 122),Z3950⟩,⟨(R (R Z1073 u69 69) u86 86),(R Z2404 u15 15),(R (R Z3314 u96 96) u127 127),(R Z4061 u29 29)⟩⟩,⟨⟨(R u71 Z332 71),(R u101 (R u65 Z1698 65) 101),Z2659,Z3665⟩,⟨(R (R Z571 u28 28) u44 44),(R u37 (R u7 Z1971 7) 37),(R u63 Z2808 63),Z3879⟩,⟨(R u22 Z876 22),Z2253,(R (R (R Z3074 u28 28) u58 58) u64 64),Z3989⟩,⟨(R u22 Z1195 22),Z2482,Z3359,Z4095⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4118,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u121 Z1280 121),Z2541,Z3445⟩,⟨(R u65 Z431 65),Z1788,(R Z2698 u100 100),Z3758⟩,⟨(R (R u14 Z673 14) u30 30),Z2064,Z2903,(R Z3915 u100 100)⟩,⟨(R (R Z943 u23 23) u27 27),Z2329,(R u121 Z3150 121),Z4029⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4136,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u92 Z1424 92),(R Z2592 u122 122),Z3528⟩,⟨(R u14 Z459 14),(R u37 Z1879 37),Z2754,Z3791⟩,⟨(R u32 (R u14 Z774 14) 32),(R (R Z2141 u44 44) u58 58),(R u57 Z2928 57),Z3933⟩,⟨(R Z996 u28 28),Z2358,(R Z3210 u122 122),(R Z4047 u27 27)⟩⟩,⟨⟨⟨(R u14 Z262 14),Z4155,(R u14 Z262 14),(R u14 Z262 14)⟩,Z1533,Z2647,Z3619⟩,⟨Z526,(R u37 Z1908 37),Z2780,Z3861⟩,⟨(R u65 Z849 65),(R Z2193 u44 44),(R u57 Z3002 57),Z3954⟩,⟨(R (R u22 Z1097 22) u30 30),(R Z2432 u127 127),Z3321,(R Z4080 u100 100)⟩⟩,⟨⟨(R u7 Z341 7),Z1724,Z2663,Z3696⟩,⟨(R u92 Z578 92),(R u101 (R u71 Z1997 71) 101),Z2833,Z3883⟩,⟨Z880,Z2261,(R u92 Z3085 92),Z3993⟩,⟨(R u32 Z1200 32),Z2486,Z3386,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4122,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1312 u28 28) u58 58),(R Z2565 u58 58),Z3456⟩,⟨Z444,Z1819,(R u37 Z2706 37),Z3762⟩,⟨(R (R u14 Z678 14) u30 30),(R u57 Z2076 57),Z2909,Z3920⟩,⟨Z952,(R u14 Z2336 14),(R (R (R Z3181 u30 30) u58 58) u64 64),(R (R Z4034 u27 27) u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4141,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u92 Z1434 92),Z2615,Z3563⟩,⟨Z480,(R u101 Z1890 101),(R u22 Z2760 22),Z3824⟩,⟨(R u32 Z778 32),Z2145,(R u121 Z2937 121),Z3940⟩,⟨(R u92 Z1014 92),Z2369,(R u63 (R u31 Z3231 31) 63),(R (R Z4053 u29 29) u100 100)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4160,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u32 (R u31 Z1614 31) 32),Z2651,Z3644⟩,⟨Z540,(R u37 Z1913 37),Z2791,Z3866⟩,⟨Z864,Z2217,(R u121 Z3027 121),Z3958⟩,⟨(R u71 Z1161 71),(R Z2457 u44 44),Z3328,Z4086⟩⟩,⟨⟨Z360,Z1732,Z2667,Z3713⟩,⟨(R u92 Z591 92),Z2022,(R Z2858 u127 127),Z3896⟩,⟨Z884,(R Z2274 u100 100),(R u92 Z3098 92),Z3997⟩,⟨Z1227,(R u57 Z2493 57),Z3397,(R Z4105 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4110 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u121 Z1268 121),(R u121 Z2516 121),Z3432⟩,⟨(R u1 Z389 1),Z1756,Z2680,Z3721⟩,⟨Z644,Z2031,(R Z2883 u64 64),(R Z3905 u27 27)⟩,⟨Z906,(R u101 Z2304 101),(R u57 Z3111 57),(R Z4022 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4127,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1339 u122 122),Z2573,Z3508⟩,⟨(R u14 Z452 14),Z1837,(R u101 Z2736 101),Z3776⟩,⟨(R u71 Z746 71),(R u121 Z2102 121),(R u57 Z2921 57),Z3926⟩,⟨Z968,(R u14 Z2344 14),Z3198,(R Z4040 u27 27)⟩⟩,⟨⟨⟨Z158,Z4147,Z158,Z158⟩,(R (R u92 Z1442 92) u96 96),Z2636,Z3570⟩,⟨(R Z488 u78 78),(R u101 Z1898 101),Z2767,Z3830⟩,⟨(R u1 Z814 1),(R Z2164 u122 122),(R u121 Z2942 121),Z3947⟩,⟨Z1062,(R u63 Z2385 63),Z3307,(R Z4058 u29 29)⟩⟩,⟨⟨(R u71 Z328 71),(R u37 (R u1 Z1677 1) 37),Z2656,Z3658⟩,⟨(R Z567 u28 28),Z1957,(R Z2804 u86 86),Z3876⟩,⟨(R u22 Z871 22),Z2222,(R u121 Z3041 121),Z3986⟩,⟨Z1182,Z2464,Z3339,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4115,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1276 121),(R u121 Z2529 121),Z3437⟩,⟨(R u65 Z415 65),(R Z1761 u100 100),Z2688,Z3752⟩,⟨(R u14 Z663 14),Z2051,Z2896,Z3912⟩,⟨Z917,(R u101 Z2317 101),(R u121 Z3137 121),Z4026⟩⟩,⟨⟨⟨Z88,Z4133,Z88,Z88⟩,(R Z1393 u95 95),(R Z2588 u122 122),Z3514⟩,⟨Z456,(R Z1843 u44 44),(R u101 Z2745 101),Z3783⟩,⟨(R u14 Z771 14),Z2117,(R u57 Z2925 57),Z3930⟩,⟨(R Z992 u28 28),(R u14 Z2348 14),(R Z3206 u122 122),(R Z4044 u27 27)⟩⟩,⟨⟨⟨Z163,Z4151,Z163,Z163⟩,(R Z1495 u95 95),Z2644,Z3616⟩,⟨(R Z515 u15 15),Z1905,(R u22 Z2771 22),Z3858⟩,⟨(R u65 Z840 65),(R Z2169 u122 122),Z2999,Z3951⟩,⟨(R u22 Z1088 22),Z2409,(R (R Z3315 u96 96) u127 127),(R Z4062 u29 29)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 (R u65 Z1703 65) 101),Z2660,Z3670⟩,⟨(R (R Z572 u28 28) u44 44),(R u37 (R u7 Z1973 7) 37),(R u63 Z2811 63),Z3880⟩,⟨(R u22 Z877 22),Z2255,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3990⟩,⟨(R u32 (R u22 Z1196 22) 32),Z2483,Z3382,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4119,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1288,Z2560,Z3446⟩,⟨Z436,(R Z1813 u100 100),(R Z2699 u100 100),Z3759⟩,⟨(R (R u14 Z675 14) u30 30),(R u57 Z2067 57),Z2906,(R Z3916 u100 100)⟩,⟨Z944,Z2332,Z3158,Z4030⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4137,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u92 Z1428 92),(R Z2593 u122 122),Z3530⟩,⟨Z460,(R u37 Z1880 37),Z2755,Z3792⟩,⟨(R u32 Z775 32),(R Z2142 u58 58),(R (R u57 Z2929 57) u58 58),Z3934⟩,⟨Z997,Z2361,(R u63 (R u31 Z3226 31) 63),(R Z4048 u27 27)⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u78 78) u86 86),Z4156,(R (R (R Z294 u69 69) u78 78) u86 86),(R (R (R Z294 u69 69) u78 78) u86 86)⟩,(R (R (R Z1547 u78 78) u86 86) u96 96),Z2648,Z3620⟩,⟨Z529,(R u37 Z1910 37),Z2781,Z3862⟩,⟨(R u65 Z854 65),(R Z2194 u44 44),(R u63 (R u57 Z3010 57) 63),Z3955⟩,⟨(R (R u22 Z1098 22) u30 30),(R Z2434 u127 127),Z3322,Z4082⟩⟩,⟨⟨(R u7 Z342 7),Z1726,Z2664,Z3708⟩,⟨(R u92 Z584 92),(R u101 (R u71 Z1999 71) 101),Z2839,Z3885⟩,⟨(R u22 Z881 22),Z2262,(R u92 Z3087 92),Z3994⟩,⟨Z1201,Z2487,Z3388,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4123,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1313 u30 30) u58 58),(R Z2566 u58 58),Z3458⟩,⟨(R u14 Z446 14),Z1822,(R u37 Z2710 37),Z3763⟩,⟨(R u71 Z733 71),(R u57 Z2080 57),Z2910,Z3921⟩,⟨Z958,(R u14 Z2339 14),(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z4036 u27 27)⟩⟩,⟨⟨⟨Z141,Z4142,Z141,Z141⟩,(R u92 Z1435 92),Z2616,Z3564⟩,⟨Z481,(R u101 Z1891 101),(R u22 Z2762 22),Z3826⟩,⟨Z791,Z2148,(R u121 Z2938 121),Z3942⟩,⟨Z1019,Z2372,(R (R u63 Z3232 63) u64 64),(R Z4054 u29 29)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4162,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2652,Z3645⟩,⟨Z541,(R u101 Z1932 101),Z2793,Z3868⟩,⟨(R u22 Z865 22),Z2218,(R u121 Z3028 121),Z3981⟩,⟨(R u71 Z1165 71),(R (R Z2458 u44 44) u64 64),Z3331,Z4087⟩⟩,⟨⟨(R u71 Z368 71),Z1734,Z2674,Z3715⟩,⟨Z594,Z2023,Z2859,Z3899⟩,⟨Z892,Z2276,(R Z3099 u122 122),(R Z4017 u27 27)⟩,⟨(R (R Z1229 u86 86) u96 96),(R u57 Z2497 57),Z3424,(R Z4106 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478469 ok2478469)
