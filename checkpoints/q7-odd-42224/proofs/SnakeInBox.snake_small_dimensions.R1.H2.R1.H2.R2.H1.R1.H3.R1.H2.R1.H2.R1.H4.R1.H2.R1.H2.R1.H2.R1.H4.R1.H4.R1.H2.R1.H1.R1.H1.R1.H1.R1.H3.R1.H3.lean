import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1565838 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 7121298999747529801888) (lf 139105000063164) (lf 141839281831940)) (node (lf 85837127663781805736280084) (lf 990910679573217476) (lf 3359067) (lf 85837127663781805736280084)) (node (lf 102815948431523) (lf 1008928926708973726) (lf 102815948431523) (lf 102815948431523)) (node (lf 12416639129) (lf 139104396091565) (lf 12416639129) (lf 12416639129))) (node (node (lf 9887797121270329483268) (lf 15637995657) (lf 8389533761) (lf 9887797121270329483268)) (node (lf 1318945) (lf 53332287332377) (lf 3219847) (lf 1318945)) (node (lf 12819226795) (lf 15772475619) (lf 12819226795) (lf 12819226795)) (node (lf 35738222026781) (lf 1144046262788374702) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 7674638256168252833928) (lf 14832771277) (lf 3277083) (lf 7674638256168252833928)) (node (lf 87650737709102135901454371) (lf 14967070875) (lf 1753174) (lf 87650737709102135901454371)) (node (lf 132504104607919) (lf 1044962122311188646) (lf 132504104607919) (lf 132504104607919)) (node (lf 139101174472861) (lf 1859795) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 963857191877664914) (lf 1080987069898653840) (lf 3408193) (lf 963857191877664914)) (node (lf 56628540203047) (lf 123709890863261) (lf 131956831289446) (lf 56628540203047)) (node (lf 93696104730989123407855638) (lf 16175145129) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 105015911309487) (lf 8389615707) (lf 105015911309487) (lf 105015911309487)))) (node (node (node (lf 10872832132) (lf 55531042086981) (lf 140204578824415) (lf 10872832132)) (node (lf 121506572230805) (lf 1761367) (lf 3539301) (lf 121506572230805)) (node (lf 90673421238059478307651620) (lf 123710025212113) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 864792845495894168) (lf 8855504637150434525356) (lf 864792845495894168) (lf 864792845495894168))) (node (node (lf 918820095555379332) (lf 1044953874766020804) (lf 3227907) (lf 918820095555379332)) (node (lf 35736342700049) (lf 15101272277) (lf 1245208) (lf 35736342700049)) (node (lf 16040583343) (lf 13134568226422340206628) (lf 16040583343) (lf 16040583343)) (node (lf 35738221912093) (lf 1085498367919587536) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 14161240211) (lf 13758931085) (lf 3408169) (lf 14161240211)) (node (lf 15235080355) (lf 1810525) (lf 1966192) (lf 15235080355)) (node (lf 132504104607889) (lf 57731273498665) (lf 132504104607889) (lf 132504104607889)) (node (lf 35738356244535) (lf 8523800631) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 84628054252200188107210760) (lf 5704933395) (lf 3547567) (lf 84628054252200188107210760)) (node (lf 1035923583082487970) (lf 139103053717661) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 105015777091735) (lf 9224444023324234498218) (lf 105015777091735) (lf 105015777091735)) (node (lf 140200551866527) (lf 17114833147) (lf 140200551866527) (lf 140200551866527)))) (node (node (node (lf 13221601413) (lf 15369674949) (lf 140203706269886) (lf 13221601413)) (node (lf 8117414157133615890572) (lf 999917878962176198) (lf 3539303) (lf 8117414157133615890572)) (node (lf 130303739076749) (lf 1013431976714698912) (lf 130303739076749) (lf 130303739076749)) (node (lf 138001528610971) (lf 62129856897071) (lf 138001528610971) (lf 138001528610971))) (node (node (lf 1433759) (lf 181426532859980) (lf 3195149) (lf 1433759)) (node (lf 123705863954589) (lf 1794139) (lf 126455112319016) (lf 123705863954589)) (node (lf 35737416605737) (lf 1892455) (lf 35737416605737) (lf 35737416605737)) (node (lf 106115557187757) (lf 1007735) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 954846693886673028) (lf 8707854109071898083468) (lf 3408183) (lf 954846693886673028)) (node (lf 55528357437477) (lf 68725718556701) (lf 123158187999296) (lf 55528357437477)) (node (lf 3691405331) (lf 15638257893) (lf 3691405331) (lf 3691405331)) (node (lf 69823216705591) (lf 15638143161) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 32437673631771) (lf 981902380739747986) (lf 3244363) (lf 32437673631771)) (node (lf 89464347826474012186542088) (lf 53332690034775) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 855784546461073558) (lf 62129722662957) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9371810785588483047582) (lf 17114816747) (lf 9371810785588483047582) (lf 9371810785588483047582)))) (node (node (node (lf 22541666164741) (lf 15436792007) (lf 8523751521) (lf 22541666164741)) (node (lf 12819095707) (lf 999917328870719638) (lf 3391859) (lf 12819095707)) (node (lf 8707709974640019669132) (lf 6913040483) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9224227824150619963546) (lf 140203773485287) (lf 9224227824150619963546) (lf 9224227824150619963546))) (node (node (lf 11879456905) (lf 15705260236) (lf 3408153) (lf 11879456905)) (node (lf 123705863938193) (lf 14832853203) (lf 1490998) (lf 123705863938193)) (node (lf 62126769446953) (lf 108203214755541699262988326) (lf 62126769446953) (lf 62126769446953)) (node (lf 139100906021037) (lf 13651140118577370775602) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 30238650343447) (lf 14027432081) (lf 3359035) (lf 30238650343447)) (node (lf 30239321546787) (lf 139103053766813) (lf 138553498501216) (lf 30239321546787)) (node (lf 12550824099) (lf 15638257833) (lf 12550824099) (lf 12550824099)) (node (lf 106115691372719) (lf 15571026104) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 102815008792731) (lf 12544182333624451366932) (lf 3359063) (lf 102815008792731)) (node (lf 32438747504683) (lf 140202833862871) (lf 32438747504683) (lf 32438747504683)) (node (lf 31339772715033) (lf 139104127639725) (lf 31339772715033) (lf 31339772715033)) (node (lf 106115691389105) (lf 16846119099) (lf 106115691389105) (lf 106115691389105))))) (node (node (node (node (lf 1204357) (lf 869299194305052832) (lf 139104999932092) (lf 1204357)) (node (lf 85837127663781805736230924) (lf 990910679573217428) (lf 3514795) (lf 85837127663781805736230924)) (node (lf 129205167038635) (lf 1144036915530088606) (lf 129205167038635) (lf 129205167038635)) (node (lf 12953526441) (lf 132507057627309) (lf 12953526441) (lf 12953526441))) (node (node (lf 95117487743109) (lf 15638077637) (lf 8389402689) (lf 95117487743109)) (node (lf 18143888220177) (lf 14564384981) (lf 3391869) (lf 18143888220177)) (node (lf 16040452267) (lf 15504007331) (lf 16040452267) (lf 16040452267)) (node (lf 68723839311931) (lf 111225344864161882050265136) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 10134659219) (lf 15906513101) (lf 3522845) (lf 10134659219)) (node (lf 11208532131) (lf 14698569883) (lf 1835104) (lf 11208532131)) (node (lf 106114751766673) (lf 1071984270166769830) (lf 106114751766673) (lf 106114751766673)) (node (lf 139100905906333) (lf 1728691) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 1253401) (lf 1728595) (lf 3440961) (lf 1253401)) (node (lf 100617059377319) (lf 139103322218653) (lf 138554572243056) (lf 100617059377319)) (node (lf 93696104703966975552176150) (lf 1908905) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 105015911309471) (lf 8389615675) (lf 105015911309471) (lf 105015911309471)))) (node (node (node (lf 1089541) (lf 55531042021381) (lf 140204511707358) (lf 1089541)) (node (lf 6936696433977169445004) (lf 103366625961301253300994070) (lf 3359079) (lf 6936696433977169445004)) (node (lf 97318390292645) (lf 1013431976714764496) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531963) (lf 1957999) (lf 1531963) (lf 1531963))) (node (node (lf 148437157003280) (lf 972891882010476680) (lf 3252619) (lf 148437157003280)) (node (lf 53328528744465) (lf 1777877) (lf 1277980) (lf 53328528744465)) (node (lf 8781505959783715651750) (lf 13134550210374361710628) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 68723839311917) (lf 1085498367919587504) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 46730922074131) (lf 15906611405) (lf 3522857) (lf 46730922074131)) (node (lf 8338730055520019054755) (lf 51133398294557) (lf 2064508) (lf 8338730055520019054755)) (node (lf 8855301943827497287824) (lf 62129454243881) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 35738356244527) (lf 7986798679) (lf 35738356244527) (lf 35738356244527))) (node (node (lf 84628054252200188107194376) (lf 14430150867) (lf 3211591) (lf 84628054252200188107194376)) (node (lf 1384489) (lf 139103053652125) (lf 1384489) (lf 1384489)) (node (lf 855785096552530086) (lf 1941613) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 140200551833775) (lf 16980599019) (lf 140200551833775) (lf 140200551833775)))) (node (node (node (lf 13221666949) (lf 1630279) (lf 8523849841) (lf 13221666949)) (node (lf 4228112411) (lf 999917878962176150) (lf 3285391) (lf 4228112411)) (node (lf 6936768500368374268044) (lf 1013431976446263456) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7010609527555859234970) (lf 140203907735787) (lf 7010609527555859234970) (lf 7010609527555859234970))) (node (node (lf 11678236816) (lf 1794253) (lf 3211535) (lf 11678236816)) (node (lf 123708011454623) (lf 6376104027) (lf 131952670539816) (lf 123708011454623)) (node (lf 62125695672361) (lf 108203214782563847118798918) (lf 62125695672361) (lf 62125695672361)) (node (lf 106115557187741) (lf 974947) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 1237015) (lf 1712209) (lf 3473719) (lf 1237015)) (node (lf 55528088969221) (lf 139103322218715) (lf 131954281152576) (lf 55528088969221)) (node (lf 12550856883) (lf 16175145191) (lf 12550856883) (lf 12550856883)) (node (lf 106115691405487) (lf 1900760) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 32437539397651) (lf 1744981) (lf 3391829) (lf 32437539397651)) (node (lf 89464347826477860678582280) (lf 69825498701911) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1515577) (lf 139104396091627) (lf 1515577) (lf 1515577)) (node (lf 1581121) (lf 17114816731) (lf 1581121) (lf 1581121)))) (node (node (node (lf 22541666230281) (lf 14564253893) (lf 8523751489) (lf 22541666230281)) (node (lf 14966579355) (lf 1777753) (lf 3539315) (lf 14966579355)) (node (lf 8707709976289488437388) (lf 6778806307) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9224218816401005428890) (lf 140203773452463) (lf 9224218816401005428890) (lf 9224218816401005428890))) (node (node (lf 14026940553) (lf 1679437) (lf 3424537) (lf 14026940553)) (node (lf 123708011454621) (lf 16846135515) (lf 1523770) (lf 123708011454621)) (node (lf 62125695639569) (lf 131407143526567) (lf 62125695639569) (lf 62125695639569)) (node (lf 139100906021021) (lf 2056419) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 47830836387863) (lf 132505178579089) (lf 3391803) (lf 47830836387863)) (node (lf 56627600613411) (lf 139103322218709) (lf 139653010145376) (lf 56627600613411)) (node (lf 12550824083) (lf 1908965) (lf 12550824083) (lf 12550824083)) (node (lf 140200686117047) (lf 15571026104) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 102814874558611) (lf 12544200348022960848916) (lf 3408215) (lf 102814874558611)) (node (lf 32438613270563) (lf 140202833862815) (lf 32438613270563) (lf 32438613270563)) (node (lf 35737953443865) (lf 139104396091621) (lf 35737953443865) (lf 35737953443865)) (node (lf 106115691389089) (lf 2072701) (lf 106115691389089) (lf 106115691389089))))) (node (node (node (node (lf 1335429) (lf 869298094524989600) (lf 1139548160517701820) (lf 1335429)) (node (lf 88521223397525) (lf 972894631594852500) (lf 3391845) (lf 88521223397525)) (node (lf 1053937981860438178) (lf 1843297) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 12953526425) (lf 139104127590605) (lf 12953526425) (lf 12953526425))) (node (node (lf 95118293082253) (lf 15637979273) (lf 7584096321) (lf 95118293082253)) (node (lf 35736342732825) (lf 15101272279) (lf 3416479) (lf 35736342732825)) (node (lf 12819226791) (lf 15772442787) (lf 12819226791) (lf 12819226791)) (node (lf 68723570860077) (lf 132507192107241) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 10403111059) (lf 14832738501) (lf 3391779) (lf 10403111059)) (node (lf 11476983971) (lf 16846119067) (lf 1867876) (lf 11476983971)) (node (lf 132504104607917) (lf 1908841) (lf 132504104607917) (lf 132504104607917)) (node (lf 864795044787617948) (lf 137454121795762) (lf 864795044787617948) (lf 864795044787617948))) (node (node (lf 84628054252200188107210772) (lf 5839167571) (lf 3473729) (lf 84628054252200188107210772)) (node (lf 127005338427555) (lf 139103053717709) (lf 139654083887216) (lf 127005338427555)) (node (lf 93696104730989123407757334) (lf 16040960235) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 140200551866551) (lf 8255266875) (lf 140200551866551) (lf 140200551866551)))) (node (node (node (lf 10000343173) (lf 14295867589) (lf 140204511707326) (lf 10000343173)) (node (lf 8117414157133615939732) (lf 103367511432038939215151126) (lf 3408231) (lf 8117414157133615939732)) (node (lf 103915460059301) (lf 8302034753247350751392) (lf 103915460059301) (lf 103915460059301)) (node (lf 94905178124558541550665770) (lf 62129856929839) (lf 94905178124558541550665770) (lf 94905178124558541550665770))) (node (node (lf 1302673) (lf 1044953874094915720) (lf 3260675) (lf 1302673)) (node (lf 53330676293657) (lf 1843417) (lf 1376296) (lf 53330676293657)) (node (lf 1450033) (lf 1062977070778040516) (lf 1450033) (lf 1450033)) (node (lf 68723839311901) (lf 1085498367650955440) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 46731190542357) (lf 14832738445) (lf 3391789) (lf 46731190542357)) (node (lf 1351717) (lf 68725987057749) (lf 2080894) (lf 1351717)) (node (lf 1466419) (lf 62129454227497) (lf 1466419) (lf 1466419)) (node (lf 34638576148527) (lf 7986798647) (lf 34638576148527) (lf 34638576148527))) (node (node (lf 88520954912905) (lf 14698586323) (lf 3227975) (lf 88520954912905)) (node (lf 22542605918217) (lf 8265136760400524181660) (lf 22542605918217) (lf 22542605918217)) (node (lf 855785096552530070) (lf 68727060930661) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 140200551833759) (lf 16980599003) (lf 140200551833759) (lf 140200551833759)))) (node (node (node (lf 13221798021) (lf 21878194247) (lf 8523849825) (lf 13221798021)) (node (lf 12819112095) (lf 972895731106496662) (lf 3457393) (lf 12819112095)) (node (lf 8707655931444491223180) (lf 1013430876934635680) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9224227824150620029098) (lf 140203907735783) (lf 9224227824150620029098) (lf 9224227824150620029098))) (node (node (lf 1187857) (lf 1925325) (lf 3244303) (lf 1187857)) (node (lf 88521223381137) (lf 104576584825608357357961242) (lf 1409068) (lf 88521223381137)) (node (lf 35737416605713) (lf 108203214782563847118798886) (lf 35737416605713) (lf 35737416605713)) (node (lf 139101174472891) (lf 974899) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 30238247673875) (lf 15101206733) (lf 3506487) (lf 30238247673875)) (node (lf 95119098552483) (lf 139103053766869) (lf 139650862661696) (lf 95119098552483)) (node (lf 12282388643) (lf 16175145191) (lf 12282388643) (lf 12282388643)) (node (lf 106115691405471) (lf 1900728) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 50031738724379) (lf 12544200349672429731908) (lf 3473749) (lf 50031738724379)) (node (lf 89464347826477860678565896) (lf 53332690001951) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 35737953558569) (lf 132507057873069) (lf 35737953558569) (lf 35737953558569)) (node (lf 96716463925156082222497824) (lf 17114816699) (lf 96716463925156082222497824) (lf 96716463925156082222497824)))) (node (node (node (lf 10268844169) (lf 14564335815) (lf 8523620417) (lf 10268844169)) (node (lf 14966579351) (lf 48934106603545) (lf 3252619) (lf 14966579351)) (node (lf 11879702695) (lf 6913024035) (lf 11879702695) (lf 11879702695)) (node (lf 9224227823600260169882) (lf 1144046262788374758) (lf 9224227823600260169882) (lf 9224227823600260169882))) (node (node (lf 11879587985) (lf 6241755205) (lf 3490073) (lf 11879587985)) (node (lf 123705863905425) (lf 14967070931) (lf 1572928) (lf 123705863905425)) (node (lf 106114751783085) (lf 1071984270166999238) (lf 106114751783085) (lf 106114751783085)) (node (lf 106115557073053) (lf 2056403) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 47832447000599) (lf 15101206673) (lf 3244349) (lf 47832447000599)) (node (lf 30239724216359) (lf 123709890928797) (lf 126459138850916) (lf 30239724216359)) (node (lf 93694038668630720082395158) (lf 15638241449) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 140200686117039) (lf 2056315) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 120409073885339) (lf 121510330785989) (lf 3490135) (lf 120409073885339)) (node (lf 58827831894059) (lf 140202699612375) (lf 58827831894059) (lf 58827831894059)) (node (lf 12953526455) (lf 132507057823917) (lf 12953526455) (lf 12953526455)) (node (lf 106115557171377) (lf 14020088513050138345532) (lf 106115557171377) (lf 106115557171377))))) (node (node (node (node (lf 1335443) (lf 1613893) (lf 139104060407996) (lf 1335443)) (node (lf 121506840682651) (lf 990910679573102740) (lf 3457381) (lf 121506840682651)) (node (lf 1417261) (lf 6510338141) (lf 1417261) (lf 1417261)) (node (lf 12416524441) (lf 139104127393965) (lf 12416524441) (lf 12416524441))) (node (node (lf 112711552966797) (lf 15638077577) (lf 3195139) (lf 112711552966797)) (node (lf 53328528777241) (lf 1777879) (lf 3383707) (lf 53328528777241)) (node (lf 16040452263) (lf 13134568226422340206660) (lf 16040452263) (lf 16040452263)) (node (lf 68723570860061) (lf 132507192107217) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 12013723795) (lf 15906480325) (lf 3375401) (lf 12013723795)) (node (lf 12013854883) (lf 9224371956933029675162) (lf 1884262) (lf 12013854883)) (node (lf 132503030833297) (lf 62129454243941) (lf 132503030833297) (lf 132503030833297)) (node (lf 1564735) (lf 8523800679) (lf 1564735) (lf 1564735))) (node (node (lf 84628054252196339615170568) (lf 6107603027) (lf 3522881) (lf 84628054252196339615170568)) (node (lf 819750800968704162) (lf 121510330736797) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 105015777091751) (lf 16040943787) (lf 105015777091751) (lf 105015777091751)) (node (lf 140200551866543) (lf 8255135803) (lf 140200551866543) (lf 140200551866543)))) (node (node (node (lf 11074084997) (lf 15369609413) (lf 140204511576254) (lf 11074084997)) (node (lf 8117414157133615939724) (lf 103367511405016791359471638) (lf 3457383) (lf 8117414157133615939724)) (node (lf 130303739125925) (lf 1013431976714764448) (lf 130303739125925) (lf 130303739125925)) (node (lf 94905178124558541550665754) (lf 69826572574823) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 1433745) (lf 1044953874766004360) (lf 3547567) (lf 1433745)) (node (lf 106113677910173) (lf 1777817) (lf 125355600674856) (lf 106113677910173)) (node (lf 35737416622125) (lf 1044961022799544484) (lf 35737416622125) (lf 35737416622125)) (node (lf 11658630518499585654812) (lf 1085497268139327664) (lf 11658630518499585654812) (lf 11658630518499585654812))) (node (node (lf 46730922074117) (lf 15906480269) (lf 3359031) (lf 46730922074117)) (node (lf 55528088969251) (lf 53332555767837) (lf 131953610063926) (lf 55528088969251)) (node (lf 3959873587) (lf 132506789404901) (lf 3959873587) (lf 3959873587)) (node (lf 34638576148511) (lf 7986667575) (lf 34638576148511) (lf 34638576148511))) (node (node (lf 101715094446217) (lf 14698602707) (lf 3195211) (lf 101715094446217)) (node (lf 89464347826477860678582308) (lf 1826911) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 855785096552431766) (lf 62129722662989) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 7084410014100092207262) (lf 16980598971) (lf 7084410014100092207262) (lf 7084410014100092207262)))) (node (node (node (lf 1122313) (lf 21878325319) (lf 8523849793) (lf 1122313)) (node (lf 10671579287) (lf 999917878962077846) (lf 3482023) (lf 10671579287)) (node (lf 8707709976289488486540) (lf 1859683) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9224227824150620029082) (lf 140203907735727) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 10805715081) (lf 1925339) (lf 3375385) (lf 10805715081)) (node (lf 106113677893777) (lf 14967087323) (lf 102266124582956) (lf 106113677893777)) (node (lf 62126769446957) (lf 108202919607636519910162470) (lf 62126769446957) (lf 62126769446957)) (node (lf 103916399599773) (lf 811091) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 47830433718291) (lf 16174948557) (lf 3522871) (lf 47830433718291)) (node (lf 1368103) (lf 121510733455517) (lf 131956428636256) (lf 1368103)) (node (lf 12282388627) (lf 1908967) (lf 12282388627) (lf 12282388627)) (node (lf 140200686117051) (lf 1769656) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 10404368998033204142098) (lf 12544200349672429731860) (lf 3539285) (lf 10404368998033204142098)) (node (lf 101716705222823) (lf 140202833862875) (lf 101716705222823) (lf 101716705222823)) (node (lf 35737953558553) (lf 139104127639781) (lf 35737953558553) (lf 35737953558553)) (node (lf 106115691421881) (lf 16846250171) (lf 106115691421881) (lf 106115691421881)))) (node (node (node (lf 756688309946753156) (lf 15638077639) (lf 8389533793) (lf 756688309946753156)) (node (lf 14966841503) (lf 53332287348761) (lf 3449251) (lf 14966841503)) (node (lf 12819243183) (lf 15504023779) (lf 12819243183) (lf 12819243183)) (node (lf 1548349) (lf 1080995317913796782) (lf 1548349) (lf 1548349))) (node (node (lf 14027202705) (lf 7315496973) (lf 3522841) (lf 14027202705)) (node (lf 123708011454609) (lf 16846151899) (lf 1736788) (lf 123708011454609)) (node (lf 132503030849709) (lf 1071984270166999206) (lf 132503030849709) (lf 132503030849709)) (node (lf 139101174472877) (lf 2056371) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 819742003801809042) (lf 16174948497) (lf 3375425) (lf 819742003801809042)) (node (lf 56628540153895) (lf 139103322218701) (lf 131956697071716) (lf 56628540153895)) (node (lf 93696104730989123407855654) (lf 1974505) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 140200686117023) (lf 8389615723) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 981871590655615122) (lf 117112149942421) (lf 3539287) (lf 981871590655615122)) (node (lf 102816082665643) (lf 140202699612319) (lf 102816082665643) (lf 102816082665643)) (node (lf 12416639145) (lf 139104396091597) (lf 12416639145) (lf 12416639145)) (node (lf 106115288670369) (lf 139105000063196) (lf 106115288670369) (lf 106115288670369))))))
set_option maxRecDepth 524288 in
private def p1565838 : Prog := (q (q (ReplayFast.packedGroup 6 0x704201840105b20dda2c2c4b902f212b22c1c42109a116060ab80608aff108425e457d81c607ac0b541a5883e132a04bc1a509690116022809684c3090c1304201840204ac057457b883e13220eec1dd072e10322bcc319068e0ca22bbc41509990cd618c83470669025e04b806081fb08c407e802a8aeb0bdc1f9840e8ae70b4429c457189b6136420984d68adf15b426a841909a515b6211842509c5049609081250195019e0338162876f0edc193456b85d60dfc20240af816e02bc01945178a7a15ac28b455f856e0aec2af840a8a670d3c299456b872a102c04f840c885702ec10240ed86c60f4a06ec0dd01b210aa033c0ed00cd109e025804f084d13b60bf84ec848f0efc04e824686bb0d741ea456982fe0d621edc36307b50e3e1a3838e8a030d7c2804567854e08622b2c26b05010b5616a82828ac70d7c1ea456186be101a25bc3410186154a1acc35907a90fae1f584b68abf07741cf454f83060f522a1c2ad09e510de146843700c9029e05380648347068c25d4431824a049c206409382b2150a03dc15b00f6065a040c43f0a9e11b2010c0810106024c0108431086515760be83d68ab710b4229455982aa055c004455780b6015c21544ef81a204cc1b884ee8aab084419783c10509154e1a0833d024e039a2a8c2ad0629153e2228454837b12ac0de84b489ef0a7427b4539853a14e20e7c357098d07360e781cd0055147e0a7851e86f7053c02c837a8a4b0e4c1f8840a871b1214274820b01a6149218dc14f0a3905b60ed816c819f0c6c067437b839e0582051c01b014601aa19cc4c906f61312165c38706f208e2159c1c70819033e06783288153006c054806a84f3109c2148433071a08c2133c31d067108f613b823d04f1052613380750596052413382b304ed11be104846e829700c4016814a8a9b05f41ea4377870a0ddc11c454b81a20ca2021c04300c1151e230854589d21502294c265054214a4146843788f210da2a0c2a1009a0b3c13b453f84a60c42296c3cd01be0d2418c83388a4f0a9c29044a786ae0cfa078c01901e11296152854684d309a413b4407854e0f4a07ac52d01e90fb60c483d687d7100c20383eb07da12861c38238893b10fc23681c705de103a24dc0d109dd0f26068852682bf0f240af439987320cf224cc1b7004a044a08dc1b70235125e1cc832106d11256080853f0471124e12e8040833b054c0f2819c891f056c0ac800883c701e40f181928907054c0f2814387ea065209ec1b1027a050c240c1d3006601e40c9402982b2066a008c011005111f608b8375047103fe0db80fe88db0f3c2a0400189260002234c49d08d9109e250842688631284218444b88d2112a15ac4a50569030625280c088b7129422d4445890611f221ac497092910b624b848e8293129c0a443b989360ee215ac4990771052624082b481831114060402b886a00aa000c42d000105160a2814881ff054c07f447182ea11c22a0c29d0a8903861e680e0828b05142a04105824604121c7c38f0a930c6419a454785f20c3a2a2c26500ba0a32213c427000111660378040812b129c22c403d807a025209fc147027e00ca2a1c101032914fe1fb819485770aec15b840e849b092c12681168207054c0db83f70206065228dc3f706ca10320a4c1b30a7e0fd40eb81b30282052403c8193032e0564082840c8a330e642064199872a146428d419383320efc0c94541836214fe0eb82028a7b0d541ca83ac8a77077c019813d040514e613282768a6f0d9411c453583d607b40194533863e146a082c367020914c606a81010225146e1ca833c80db00dc006806d003d0a4e152829289df0c641a4851b0a5a0ca20bbc1770392053c0fa84ef087d14be02c80550855127e15283d6887f01741e781608877127c21d442f885e10fa219c433005513ce1ab83d288e3053c0e480df0a3a111c079423188e208c2239c4f308e514b624284488a570fa42664529854202b4032452786320dc4194452586560edc13c4523855a14861ad83d28a3f03740e6815e887b120c21e451d879a037c0af451b8692037c0774479894e11e228cc3bb081913fe1f484fe829305240a080328a2f097c01943a186ca0e84094812303291426203840306e60dfc28441e184ca0a3207fc0ff006601e40f1819681ff03fc0f041e9830614120f0c1e10329079e0f381e90065145617c840e83ab04040cd41d383a60752289c1bb080514460f2816c8a1f0d7c1e9450d87d2100a285c3eb0a130fb411c450782e614161b183d483bf07740ef8032848f07b40b64245848e09141ff450385560f4a280c2ad07a513fe1ca840c89fb0fa41ff419d87ea06721edc2ab07b513ee0ed840c83ab075401941d983b205ba04ac11f012a00ca221c42f08851216252848489f30e0420044f784ca09e2226c4a50899113e1f4840a888f113c223409b813601fa237c02b046210cc250846e89eb0d441ea429584d60a5222bc42f08ad017e04b804500bd13ce25284388237009408d44f1830613b2251c4a50945122e253848a89df117c227c4a7089d13b61b083d4885700040158427094210ca214c001085610a2243c497090d119e0fa842f08cd13ae0ed81e5038913a6252847283df00b401781ee89cf02e40588032872306f405d8202851f0f3c02e829f051d038607083910669) (q (ReplayFast.packedGroup 6 0x15f42c080d48233108408c4199869a148c262409b88e614e201dc2c10135007e0d684ca801b0aac1ad800c801f083411c400d842208b4114803b003e003c006855483230544255418d837600a202fc29900be0b1a0c3c4230985046628084c88093012408c416584120dbc0b240038466000a09fc3cd027d000e016800280ff0f3c03f413f869204fa028c3c700a10196052804d00c906062a184c682f7061c2544087855a021a0a1c1430a0205ea088c19f031a044425a818b07de01d40ae81d106f206020c6c2e300710606169823882f7106c264416782f6141c2564165876e09ea0afc3190692152a00cc04f0031057620183ef07d5051e21284c882871074261413d827a050a08dc0ff028e046a00cc01900d5056613682d482a3052c25a84c909f204f609e85088297070c25a41438ad6100c20082d906e608e209fc0df0a9100fe06f803e8257034c095413d85d6142a095c20b065504960dc84b482330b0c138411788321322089c1a10955035606a816e80eb0fbc03a4111835212aa087c4cb035612d2085c1a30995040616b82e7047103f61f8851881ef0fcc17e840a80eb06e4200407387d21032038c3b1076a063c0c6807300ea01c421480fc81cb05fc282408b81160f52071c18107ad03760f2815302e103560718032818b0b7c1c284fc8187054c28840b7872a0d541d440b587ea054c1e240998186039a049c395067d023e17c8291052e0ef40b48514811706641ca81670685004e14080130505021e0bf83d6810b0afc1e24079876601e203ec34d065101e61b8834d0a9501be0c1835c80ab03740b1405181be0e3a020c0df010d00fe0a7815e807b054402a816280730fbc289402985c6100a013c363080d007600e8039005200fc1c1807d0991009604c84ac803b00a411a801d036e0014080802502b2001c013813d0286045c126838304860e7401e81d3016e024405a8050807b04040db8025027a044c0618029022e090c126801d000a001c100812b04a202bc020809100de0142013c027020206dc03e8085007a024c0c983f500f204fc085408580fa00a40db8101004a045c1c184c8807b00f403e8029004e06dc01284c9024a0fd40c8808f05c2021421184bc810b134420b84da80fb15fc0134029804e06dc002807d0202009411c802900f2021408b813d027e15fc2644085810a12f404581b70202009c0ac81430195022e002807d04720dd42644085800a01f411c8375010a1322043c165076a0572042c421004d00fe0128101036e00fc08c403982b2040401281b7000a01f400e813d08fa02140438117018a050c191800708560e440c280510116064401c40cb88261332042c005020206dc012813d00fa009c1fd8159028611f404240b58406081422c81d2810f06dc002807d020204f4012847d02b2050c01383fb017602161fc84e507f6107c2b8403f836e04040128027022e04f4042803f0906021c0808483021500fe06a8101004a06dc08b813d010a052c01383fb02b2032c05a84d302160fd40ca803d03ce00fc2b684d705c21542065c101004a06dc08b800500fa08e4124810f050902d60138101004a06dc08b813d0afd026625e81750971021e210841309a90216080813d01aa06dc1a9813f03c60f541e982af031100e61d084a6804f001403e80270596132a013c4cb036e0fbc2004025800a01f40db8027004a092200ec1590202001403e81b705d2044415580e507820ef40ca819b024a009404c80cb003a021c042828707ae0f4c0fd803904460c0c185838c8073079c0f280b50311007607b810102b206dc15580e5077a065401283c1019600e40f381d703ca00741f640398556001403e815905d2044407283bd020206dc0ca8125033602640128039022e03dc117830304c20b74186422f807608ba085c4e5082e134a07bc1b7055603940ac8101077a065401280f70222066c04c8039022e001403e812505d20864121823906ca08bc08583010816098626683f9080a1362117c2ab03ce098418182dd061d00e6155803d023e00cc01c803f01ee0866117822b06ae086207bc27f04fa0242065c10102b20f6c06a853101ee032a0f8c4c9027212b2092c159020206dc0ca819b01320094002807d027e11f2088c26b05460392012c101000a01f40db8159004e009411c81d303ce0c9401483f7013203fc0f88125025204441b444058832138a174c00500fa06dc1f782e90596101223ec117070611f2072c00500fa05640728239064a0fdc1e2438d8ade0e32142c11f05090d1e1a3848109ba0d2c26f448186920d342704347895e12cc1a384b087f310542b84285827a07c2044c28101120a121c6c4d90b06135a072c20d05ce0a02062c0c3018a039424c825083ab0fa40e8c4010496100a0afc1d102bd01f60db807d07f2123c0ea4269809e0e32025c04b04d1050e0eb814287330b8c1cc43e787ea07721ccc52b080502ae0c2805080d302ac00d806880530fdc014419787f201f40cb429f87e60a7a190c3f107e608e2033c17900cd0a7e11b855e82930f9c0a4425183661202124c159092902a60bd80a8821f0fc424b410d86420e62008c2490021042e0128492814f0d2c09c80ee80ff10fc22b83b880470de4200401580ba0a7c05340038046000c00a800f021a042c087819700820944043807e8b0f) (ReplayFast.packedGroup 6 0x26005800901da007621280198552130a005c0090a060d842644009897e000e0a184cd0006002c0048019022612ea00cc1430a56002c0cf8111098612ac0d484b509f2051a004c0030016067c0a1852b005204f40a384c28007132c06084cb0016042c1fa801f021e067c255801d0186054c0f2848301fe040c0cb807b0472002412d83830006046a005c00b02861332005c167004202940058019004e00d401c80e5098613040f88265008900e600c84c306be009c01a8423004213b40a180a50016130425684cb04ca14ac01c80458a8e07d201cc12d026212d41c083ff07560ebc1c9824104be08e429a82ba806b15840a380190985009e00c80210072009c261803500f100e62b08019004212e401ac4c3059e013426184c10136005200cc54300320a742608019053600e40a183d702fe140429183d3068a008402680a50016023c17c8213043e0c2c1648119099614ac28a844f03ca14d41c584bb006a132426381f1095a13140fa831908be118404a848b09d21214199833702ca04ac06d80708073006414d83d707a607cc03180388033150c0298021009a0294005814304e6018c03f828904ca140402f8523068e021c295804509761324256813903ea117c230846308ca13a4242843b086a14e427b823d0292019403580a900321314164820700b6015c00b82ad09fa08641b58253019e09e41d140878232132a041c43909d20206026857280ff1304029850100be050c15683d707a6008402680a50016023c17c821f06160b242648421099614ac28a81690526098c13b847703e2119a02fc08700a500860b38020808b0794022402783e6018c01340218042130c212805f0042130c15080ad0956050c05a852b0992020c0c8813d037612ec04082d904720e4c292840d03da01fa040c4c909da12b4005813103ea118c21d801908c21214226845f08f2050c29584fd06d60ce4068815f0212131c2b080fb01f213fc1ca808b098214d4205821304ca00d417785570515017e01084c3084a017a013c2a7004e0fb202fc0b50956132404180210986050c295813d032206ec25d805f05b208e41c98525081a027c03fc5610601017e25c814f02861324056852b0016018c27e833906e608e40408395074a0f4c2b3805f098205dc097813500fd020607b840b09820bbc040407f856212e40a782a100c6131c2b3831900be1304132843f010201fc228830705ea0f94274846f04e9017e13782fd00bd008625580b500a6050c1cc814b018a132409b82e30016028c0fa80a1094a035401085348147050c1cc814b018a132409b82e309fa0dac2308465090a10d404384ad033203241bb84c501460602064c2e305ee15d422781eb0716139c29f83a2818b0b8c06284fc80a707cc0318052818b020c1b9823905ee113c1cb83a709ce0c42045c3530115023e24f82a5011d030e0f98063030e014e15680528183108426440a386960f22024c51d0ab614b2005c14300161332022c40f00e601240db8045013a06e40ce8061000e0412024c40f00e6054c06180dd036e05fc06481b901ea041419d804880f31094267405387ae0f4c01cc36303110086156825d0629002e0b381c7028602d4295800b033e06da005c1a3016a050c295829d04ca071c20782ef00f2130c05680c1095601340a384ff0016131c02983cb086d002e06081a3016a09cc1448039097201e407284ad098602b40e381430a56103c03981f309fe0e4c07a815502ae054c00484bb0016072c010838106fe071411c82b7080500860e384c309560b3c026829d04ca09cc20084fd038a0aec17681070476008423b8540804310bc22180a3004103060d180b5007212e403c80e5095a130c0e381430a56103c177829d01821094039852b0992054427f83930106131c11c83cb05b207841ff847b06d60ce4242815e8183068c05a8273007212e403c80e50986050c295842500a612b40e3840f00e60a24264815109fe0e5c1c9813d0262131c07a81bb029a05540ab84bb0012072c005808304720b6417f83ff00660ce401a8319069203442ab80db01f603bc060844881070dfc17584fc80f3068c05a80390972071c0a1852b081e0bbc14e8265051215d428084c901aa12ac052804d0106019421b8439079613a424284c70a7203f42b482c9047212b41ff80c5070e131403c84b48107150c0d180b5038e00e425c81430a561404264828901aa12ac0268053010e12b40cc80730aea0634052829d04ca09cc0f980f502aa055c0a980090976071400581cb020e066c27e82c904ee11dc23a842f0886121c05180210106148c2ab823f019e13120cdc365094106360ea81ac81eb103c0d5817081ab13240a1852b081e0bec2ba807300c60b8c01483ff0386052c1b5837706ca04dc2628389048a090c06a84ad0332034415684f30432131c00b80f50af103562b480d5073d00e60d180b5038e072425d818d098601741e781430a56103c1778529009a12ac0dd803905b2066a0c6c05d028614ac14e840f05de11b423f842f00ca063425541b7881a100c15d81d1035b14dc200412386ce048c1cf41ab886203a4064c00701920f1415e8270834713040e38143016a14ac28a84c3084a158426441a1869a034407740b5816a132a0cdc1d50802146c11c40b58232061a024c19d009202d206ac02f02fe))) (q (q (ReplayFast.packedGroup 6 0x12b40558001001e149c262400185560614254817d0972130402e83cf09e212b4055800f098a00241e88173053612fc1668265006a12ac06184bb07c6053c00880a901be058c228845508b613a415a843d088a14e413a804b062e0c74034800d009e081c000842905e20bd41968441039a01dc1be8097031d0046050807100ca086c10e83ad0126036a007c185095200240be84b902e603ac15582a7097e1304132805d004e00d41dd83dd07ea0fc41f984ab097608e40a78257007201c405b808f016a092c127814103fa07fc04880e68013002405580068013132c0b9800705560a9c25f84c1000612f40be84b900820022005c2af000d002625581c10279001e062801b097a143c26480d30012006c25e8143000e038c25484cd0a1e132400581eb0a6a003c27e850d06f213ac21280b100b1003e00d84bd000612fc28780e50991002e004801b097a050c295800701c612a400184bf099a143c264807306ca043a004c01b097a050c295800701c612a400184bf099a143c004800b00fe00c42188129081e0044007823905ca13f42b282870486041c10c806d01fd004615e82b705fa05640098559008605c2005c01b097a050c295800701c612a400184bf07a60f5c266850f099201cc205853503da05a40058011005208e2008c24505ca0964010400b844e089401b822102120a5411c810705ca03fa003c01b097a050c2668009095a143c264834b03e212e4012802f099614ac29084c5003e12ec238814f0392002c00b80070092114c06680d1042610b425a813f071601cc20581ef013e00cc08f812100520b2c20084fd022a070c008822b084a03e2014c42501e9007e00d84bd0286133428784c9005e132c29084c500120f5c0c4852b097212b406f802503e200ec015838b027e1094248802901ea112c00f84b5024a01d40ea85368057102c24d84b5024a01d402a81d506f200aa01dc36b06e201d425a402f803615fa004c363001205ec1ec402b856e08e2014c0bd081d006e287801a804f05cc02e8265082a00d426684ab03ba030c25d83e3029e00e405381f90149006e00d85210989006e1eb8183095a1324062855d097205cc00d84cb004e1334295802309de12d2011c1bf0046075420180ad0471009e06f80510922115c225803f003e12ec25a812507de015c01181d10472106407e401b89920f5c0c184ad018a05cc2ae84b909de12d41b6831906960f340c284a9005612fc00d848509460c9c103802f097606c4264836d019600a40eb840f081a009c06483c302b6064c044803a805f128c1fd83e3029e0ad4131828105920ff420f80e900a500a61fd83bd07ba0fd41f8828109760b24080805307f9006e18c834b01be0f34228848d089200f402880e10036013401484cc805713241eb8183095a03140b9855d097213bc18c834b01be0f340c284a9005e104c04084cd08a21234224803d01c2006c0268029805200ac1fa8045097500be209802f09990206251836d07f6104c266808107ba0fd41f883f307fa12ec11c841f00a603b405d80ef01fd020604082a1053a02fc260402986320d2c06f83cd08a21234224813f01c2006c026838b005600a2017c4b505920b3416880b3095606f40178031017614ea040c34b06da0c6424283270412033c13484a309d213bc0f9804b0852117407d841f07fa02fc260805d04ca020401c814f035d0036254800d08da12fa048c005012102e61b58371080206fc25a40b1816202e205fc0dd01e6044408581de816702cc08180ff01ee02fa05ec0bd03cd03ee1ef83e1046103c60ed840f08220efc1f8807f024e05aa06ac1db09f610441f9810681a7108426540bf81f600ca05ec0bd01f6041202cc0fb01fd00ae02e8059005614bc23480d4809b034c078401b8036013205cc0b9006502ce05980bf0065020e0b7815501050446079840e821f0ffc072c42501c9021615e8084821b0b0c16283c4821703ec05f810482130adc15e8280808b05e40224039879a00e2003c175000d041e1828300820b0c4c2614103861e130a07fc315098502f605e84c2817f02fc26140b18162130a059c0b3098503f616984c281f7097426140f98612130a07bc2fb098503d617b84c281e70be426140ef85c2130a076c255098503a616e84c2817302e426140e585b6130a06ec2a5098502ee05d84c2805b00c40168250818705141f380ae81570ab4261409980d6021c2a680c28127047404c406580ca01ac04940a780e21032051c1830145001e06f851d088e029a002c005000e02aa06dc06b010e0cba06ac21504cd03261988122804f0cc401340938126131a062c4f3098d030e25b84c6818303f426340b7816e131a05ac4a7098d02b6198829e81530cc42b340a58a2e131a051c359098d028629984c68137154c2634095821a131a047c53d098d022e1cd84c6810f0d442634083866203a203fc331073d01ee1a084c680f30cf42634071872a131a035c31f098d01961a784c680bf13d426340218042086202dc1d707ea1032011c1bf0045015e1f781b508050156083818b03720572029c4cb034e12aa026c13b01e500e618c80df007101160a7837b00a9010613280150a8a10e201cc3b908ae058a01ac083002900a61598040804f0fd40ca812308190056026801480430a8c2b2401f82660682005c1c90635) (ReplayFast.packedGroup 4 0x1ec04d808b041e001411c80c70642010408683c5010a12ac15c840f015e07dc0464017839e025425c83cf00ba12fc132800300021324262801709960fa42a780b9095a16141a6801f0976006c23b847f09120a3c14680cf042e11ac18384270a71006e02e842f08ae01a400d401f83ae06d402b801d83aa0aec11c401b829e0f3c02e837b0a3e058c24e843301ae036423f847b00f6109c2178485062e019c03e40118a9a000a006c2a70556000c05481e909820f2c25f800300c60004256800d0716032400884b90b0a017406f80410956006c25d83f503ae06cc0168193081e0b04083401b800213240a7816308a610b419a84c5083e132c1f48586802305f40ed80f108120044083823700fe10c40ec816b008e0182008c1db00620274041816c801b12b426084bf04ca000c000805b09760034262801100060004264817900ba053c01c84ef07ba0f8c25a802309950036001805b097612b41e58063000213241ad83d50a9a05cc25c805d01be053c0b18455088a003420f82ef089e132a009c06f002500660e381d702c2053c25d4017800215ea009c09901b5004625c817d09f6035412380f0801f01ac04380788007000426484bd000612fc00e80068003001c2b180010013002c2544001800212f400184bf0012108c00c400189e2)) (q (ReplayFast.packedGroup 2 0x13340a18007015612f42a6835f022d000e00380ab0aee0006004800701560a6c15582a7097e1304132800d039e004425c800504260a3c23f842f08ae00040518002800312e41e7805d000600042648585002a12ac00c80c1034a070400e850c800b12e40e784bf0006025400b806f00be01ac00780130b0a) (ReplayFast.packedGroup 1 0xc2658007055612fc15384c104ca02ac00084cd05e6002c2548143097a001425c846d08f613a42a084ab038204f408b40058002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1565838 : (runProg 5 (evenMask 217) (s1565838,get4 s1565838 0) p1565838).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h58 h64 h90 h100 h122 h123 h124
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have good : Claims4 f s1565838 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1653,(R (R Z3206 u122 122) u128 128),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z675,(R Z2164 u122 122),Z3733,Z675⟩,⟨Z1054,(R Z2430 u103 103),Z1054,Z1054⟩,⟨(R u124 Z1430 124),Z2794,(R u124 Z1430 124),(R u124 Z1430 124)⟩⟩,⟨⟨(R Z270 u5 5),(R u100 Z1854 100),(R u64 Z3279 64),(R Z270 u5 5)⟩,⟨Z758,Z2236,Z3868,Z758⟩,⟨(R u71 Z1169 71),(R u121 Z2525 121),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1503,(R Z2856 u103 103),Z1503,Z1503⟩⟩,⟨⟨Z386,(R u101 Z1933 101),Z3446,Z386⟩,⟨Z833,(R u101 Z2317 101),(R (R Z4026 u26 26) u90 90),Z833⟩,⟨Z1217,(R Z2644 u123 123),Z1217,Z1217⟩,⟨Z1542,(R u121 Z2942 121),Z1542,Z1542⟩⟩,⟨⟨(R Z541 u67 67),(R Z2061 u103 103),Z3615,(R Z541 u67 67)⟩,⟨Z935,Z2370,Z4158,Z935⟩,⟨Z1364,(R u124 Z2691 124),Z1364,Z1364⟩,⟨Z1590,(R u57 Z3111 57),Z1590,Z1590⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1729,Z3251,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z685,Z2170,Z3783,Z685⟩,⟨Z1098,Z2463,Z1098,Z1098⟩,⟨(R Z1441 u90 90),Z2802,(R Z1441 u90 90),(R Z1441 u90 90)⟩⟩,⟨⟨(R Z295 u69 69),(R u100 Z1865 100),Z3321,(R Z295 u69 69)⟩,⟨Z775,(R u124 Z2261 124),(R (R Z3942 u26 26) u90 90),Z775⟩,⟨(R u71 Z1175 71),(R Z2563 u58 58),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1514,(R Z2906 u128 128),Z1514,Z1514⟩⟩,⟨⟨(R u65 Z431 65),(R u101 Z1938 101),Z3509,(R u65 Z431 65)⟩,⟨(R u65 Z853 65),Z2329,(R (R Z4030 u26 26) u90 90),(R u65 Z853 65)⟩,⟨Z1228,Z2651,Z1228,Z1228⟩,⟨Z1554,(R u57 Z3012 57),Z1554,Z1554⟩⟩,⟨⟨Z571,(R u57 Z2074 57),Z3620,Z571⟩,⟨(R Z966 u67 67),Z2374,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1373,Z2748,Z1373,Z1373⟩,⟨Z1595,(R u121 Z3132 121),Z1595,Z1595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u100 Z1752 100),(R (R Z3262 u123 123) u128 128),(R u65 Z68 65)⟩,⟨Z704,(R Z2217 u123 123),Z3792,Z704⟩,⟨Z1121,(R Z2485 u128 128),Z1121,Z1121⟩,⟨Z1489,Z2813,Z1489,Z1489⟩⟩,⟨⟨(R u71 Z330 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3373,(R u71 Z330 71)⟩,⟨Z788,Z2276,Z3994,Z788⟩,⟨Z1193,Z2594,Z1193,Z1193⟩,⟨Z1528,(R u57 Z2919 57),Z1528,Z1528⟩⟩,⟨⟨(R Z490 u90 90),Z1957,Z3574,(R Z490 u90 90)⟩,⟨Z877,Z2348,Z4072,Z877⟩,⟨(R u57 Z1251 57),(R u124 Z2675 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1566,(R u124 Z3098 124),Z1566,Z1566⟩⟩,⟨⟨Z602,(R Z2112 u97 97),Z3665,Z602⟩,⟨Z994,Z2383,Z994,Z994⟩,⟨(R Z1393 u123 123),Z2766,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z1604,(R u121 Z3142 121),Z1604,Z1604⟩⟩⟩,⟨⟨⟨Z155,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u64 Z3272 64),Z155⟩,⟨(R u71 Z745 71),(R Z2222 u123 123),Z3835,(R u71 Z745 71)⟩,⟨Z1127,(R u57 Z2490 57),Z1127,Z1127⟩,⟨Z1497,Z2843,Z1497,Z1497⟩⟩,⟨⟨(R u71 Z366 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3433,(R u71 Z366 71)⟩,⟨Z799,(R u101 Z2307 101),(R (R Z4017 u26 26) u90 90),Z799⟩,⟨Z1200,Z2618,Z1200,Z1200⟩,⟨Z1535,(R (R u57 Z2929 57) u58 58),Z1535,Z1535⟩⟩,⟨⟨Z499,(R u100 Z2050 100),Z3589,Z499⟩,⟨Z919,Z2365,Z4151,Z919⟩,⟨(R u121 Z1279 121),(R u124 Z2682 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1584,(R u124 (R (R Z3102 u122 122) u123 123) 124),Z1584,Z1584⟩⟩,⟨⟨Z628,(R Z2141 u58 58),Z3716,Z628⟩,⟨Z1025,Z2414,Z1025,Z1025⟩,⟨Z1402,Z2788,Z1402,Z1402⟩,⟨Z1637,(R u121 Z3150 121),Z1637,Z1637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1656 u128 128),(R (R Z3207 u122 122) u128 128),(R u65 Z21 65)⟩,⟨Z678,(R Z2166 u122 122),Z3763,Z678⟩,⟨Z1058,(R Z2434 u103 103),Z1058,Z1058⟩,⟨(R u124 Z1438 124),Z2795,(R u124 Z1438 124),(R u124 Z1438 124)⟩⟩,⟨⟨Z285,(R u100 Z1856 100),(R u64 Z3280 64),Z285⟩,⟨Z769,(R u124 Z2252 124),Z3874,Z769⟩,⟨(R u71 Z1171 71),(R u121 Z2529 121),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1504,Z2882,Z1504,Z1504⟩⟩,⟨⟨(R u65 Z415 65),(R u101 Z1934 101),Z3458,(R u65 Z415 65)⟩,⟨(R u65 Z840 65),(R u101 Z2320 101),(R (R Z4027 u26 26) u90 90),(R u65 Z840 65)⟩,⟨Z1222,(R Z2645 u123 123),Z1222,Z1222⟩,⟨Z1546,(R u121 Z2944 121),Z1546,Z1546⟩⟩,⟨⟨Z546,Z2064,Z3616,Z546⟩,⟨Z948,Z2371,Z4163,Z948⟩,⟨Z1365,(R u124 (R u100 Z2693 100) 124),Z1365,Z1365⟩,⟨Z1591,(R u57 Z3112 57),Z1591,Z1591⟩⟩⟩,⟨⟨⟨Z35,Z1732,(R (R Z3258 u123 123) u128 128),Z35⟩,⟨Z699,Z2192,Z3784,Z699⟩,⟨Z1103,(R Z2482 u128 128),Z1103,Z1103⟩,⟨Z1447,Z2806,Z1447,Z1447⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u100 Z1866 100),Z3322,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z776,(R u124 (R u100 Z2263 100) 124),(R (R Z3962 u26 26) u90 90),Z776⟩,⟨Z1177,(R Z2565 u58 58),Z1177,Z1177⟩,⟨Z1515,(R Z2907 u128 128),Z1515,Z1515⟩⟩,⟨⟨Z444,(R u101 Z1939 101),Z3515,Z444⟩,⟨Z859,Z2336,(R (R Z4032 u26 26) u90 90),Z859⟩,⟨Z1233,Z2654,Z1233,Z1233⟩,⟨Z1555,(R u57 Z3013 57),Z1555,Z1555⟩⟩,⟨⟨Z572,(R u121 Z2093 121),Z3644,Z572⟩,⟨Z970,Z2375,Z970,Z970⟩,⟨(R Z1389 u123 123),Z2753,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z1597,(R u121 Z3136 121),Z1597,Z1597⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1765,(R u64 Z3266 64),(R u65 Z70 65)⟩,⟨(R u7 Z719 7),(R Z2219 u123 123),Z3823,(R u7 Z719 7)⟩,⟨Z1123,(R Z2486 u128 128),Z1123,Z1123⟩,⟨Z1494,Z2834,Z1494,Z1494⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u101 Z1891 101),Z3384,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z794,(R u37 Z2278 37),Z3995,Z794⟩,⟨Z1195,Z2615,Z1195,Z1195⟩,⟨Z1529,(R u57 Z2920 57),Z1529,Z1529⟩⟩,⟨⟨Z493,Z2011,Z3577,Z493⟩,⟨Z880,Z2358,Z4075,Z880⟩,⟨(R u121 Z1274 121),(R u124 Z2678 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1581,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z1581,Z1581⟩⟩,⟨⟨Z605,Z2117,Z3708,Z605⟩,⟨Z995,Z2388,Z995,Z995⟩,⟨Z1394,Z2781,Z1394,Z1394⟩,⟨Z1606,(R u121 Z3143 121),Z1606,Z1606⟩⟩⟩,⟨⟨⟨Z158,(R u100 Z1846 100),(R u64 Z3273 64),Z158⟩,⟨(R u71 Z746 71),Z2223,Z3841,(R u71 Z746 71)⟩,⟨Z1128,(R u57 Z2497 57),Z1128,Z1128⟩,⟨Z1498,Z2850,Z1498,Z1498⟩⟩,⟨⟨(R u71 Z367 71),Z1905,Z3434,(R u71 Z367 71)⟩,⟨Z800,(R u101 Z2310 101),(R (R Z4018 u26 26) u90 90),Z800⟩,⟨Z1201,Z2633,Z1201,Z1201⟩,⟨Z1536,(R u121 Z2939 121),Z1536,Z1536⟩⟩,⟨⟨Z500,Z2053,Z3591,Z500⟩,⟨Z921,Z2367,Z4152,Z921⟩,⟨(R u121 Z1280 121),(R u124 (R u100 Z2687 100) 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1586,(R (R u124 (R Z3104 u122 122) 124) u128 128),Z1586,Z1586⟩⟩,⟨⟨Z631,(R Z2142 u58 58),Z3718,Z631⟩,⟨Z1028,Z2418,Z1028,Z1028⟩,⟨Z1411,Z2790,Z1411,Z1411⟩,⟨Z1638,Z3158,Z1638,Z1638⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1658 u128 128),(R Z3209 u122 122),(R u65 Z22 65)⟩,⟨Z679,(R Z2167 u122 122),Z3776,Z679⟩,⟨(R Z1072 u69 69),Z2435,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u124 Z1439 124),Z2796,(R u124 Z1439 124),(R u124 Z1439 124)⟩⟩,⟨⟨Z287,(R u100 Z1860 100),(R u64 Z3284 64),Z287⟩,⟨Z770,(R u124 Z2255 124),Z3875,Z770⟩,⟨(R u71 Z1172 71),(R u121 Z2532 121),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1509,Z2886,Z1509,Z1509⟩⟩,⟨⟨(R u65 Z424 65),(R u101 Z1936 101),Z3479,(R u65 Z424 65)⟩,⟨(R u65 Z849 65),(R u101 Z2322 101),(R (R Z4028 u26 26) u90 90),(R u65 Z849 65)⟩,⟨Z1223,Z2647,Z1223,Z1223⟩,⟨(R Z1547 u90 90),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z1547 u90 90),(R Z1547 u90 90)⟩⟩,⟨⟨Z569,(R u57 Z2067 57),Z3617,Z569⟩,⟨Z956,Z2372,Z4164,Z956⟩,⟨Z1366,(R u101 Z2729 101),Z1366,Z1366⟩,⟨Z1592,(R u57 Z3123 57),Z1592,Z1592⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u100 Z1749 100),(R (R Z3259 u123 123) u128 128),(R u65 Z63 65)⟩,⟨Z701,Z2193,Z3786,Z701⟩,⟨Z1107,Z2483,Z1107,Z1107⟩,⟨Z1469,Z2810,Z1469,Z1469⟩⟩,⟨⟨(R u71 Z320 71),(R u100 Z1868 100),Z3323,(R u71 Z320 71)⟩,⟨Z777,(R u124 (R u100 Z2266 100) 124),(R (R Z3981 u26 26) u90 90),Z777⟩,⟨Z1182,(R Z2588 u122 122),Z1182,Z1182⟩,⟨Z1516,(R Z2910 u128 128),Z1516,Z1516⟩⟩,⟨⟨Z453,(R u101 Z1940 101),Z3528,Z453⟩,⟨Z864,Z2341,(R (R Z4033 u26 26) u90 90),Z864⟩,⟨Z1235,Z2660,Z1235,Z1235⟩,⟨Z1564,(R u57 Z3014 57),Z1564,Z1564⟩⟩,⟨⟨Z583,(R u121 Z2096 121),Z3645,Z583⟩,⟨Z973,Z2377,Z973,Z973⟩,⟨(R Z1390 u123 123),Z2764,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z1598,(R u121 Z3137 121),Z1598,Z1598⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),(R u64 Z3267 64),(R u65 Z71 65)⟩,⟨(R u71 Z739 71),(R Z2220 u123 123),Z3829,(R u71 Z739 71)⟩,⟨Z1125,(R Z2487 u128 128),Z1125,Z1125⟩,⟨Z1495,Z2837,Z1495,Z1495⟩⟩,⟨⟨Z334,(R u101 Z1892 101),Z3385,Z334⟩,⟨Z795,Z2299,(R (R Z3999 u26 26) u90 90),Z795⟩,⟨Z1196,Z2616,Z1196,Z1196⟩,⟨Z1530,(R u57 Z2922 57),Z1530,Z1530⟩⟩,⟨⟨Z496,(R u100 Z2048 100),Z3578,Z496⟩,⟨Z891,Z2361,Z4078,Z891⟩,⟨(R u121 Z1276 121),(R u100 Z2679 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1582,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z1582,Z1582⟩⟩,⟨⟨Z609,(R Z2138 u58 58),Z3712,Z609⟩,⟨Z996,Z2389,Z996,Z996⟩,⟨Z1399,Z2783,Z1399,Z1399⟩,⟨Z1627,(R u121 Z3144 121),Z1627,Z1627⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),(R u100 Z1849 100),(R u64 Z3274 64),(R u100 Z185 100)⟩,⟨(R u71 Z749 71),Z2227,Z3854,(R u71 Z749 71)⟩,⟨(R u71 Z1161 71),(R u57 Z2503 57),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1499,(R Z2853 u103 103),Z1499,Z1499⟩⟩,⟨⟨(R u71 Z368 71),(R u37 Z1910 37),Z3437,(R u71 Z368 71)⟩,⟨Z802,(R u101 Z2313 101),(R (R Z4019 u26 26) u90 90),Z802⟩,⟨Z1210,(R Z2641 u123 123),Z1210,Z1210⟩,⟨Z1540,(R u121 Z2940 121),Z1540,Z1540⟩⟩,⟨⟨Z503,(R u100 Z2055 100),Z3601,Z503⟩,⟨Z922,Z2368,Z4153,Z922⟩,⟨Z1362,(R u124 Z2688 124),Z1362,Z1362⟩,⟨Z1588,Z3105,Z1588,Z1588⟩⟩,⟨⟨Z635,Z2148,Z3722,Z635⟩,⟨Z1038,Z2420,Z1038,Z1038⟩,⟨(R u124 Z1427 124),Z2792,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z1643,(R Z3183 u58 58),Z1643,Z1643⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1712,(R (R Z3210 u122 122) u128 128),(R u65 Z31 65)⟩,⟨Z682,(R Z2169 u122 122),Z3780,Z682⟩,⟨Z1076,(R u64 Z2438 64),Z1076,Z1076⟩,⟨(R u124 Z1440 124),Z2799,(R u124 Z1440 124),(R u124 Z1440 124)⟩⟩,⟨⟨Z293,(R u100 Z1863 100),Z3319,Z293⟩,⟨Z771,(R u124 (R u100 Z2257 100) 124),Z3881,Z771⟩,⟨(R u71 Z1174 71),(R Z2562 u58 58),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1510,Z2888,Z1510,Z1510⟩⟩,⟨⟨(R u65 Z427 65),(R u101 Z1937 101),Z3508,(R u65 Z427 65)⟩,⟨(R u65 Z851 65),Z2325,(R (R Z4029 u26 26) u90 90),(R u65 Z851 65)⟩,⟨Z1224,Z2648,Z1224,Z1224⟩,⟨Z1553,(R u57 Z3010 57),Z1553,Z1553⟩⟩,⟨⟨Z570,(R u57 Z2070 57),Z3619,Z570⟩,⟨(R Z964 u67 67),Z2373,(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1372,(R u101 Z2742 101),Z1372,Z1372⟩,⟨Z1594,(R u57 Z3124 57),Z1594,Z1594⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u100 Z1750 100),(R (R Z3260 u123 123) u128 128),(R u65 Z64 65)⟩,⟨Z702,Z2194,Z3789,Z702⟩,⟨Z1109,(R Z2484 u128 128),Z1109,Z1109⟩,⟨Z1470,Z2811,Z1470,Z1470⟩⟩,⟨⟨(R u71 Z321 71),(R u100 Z1870 100),Z3339,(R u71 Z321 71)⟩,⟨Z787,(R u124 (R u100 Z2269 100) 124),Z3993,Z787⟩,⟨Z1184,(R Z2591 u122 122),Z1184,Z1184⟩,⟨(R Z1521 u26 26),(R Z2911 u128 128),(R Z1521 u26 26),(R Z1521 u26 26)⟩⟩,⟨⟨Z455,(R u101 Z1941 101),Z3572,Z455⟩,⟨Z868,Z2342,Z4046,Z868⟩,⟨(R u57 Z1248 57),Z2674,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1565,(R u57 Z3015 57),Z1565,Z1565⟩⟩,⟨⟨Z586,(R u121 Z2102 121),Z3663,Z586⟩,⟨Z992,Z2382,Z992,Z992⟩,⟨(R Z1392 u123 123),Z2765,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z1600,(R u121 Z3138 121),Z1600,Z1600⟩⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),(R u64 Z3268 64),Z141⟩,⟨(R u71 Z742 71),(R Z2221 u123 123),Z3830,(R u71 Z742 71)⟩,⟨Z1126,Z2488,Z1126,Z1126⟩,⟨Z1496,Z2841,Z1496,Z1496⟩⟩,⟨⟨(R u71 Z365 71),(R u101 Z1901 101),Z3432,(R u71 Z365 71)⟩,⟨Z798,(R u101 Z2304 101),Z4001,Z798⟩,⟨Z1197,Z2617,Z1197,Z1197⟩,⟨Z1534,(R u57 Z2926 57),Z1534,Z1534⟩⟩,⟨⟨Z497,(R u100 Z2049 100),Z3579,Z497⟩,⟨Z917,Z2362,Z4149,Z917⟩,⟨(R u121 Z1277 121),(R u124 (R u100 Z2681 100) 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1583,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z1583,Z1583⟩⟩,⟨⟨(R Z621 u5 5),(R Z2140 u58 58),Z3715,(R Z621 u5 5)⟩,⟨Z1001,Z2411,Z1001,Z1001⟩,⟨Z1400,Z2784,Z1400,Z1400⟩,⟨Z1633,(R u121 Z3149 121),Z1633,Z1633⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),(R u100 Z1850 100),(R u64 Z3278 64),(R Z188 u67 67)⟩,⟨(R u71 Z751 71),Z2230,Z3861,(R u71 Z751 71)⟩,⟨(R u71 Z1163 71),(R u121 Z2516 121),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1500,(R Z2855 u103 103),Z1500,Z1500⟩⟩,⟨⟨(R u71 Z370 71),(R u37 Z1915 37),Z3439,(R u71 Z370 71)⟩,⟨Z804,(R u101 Z2316 101),(R (R Z4025 u26 26) u90 90),Z804⟩,⟨Z1212,(R Z2642 u123 123),Z1212,Z1212⟩,⟨Z1541,(R u121 Z2941 121),Z1541,Z1541⟩⟩,⟨⟨(R Z540 u67 67),(R u100 Z2056 100),Z3614,(R Z540 u67 67)⟩,⟨Z926,Z2369,Z4154,Z926⟩,⟨Z1363,(R u124 (R u100 Z2690 100) 124),Z1363,Z1363⟩,⟨Z1589,(R u57 Z3110 57),Z1589,Z1589⟩⟩,⟨⟨(R Z647 u69 69),Z2152,Z3724,(R Z647 u69 69)⟩,⟨Z1051,Z2424,Z1051,Z1051⟩,⟨(R u124 Z1429 124),Z2793,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z1649,(R (R Z3205 u122 122) u128 128),Z1649,Z1649⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1565838 ok1565838)
