import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2076739 : Store4 := (node (node (node (node (node (lf 155653) (lf 12617949332) (lf 139103053766869) (lf 3424537)) (node (lf 46731190509587) (lf 69823350956091) (lf 8121032745) (lf 3342667)) (node (lf 990895282651824268) (lf 128107668906181) (lf 132507057660081) (lf 3473789)) (node (lf 11068532859376786243596) (lf 990910679573102740) (lf 140754603065566) (lf 116560312827956))) (node (node (lf 40134926082057) (lf 16711622825) (lf 9298167940976408625308) (lf 3408169)) (node (lf 98966516727957) (lf 140200686117023) (lf 1941613) (lf 3244381)) (node (lf 4362330141) (lf 7315496973) (lf 8121147479) (lf 123155503644696)) (node (lf 7449600047) (lf 123709622509721) (lf 141304224751841) (lf 109964048269376))) (node (node (lf 112161729937549) (lf 11585104751532957843482) (lf 140202833862815) (lf 3522869)) (node (lf 1677910025) (lf 869299194305118384) (lf 138554371571884) (lf 3506535)) (node (lf 10625756967207314882576) (lf 62127843385361) (lf 8523849851) (lf 131951865233436)) (node (lf 62126769446929) (lf 9150562459341049888920) (lf 3195139) (lf 139651399532616))) (node (node (lf 11879456905) (lf 139100906021021) (lf 1153045214564942040) (lf 3293509)) (node (lf 32437539397651) (lf 179226167279687) (lf 62129856946281) (lf 3506547)) (node (lf 101166882300040) (lf 5704933395) (lf 141304224653501) (lf 139649252048936)) (node (lf 132503030800529) (lf 68725718605853) (lf 3244301) (lf 136354475212896)))) (node (node (node (lf 2483101701) (lf 12752191638) (lf 139103322218709) (lf 3244315)) (node (lf 29138736029701) (lf 69823216705567) (lf 62129453998121) (lf 3342673)) (node (lf 778271) (lf 8560262142083443769480) (lf 9445818464107209818288) (lf 3383707)) (node (lf 1062952877965025420) (lf 12618104419007622332438) (lf 140203706269886) (lf 131953475846196))) (node (node (lf 110511187435657) (lf 101716973658265) (lf 69825498701911) (lf 3195179)) (node (lf 1237015) (lf 140200551866543) (lf 68727060930637) (lf 3277151)) (node (lf 6510092319) (lf 14832738501) (lf 2039929) (lf 138548666662936)) (node (lf 35737416622125) (lf 123709622493385) (lf 141304224555201) (lf 1572928))) (node (node (lf 1302673) (lf 104466222637210) (lf 1144037465621479582) (lf 3211583)) (node (lf 119307280507029) (lf 1153027620096901296) (lf 62129856929839) (lf 3309933)) (node (lf 29140078338053) (lf 12396716473473078755344) (lf 8523833451) (lf 94569274638376)) (node (lf 132503030849709) (lf 6376087579) (lf 3285391) (lf 131955623329876))) (node (node (lf 1812111379) (lf 106115557073053) (lf 7449944135) (lf 3342663)) (node (lf 10404368998033204142098) (lf 1646665) (lf 62129722695729) (lf 3408249)) (node (lf 32438747504683) (lf 51132995625029) (lf 1153060608667254972) (lf 109962706092076)) (node (lf 3959840787) (lf 68725987057741) (lf 3260687) (lf 2031736)))) (node (node (node (lf 2483200005) (lf 12953526453) (lf 139103322218653) (lf 3211553)) (node (lf 46731190509573) (lf 12953575611) (lf 132506789159081) (lf 3539285)) (node (lf 4228112407) (lf 5436448837) (lf 974931) (lf 3506559)) (node (lf 3288719403) (lf 122060287959190) (lf 141304359002305) (lf 109963645616186))) (node (node (lf 109962438246537) (lf 136902151184553) (lf 69825364418591) (lf 3522861)) (node (lf 1252017190694215698) (lf 1581121) (lf 13429788193594314408012) (lf 3408225)) (node (lf 6509797393) (lf 14832738445) (lf 206716307161192) (lf 98966515908636)) (node (lf 35737416605737) (lf 119311307448473) (lf 141303419248833) (lf 139650862661696))) (node (node (lf 1187857) (lf 106115557187757) (lf 6510338141) (lf 3375425)) (node (lf 828746454143238280) (lf 1459208065542299652) (lf 8523735147) (lf 3408241)) (node (lf 161631296618535) (lf 132505178579089) (lf 8255135803) (lf 109962437656616)) (node (lf 106114751766697) (lf 14967070875) (lf 3449251) (lf 123159664394326))) (node (node (lf 3422740499) (lf 139100905971885) (lf 1612353544764571686) (lf 3457353)) (node (lf 119859250970779) (lf 12101532526851584983048) (lf 13577312605488242360368) (lf 3506553)) (node (lf 1342130966965370923) (lf 1531270608053633044) (lf 69826438225983) (lf 1409068)) (node (lf 169328347856916) (lf 51132995575837) (lf 3522835) (lf 138554572243056)))) (node (node (node (lf 22541666164741) (lf 12953526441) (lf 139103053652125) (lf 3227941)) (node (lf 99516339658901) (lf 12953575599) (lf 7449976939) (lf 3490135)) (node (lf 14966579355) (lf 7315497029) (lf 679987) (lf 94568200896536)) (node (lf 4228243499) (lf 136903762043093) (lf 141304358904033) (lf 1523770))) (node (node (lf 9887797112474236461060) (lf 1531963) (lf 123710025195735) (lf 3391797)) (node (lf 14429708439) (lf 141300197744829) (lf 132507057627309) (lf 3359079)) (node (lf 6510092313) (lf 62127843418185) (lf 140754200232120) (lf 116558702215196)) (node (lf 62126769446957) (lf 136904298930329) (lf 9482770506746634698944) (lf 1638472))) (node (node (lf 663569) (lf 103916399665309) (lf 123710025212121) (lf 3522881)) (node (lf 972878684850667656) (lf 14228717765) (lf 140203907735727) (lf 3539313)) (node (lf 10920940892388331929636) (lf 132506252353681) (lf 208915598884956) (lf 1376296)) (node (lf 132504104607917) (lf 68725987057755) (lf 3211529) (lf 138552827412566))) (node (node (lf 15944596496403) (lf 9298010295745849426076) (lf 8121098345) (lf 3195211)) (node (lf 6241361941) (lf 114912455614601) (lf 132507192074417) (lf 3375485)) (node (lf 59926403964965) (lf 990910679573102740) (lf 14093884496544365527102) (lf 139649520484396)) (node (lf 103366442524820) (lf 105181121531399715726917660) (lf 3227927) (lf 139654889193596))))) (node (node (node (node (lf 17314234372) (lf 12819308695) (lf 121510733455517) (lf 3490073)) (node (lf 46732801122323) (lf 69823350956079) (lf 7047028777) (lf 3440973)) (node (lf 253979) (lf 128106595131529) (lf 141303419314353) (lf 3506557)) (node (lf 130304812884109) (lf 1761367) (lf 140754603065534) (lf 117659824472116))) (node (node (lf 9740061028098951421956) (lf 16711622809) (lf 1826911) (lf 3424553)) (node (lf 116558702772373) (lf 12819325103) (lf 68727060930667) (lf 3277149)) (node (lf 6509813789) (lf 100344827939109294114897932) (lf 1040503) (lf 1245208)) (node (lf 12819243183) (lf 136903762043081) (lf 141304224751809) (lf 116561118134336))) (node (node (lf 253969) (lf 11585104749883086422042) (lf 140202699612375) (lf 3359035)) (node (lf 1261021641035644936) (lf 1153027620231151800) (lf 1957999) (lf 3359083)) (node (lf 29140078370853) (lf 62128917192721) (lf 8389615723) (lf 136349911810076)) (node (lf 91882494582086001678942224) (lf 6376104027) (lf 3227907) (lf 117661971955796))) (node (node (lf 14027202705) (lf 106115557138605) (lf 1153045214564942032) (lf 3342661)) (node (lf 50031738724379) (lf 14362935495) (lf 62129856946257) (lf 3539315)) (node (lf 127555698294953) (lf 6107619411) (lf 140754468831452) (lf 98967589650476)) (node (lf 132504104607889) (lf 53332555767885) (lf 3162383) (lf 138553498501216)))) (node (node (node (lf 4630585349) (lf 1507478) (lf 123709890928797) (lf 3277083)) (node (lf 46730922074117) (lf 11732417495893935505438) (lf 66527500509225) (lf 3391829)) (node (lf 2080595991) (lf 181426532859980) (lf 9445818464106941382832) (lf 3408255)) (node (lf 129754989961356) (lf 12618104422856248573974) (lf 141304359002361) (lf 136351522422836))) (node (node (lf 110512261177481) (lf 136901614280873) (lf 53332690001951) (lf 3309867)) (node (lf 17044108140563) (lf 140200551866527) (lf 68727060930605) (lf 3318163)) (node (lf 4362313753) (lf 15906480325) (lf 206716307161192) (lf 139648178307096)) (node (lf 35737416622121) (lf 136904298930389) (lf 141303956250849) (lf 131954281152576))) (node (node (lf 1433745) (lf 12617998490) (lf 1144037465621446814) (lf 3277119)) (node (lf 119307280507017) (lf 1613893) (lf 8523751535) (lf 3244399)) (node (lf 1315075283132653572) (lf 123709085556937) (lf 8523833435) (lf 98967321215016)) (node (lf 106114751783081) (lf 104576584825608357357961242) (lf 3293443) (lf 136353669906516))) (node (node (lf 3422724115) (lf 139101174472877) (lf 7449665575) (lf 3375433)) (node (lf 102815008792731) (lf 44535120453701) (lf 13577312605488510992464) (lf 3424633)) (node (lf 58827831877675) (lf 51132995624981) (lf 139104060407996) (lf 116559775957036)) (node (lf 1378133375302656018) (lf 53332555702301) (lf 3293455) (lf 2064508)))) (node (node (node (lf 4630683653) (lf 12416622761) (lf 139103053717709) (lf 3277089)) (node (lf 46732801187861) (lf 106115691405487) (lf 136904835670185) (lf 3359063)) (node (lf 6375858207) (lf 6241787981) (lf 974899) (lf 3539327)) (node (lf 3288719399) (lf 118761685827734) (lf 141304358969585) (lf 116560715481146))) (node (node (lf 24740957921293) (lf 136902151184537) (lf 12913153249393756520478) (lf 3178801)) (node (lf 1252047977422446610) (lf 4362592305) (lf 13429734148749316948012) (lf 3440993)) (node (lf 6510092317) (lf 8707854109071898083468) (lf 25233924200) (lf 102265050841116)) (node (lf 26941055115281) (lf 136903762026649) (lf 9482770506747171700960) (lf 116561655005256))) (node (node (lf 1140957193) (lf 106115557187741) (lf 6510338129) (lf 3408193)) (node (lf 972861642219094152) (lf 1459212463857246212) (lf 69826438324271) (lf 3441009)) (node (lf 1384489) (lf 132506252353737) (lf 2072701) (lf 116559507521576)) (node (lf 97318390276241) (lf 122060556427418) (lf 3482023) (lf 1753174))) (node (node (lf 3422773267) (lf 139100905971869) (lf 13208400242012188098598) (lf 3490121)) (node (lf 1286173) (lf 12101532530700077023240) (lf 13577312604388730732592) (lf 3539321)) (node (lf 1417261) (lf 12544200348022960848916) (lf 14093884496544902529118) (lf 131952938975276)) (node (lf 1387137825643986964) (lf 68725718556701) (lf 3178773) (lf 139654083887216)))) (node (node (node (lf 40134925950981) (lf 12953526425) (lf 9298167940976811344076) (lf 3309861)) (node (lf 117108525703317) (lf 12953575583) (lf 7315742763) (lf 3539287)) (node (lf 12819095703) (lf 5167947789) (lf 1666398940255895602) (lf 98966247473176)) (node (lf 7449468971) (lf 119311441764505) (lf 141304358904001) (lf 131953878499386))) (node (node (lf 95118293082253) (lf 67624193450027) (lf 140202833862875) (lf 3424565)) (node (lf 117658348617879) (lf 106115691389105) (lf 139104127393965) (lf 3408231)) (node (lf 6510092305) (lf 62128917192781) (lf 136904768684216) (lf 117658213859356)) (node (lf 35737416572945) (lf 136903761928345) (lf 9482770504547611443392) (lf 131954818023496))) (node (node (lf 9731940489) (lf 139100906021045) (lf 141302345490653) (lf 3547567)) (node (lf 972878684850651272) (lf 14228750533) (lf 16108085422) (lf 3359091)) (node (lf 10920940888539839889416) (lf 1080978823225868432) (lf 1711436586065690716) (lf 131952670539816)) (node (lf 132503030833297) (lf 53332555816989) (lf 3227913) (lf 139652339056726))) (node (node (lf 29138736029715) (lf 1564735) (lf 7584161865) (lf 3244363)) (node (lf 990878240020267148) (lf 119310502125705) (lf 141303419347177) (lf 3391869)) (node (lf 11068262641749675245580) (lf 120960776315028) (lf 14093884494345342271550) (lf 102266661453876)) (node (lf 12617973941) (lf 123709890978005) (lf 3277079) (lf 12617973941))))) (node (node (node (node (lf 872488965) (lf 12752191638) (lf 139103053766813) (lf 3522841)) (node (lf 29139004497941) (lf 69823350956063) (lf 66528037642313) (lf 3178833)) (node (lf 253975) (lf 7969930299079227113608) (lf 132506789224625) (lf 3539325)) (node (lf 103365905588364) (lf 12618104422856248672326) (lf 140754602934462) (lf 123157382692916))) (node (node (lf 9740205143287027277828) (lf 106115288703129) (lf 53332690034775) (lf 3457321)) (node (lf 116560313385109) (lf 12819325087) (lf 62129722712109) (lf 3211615)) (node (lf 4362330137) (lf 14027432133) (lf 8523800663) (lf 131951596797976)) (node (lf 16040583343) (lf 119311441666201) (lf 141304224686305) (lf 117660629778496))) (node (node (lf 385041) (lf 12752224443) (lf 140202699579551) (lf 3391803)) (node (lf 84122774184073) (lf 1153027620231151792) (lf 7584211051) (lf 3457387)) (node (lf 24741763391493) (lf 12396644407632368042000) (lf 8389615707) (lf 138548935098396)) (node (lf 97318524526761) (lf 6241869907) (lf 3252619) (lf 123159530176596))) (node (node (lf 936845489248239752) (lf 106115557138589) (lf 1153045214564909264) (lf 3211591)) (node (lf 50031738707987) (lf 1638599) (lf 62129856946225) (lf 3252619)) (node (lf 1044936280432255112) (lf 5839151123) (lf 140754468831420) (lf 102266124582956)) (node (lf 3959857203) (lf 68725987057749) (lf 3211535) (lf 139653010145376)))) (node (node (node (lf 2483134469) (lf 12752191638) (lf 139103322218701) (lf 3326235)) (node (lf 46732801155093) (lf 11732696719620923834398) (lf 136905372803273) (lf 3424597)) (node (lf 4228112411) (lf 1794253) (lf 9445818463007429755056) (lf 3441023)) (node (lf 1062952877965025420) (lf 122610110881943) (lf 141304359002353) (lf 138550545711156))) (node (node (lf 110512261243017) (lf 136901614280857) (lf 69825498701855) (lf 3440941)) (node (lf 47830433718291) (lf 17114325167) (lf 62129722466349) (lf 3342687)) (node (lf 6509797401) (lf 13758931085) (lf 206716307161192) (lf 92369446043676)) (node (lf 62125695688745) (lf 123709622493337) (lf 141303956250817) (lf 136352327729216))) (node (node (lf 1433759) (lf 12752216218) (lf 1144036915530088606) (lf 3309887)) (node (lf 119309428007063) (lf 46734412161093) (lf 7584210991) (lf 3285391)) (node (lf 1315079681447600132) (lf 132506252353741) (lf 8523833403) (lf 102265856147496)) (node (lf 132503030849705) (lf 14967087323) (lf 3326211) (lf 138552693194836))) (node (node (lf 5570207763) (lf 139101174472861) (lf 1612353545167503430) (lf 3408201)) (node (lf 120409073885339) (lf 57729259986953) (lf 13577312605488510992432) (lf 3449251)) (node (lf 1342104577880981547) (lf 1531274456545771588) (lf 2089087) (lf 117659287601196)) (node (lf 1482805) (lf 68725987057693) (lf 3326223) (lf 2080894)))) (node (node (node (lf 4630814725) (lf 12416622745) (lf 121510330736797) (lf 3326241)) (node (lf 46732801122309) (lf 106115691405471) (lf 131957033337000) (lf 3408215)) (node (lf 10671579287) (lf 7315529805) (lf 1007699) (lf 85772107743256)) (node (lf 4228259887) (lf 122060220711062) (lf 141304358969569) (lf 117660227125306))) (node (node (lf 24740957888517) (lf 136901614182553) (lf 12913288357932669026334) (lf 3195187)) (node (lf 10671562903) (lf 175926223028272) (lf 139104396091597) (lf 3490145)) (node (lf 4362280977) (lf 1712209) (lf 140754200363224) (lf 105563585773596)) (node (lf 62125695672361) (lf 136904298930377) (lf 9482770506747171700928) (lf 117661166649416))) (node (node (lf 139273) (lf 139101174472891) (lf 6510321745) (lf 3440961)) (node (lf 972878684850667668) (lf 117111747322053) (lf 8523735087) (lf 3457393)) (node (lf 26940786663461) (lf 123709085524113) (lf 1711436586065690716) (lf 117659019165736)) (node (lf 132503030833321) (lf 1810525) (lf 3514795) (lf 131955757547606))) (node (node (lf 82814444134824463330082835) (lf 139100905906333) (lf 1612353545167224870) (lf 3539273)) (node (lf 1946378261) (lf 12101532530700077006856) (lf 132507192107241) (lf 3187075)) (node (lf 26941055131685) (lf 1531274456545656852) (lf 14093884496544902529086) (lf 136350985551916)) (node (lf 1387137825643986964) (lf 68725718491165) (lf 3227925) (lf 138555109113976)))) (node (node (node (lf 22541666230281) (lf 16711688377) (lf 9298167940976811344028) (lf 3211559)) (node (lf 117110136316053) (lf 17114341567) (lf 7449960491) (lf 3359067)) (node (lf 14966579351) (lf 7315628109) (lf 8523817079) (lf 102264782405656)) (node (lf 4228243495) (lf 123709622509769) (lf 141304358772929) (lf 138550948364346))) (node (node (lf 112710479126669) (lf 11585104751532957909034) (lf 123710025195679) (lf 3473717)) (node (lf 1253401) (lf 141300197744817) (lf 138554573168844) (lf 3424615)) (node (lf 10625612833327407104016) (lf 62128917192777) (lf 1153058409375531192) (lf 123155772080156)) (node (lf 62126769446953) (lf 9150593986187843240136) (lf 3162371) (lf 136352864600136))) (node (node (lf 11879456909) (lf 103916399599773) (lf 9445746397716005191888) (lf 3178821)) (node (lf 1269787) (lf 1630279) (lf 17047609518) (lf 3424627)) (node (lf 10920940892388331929608) (lf 5839167571) (lf 208915598770268) (lf 136350717116456)) (node (lf 106114751733905) (lf 68725718605909) (lf 3178765) (lf 1835104))) (node (node (lf 46730922074131) (lf 35738356244527) (lf 7584161833) (lf 3260747)) (node (lf 990895282651873428) (lf 128106595147913) (lf 132507057856721) (lf 3416479)) (node (lf 11068532859376786292772) (lf 118761551593620) (lf 141304358756543) (lf 105565196386356)) (node (lf 103366442524820) (lf 139103322218715) (lf 3326231) (lf 103366442524820))))) (node (node (node (node (lf 1409359877) (lf 1556664) (lf 123709890928845) (lf 3195163)) (node (lf 46731190542357) (lf 69823216705583) (lf 66528037642281) (lf 3244369)) (node (lf 516127) (lf 8560262138234951729288) (lf 8892402629997261095088) (lf 3359103)) (node (lf 129754989985965) (lf 12618104422856248672278) (lf 1153061708313116862) (lf 1474612))) (node (node (lf 92919001391241) (lf 136902151184565) (lf 69825498701915) (lf 3522857)) (node (lf 116560313417877) (lf 17114325179) (lf 68726792478765) (lf 3244383)) (node (lf 6509813785) (lf 14027432077) (lf 974935) (lf 136349643374616)) (node (lf 1450033) (lf 136903762043033) (lf 141304224686273) (lf 123158187999296))) (node (node (lf 148437157003280) (lf 104466222637210) (lf 1008928926708973726) (lf 3522875)) (node (lf 101715094462613) (lf 1153027620231119024) (lf 69826572574827) (lf 3195245)) (node (lf 29139809902597) (lf 12396716465226405969936) (lf 8389615675) (lf 139648446742556)) (node (lf 106114751783085) (lf 6241869851) (lf 3260675) (lf 1736788))) (node (node (lf 1543675923) (lf 139101174472885) (lf 1153045214430691536) (lf 3260743)) (node (lf 10404224882845128286226) (lf 1753287) (lf 62129856913457) (lf 3375481)) (node (lf 1044936280432255112) (lf 1744981) (lf 140754468700348) (lf 105564659515436)) (node (lf 3557187603) (lf 53332555767837) (lf 3244303) (lf 1966192)))) (node (node (node (lf 4630618117) (lf 1556630) (lf 123709890863261) (lf 3178785)) (node (lf 29139004465157) (lf 11732696719070832476190) (lf 136905372803241) (lf 3490133)) (node (lf 6375596059) (lf 1786060) (lf 1007735) (lf 3473791)) (node (lf 1433647) (lf 122060287959238) (lf 141304359002337) (lf 139650057355316))) (node (node (lf 92369178460297) (lf 106115288604825) (lf 69825364451415) (lf 3457325)) (node (lf 47830836387863) (lf 17114325151) (lf 68726792233005) (lf 3375457)) (node (lf 4362313745) (lf 15906611405) (lf 25233924214) (lf 94568469331996)) (node (lf 62126769446959) (lf 136903762026697) (lf 141303956119745) (lf 138551351017536))) (node (node (lf 11678236816) (lf 106115557187765) (lf 1843297) (lf 3350935)) (node (lf 119309428007061) (lf 46734143692805) (lf 69826572574767) (lf 3375473)) (node (lf 3154452519) (lf 123709085556881) (lf 8255266875) (lf 105564391079976)) (node (lf 132504104607919) (lf 14832853147) (lf 3350935) (lf 139652204838996))) (node (node (lf 1812127763) (lf 103915996946589) (lf 1612353545167503398) (lf 3424585)) (node (lf 119857371906203) (lf 12101532530700077023300) (lf 13577312605488510795824) (lf 3473785)) (node (lf 1342130966160048171) (lf 1531274456545771540) (lf 69827243663455) (lf 123156845821996)) (node (lf 169328347856932) (lf 68725718556749) (lf 3490067) (lf 136355548954736)))) (node (node (node (lf 1122313) (lf 16711622837) (lf 139103053717661) (lf 3178789)) (node (lf 83418980732527781374738436) (lf 140200686117051) (lf 136355079848104) (lf 3424599)) (node (lf 12819095707) (lf 6241755205) (lf 1007667) (lf 92369177608216)) (node (lf 7449485359) (lf 123709622509781) (lf 141304358969537) (lf 123157785346106))) (node (node (lf 42334217805837) (lf 9150449853405299277976) (lf 12913288357382577635358) (lf 3375413)) (node (lf 14429659287) (lf 106115691421873) (lf 139104396091565) (lf 3514795)) (node (lf 6509764625) (lf 53331750395977) (lf 140754200363192) (lf 109961632350236)) (node (lf 35737416605713) (lf 123709622395033) (lf 9482770506747171569856) (lf 123158724870216))) (node (node (lf 401425) (lf 103916399665325) (lf 1585320401457348688) (lf 3473729)) (node (lf 7969822186296669536392) (lf 13691846853) (lf 13503584177088541573166) (lf 3482023)) (node (lf 10920688686960707141640) (lf 132505178546321) (lf 208915598884972) (lf 123156577386536)) (node (lf 106114751766673) (lf 53332555817045) (lf 3547567) (lf 136353804124246))) (node (node (lf 1220629) (lf 9298023808194401632412) (lf 1908841) (lf 3162443)) (node (lf 51129237069845) (lf 110514274869385) (lf 132507192107185) (lf 3219847)) (node (lf 59926672416811) (lf 120960776315076) (lf 14093884496544902398014) (lf 138550008840236)) (node (lf 169328347742228) (lf 105180088500219139439820828) (lf 3211543) (lf 139654620758136)))) (node (node (node (lf 40134926016521) (lf 12416524441) (lf 9298154428528259072156) (lf 3227943)) (node (lf 117110136348821) (lf 140200686117039) (lf 13355992209000642732074) (lf 3178845)) (node (lf 14966841503) (lf 6241755149) (lf 991351) (lf 116558433779736)) (node (lf 7449468967) (lf 136904298930391) (lf 141304224751857) (lf 139650460008506))) (node (node (lf 112711552966797) (lf 11585104751532957909018) (lf 140202833862871) (lf 3506485)) (node (lf 1677910037) (lf 141300197695665) (lf 131957301805228) (lf 3457383)) (node (lf 10625756948515482959888) (lf 53331750363153) (lf 1153058409375531192) (lf 1277980)) (node (lf 62125695639569) (lf 8265118743802991411352) (lf 3187075) (lf 138551887888456))) (node (node (lf 14026940557) (lf 139100906021037) (lf 1013431976714764496) (lf 3227973)) (node (lf 32437673631771) (lf 5839069255) (lf 1974385) (lf 3473779)) (node (lf 10920940892388331913224) (lf 6107603027) (lf 141304224653533) (lf 138549740404776)) (node (lf 132504104607913) (lf 51133398294557) (lf 3195149) (lf 131956428636256))) (node (node (lf 29139004465171) (lf 35738356244511) (lf 8121032777) (lf 3293515)) (node (lf 990895282651873420) (lf 114912455598217) (lf 141303419347121) (lf 3441021)) (node (lf 11068532859376786292748) (lf 120960574849172) (lf 140203773386943) (lf 109963242962996)) (node (lf 12349513876) (lf 123709890977949) (lf 3408153) (lf 12349513876))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f9a3fdc1b90569 0x106418747fd88f2 0x13642c147ff880a 0x200e13482c49003) (w 0x18ca402c2d90665 0x18e2319c5e30dea 0x202637488078dfa 0x1bec405c6fd0dd1)) (q (w 0x155c407c52d101b 0xd640f0850a9023 0x20562a385569027 0x19ea40bc5d10c75) (w 0xc18585c30dca 0x206e03b82009033 0x20761fe840d061d 0xc3a40fc6fd0d15))) (q (q (w 0x1962410c4010826 0x7940f746598bae 0x170e2e285c29047 0x1bdc2f245c58006) (w 0x209600180470b82 0x209e37586ed0ca9 0x7fa414c48f0a6d 0x1c2435c482b842a)) (q (w 0x20be1158536905b 0x7fa418c2170a6d 0x20d610a8833813a 0x14e241bc35908c5) (w 0x20ee11188398766 0x194c41ec6fd0df5 0x21060f281f0907f 0x1a3a417c48f105d)))) (q (q (q (w 0x205c37f45d58baa 0x7942ad81f11087 0x211e03b81fc908b 0x190429885d70de5) (w 0x212e0ec82c49093 0x17b2426c14303dd 0x19a42f6c0470b9e 0x214604f8200909f)) (q (w 0x146a429c0eb048d 0xfcc2ac48558db6 0x21662ea863e90af 0x156436d87090df1) (w 0x175c32046db8a36 0x21761ff830e90b7 0x1c24328485f881e 0x218e376869690c3))) (q (q (w 0x15aa432c3870e1a 0x1ae42374867882e 0x21ae37686ea90d3 0x81a436c0a90411) (w 0x1bb4386486f84f6 0x2a410548718d7a 0x21d6384870690e7 0x1af243bc0dd047d)) (q (w 0x218438346bd8dda 0x1b3a43cc57510c3 0x20f4368487b90ea 0x1bec37e86b090fb) (w 0x22061d9853a90ff 0x159a35ac6b70d69 0x102c1bd4883882e 0x82c08d80ba910b))))) (q (q (q (q (w 0x85c0ff4887840e 0x179437b86789113 0x14e2445c0470616 0x21d4357488d8732) (w 0x85c29c488f8ae6 0x21e643c82b49123 0x1fb43e9843f0b01 0xe943eb48938fba)) (q (w 0x163c3d348958776 0x226623c852c912f 0x226e1dd83b10f95 0x227611a82290f15) (w 0x14fa44fc3530611 0x207c374453f8776 0x228e13181fa9143 0x194a452c6f70c51))) (q (q (w 0x1bb431648a7900e 0x1bdc303462d8c76 0xdc2454c5f70c0f 0x174435948ab86ba) (w 0xc1c19282da8ba3 0x12dc2b242db8612 0xc96249853a860f 0x14ba456c26703f5)) (q (w 0x72c02748af9142 0x18be36b862e9163 0x174c31e48b38e02 0x22de14c8204916b) (w 0x160a14ac295009d 0x168c29c48b9853a 0x22f610f820a9177 0x155a45fc3af0a75)))) (q (q (q (w 0x1562459c1811166 0x8a441948c18a8e 0x230e2e986ee8453 0x1f42333c6cd0ccd) (w 0xedc1d287c51156 0x231e26c804e918b 0x14ea464c2210a75 0x9c40fd48cb8456)) (q (w 0xcac1948562919b 0x23460ea8166919f 0x802469c8a703ed 0xa9c10448d584e2) (w 0x236642c837091af 0x14da46dc2910409 0xa8402748dd8b46 0x9ec102429f853e))) (q (q (w 0x238620b837a91bf 0x105c471c26d0acd 0xd2e1a5846691cb 0x232a473c4931195) (w 0x159a465c493076a 0x10442b348e984e6 0x23b6246853491d7 0x5ec0c0849b02e1)) (q (w 0x8d4249853e91df 0x23ce151820491e3 0x7f247ac2610acd 0xd9c05348f78132) (w 0x7160e2804e814f 0xa5247cc4290aed 0x173c34042938526 0x231214ac5fd0616)))))) (q (q (q (q (q (w 0xa9410445cf8762 0x23ee04d88e0918b 0x163c47ec43f0b09 0xaa4155804e91ff) (w 0xaae2c585668553 0x1612480c0ed0495 0xa8c12249038882 0x3ac483c04f120b)) (q (w 0x9cc0fd49098496 0x7ea486c2131217 0x19e4185490f8426 0x244626584ea8cf3) (w 0xdce1af83dd06e5 0x244e07582a5048d 0xc1a48ac5170ab1 0x9cc10049178b4a))) (q (q (w 0x1a3248dc0991233 0x247637f868d8dda 0x1fb248fc48b0a65 0x15da490c52f0a3a) (w 0x8f2491c5130a2e 0x143c2bc49258a9a 0x14641b845798af6 0xe1a2bdc08d03e2)) (q (w 0xf44224492786ba 0x1bb437f49298232 0x24b62a085569257 0x15e2497c6f70b81) (w 0xc2a498c4cb0852 0x19722dfc5bf0cee 0x19de16886770dea 0xc3a499c51d0a59)))) (q (q (q (w 0x73c0274935896a 0x147c29641cf83c6 0x24e60e6804e926f 0x159a49dc51d0a5d) (w 0x1bd42f9493d84ce 0x17ce00180970b7a 0x192a49fc80d0aad 0xa3c325c5e90d9a)) (q (w 0xa441234941808e 0x1a4e38486929287 0xe024a2c08d03ed 0xdfa1c0c4090756) (w 0x20240f749478802 0x145c28988789293 0x252e41f82b490f3 0x82a4a6c80903e1))) (q (q (w 0x794426494f816e 0x180e35b860292a3 0x8429980c30de2 0x255608a80f092a7) (w 0x19f24abc03f0319 0x1a8c2e4c30b0b92 0x25660a2815e8cfb 0x14ba4adc94d0a65)) (q (w 0x11fc298494d929a 0xdc24afc51f12bb 0x87c1044961811a 0xee429c4963816e) (w 0x14e24b3c22312cb 0x25ae1198969874e 0xe4a4b6c0b70411 0x19ec185496f816e))))) (q (q (q (q (w 0x188e376862292e3 0xd7429888a106dd 0x1bd42f149738a42 0x18924bac0470d0a) (w 0x230c31245d38ba6 0x25de08c80f09187 0x7f24bcc1390fc9 0x2524298497b813e)) (q (w 0x25fe119883892fb 0x18124c0c5e5008d 0x1bb430045d78bae 0x181631980468c03) (w 0x18ce0eb81c7009d 0x155c4c1c87d09e5 0x261e1cf8538930b 0x156c4c4c91d06dd))) (q (q (w 0x189645a86249317 0xdba45ac4230729 0x1a2c0f9898d8a32 0x9bc0fd498f8c72) (w 0x264e1f287e49323 0x14f24cac51506dd 0xdba4cbc48d076a 0x9940fc499987ca)) (q (w 0x267613d820e9337 0x24764cc891d0ab1 0xbee1c882fb0729 0x14ba4cfc93f0a65) (w 0xbca405c6fb1016 0x10041e9433f867e 0x12341da85349343 0x1a06340830a9347)))) (q (q (q (w 0x151c4d2c3ed0ab1 0x24c4c6894c934f 0x14bc37486fd0d16 0x216642c836e9353) (w 0x86445b49ab83e2 0x17462e88696916f 0x176a34bc8a106d9 0x1bb436945db8dca)) (q (w 0x1b9432f48a18dd6 0x1bd42de80028cbf 0x26be01d8100935b 0x15da4d8c5210a55) (w 0x10941c249b38a82 0x7940fa49b586c6 0x26e62118390936f 0x26ee289880b1229))) (q (q (w 0x24ae31d892b0ab1 0x26ec4a681f10a1e 0x1464457836e937b 0x22be1ea81f10a26) (w 0x26fe28c85111299 0x18fc35b868f06de 0x1a3e04683d5115e 0x1474457c80b0ab1)) (q (w 0x24ac0f849c18a82 0x144c28889aa9387 0x271e14e8206938b 0xc3420e49c9845e) (w 0x121c296441d8842 0x272e28785588843 0x1bb437486ff0a5e 0x213431c863b0dfa))))))) (q (q (q (q (q (q (w 0xcf427946399376 0x83605a820c8c77 0xe224ddc4ab0fcd 0x1ba429949cd86ba) (w 0xdb24e7c6fb0dfa 0x1a2c4e8c5590a2a 0x1ba437686fd0dfe 0x272c29549d38dd6)) (q (w 0x27243ac49cb939e 0x1ea439183d50c72 0x9c032468f8d1e 0x14bc40688c09393) (w 0x275e405855c93ab 0x13a4ecc6930dcd 0x16144edc2ad055e 0x22c60ee88b093bb))) (q (q (w 0x277e23f84810ea1 0x1d624f0c43f071d 0xa6402749e38286 0x2a41c342998536) (w 0x279e197830e93cb 0x150449549e98a1a 0x15642a087ec9257 0xf5437586ed0dfe)) (q (w 0x3524f5c51f0a5e 0xf544e049ed816e 0x27c61ae836e93df 0x14ba347c68f13d5) (w 0xb1234bc35d0d2e 0x27ae14f804f038e 0x1e52434c70910d1 0x27ce3cb879f0852)))) (q (q (q (w 0x6224fac3cf048d 0x273c46043318662 0x1b342f449cf890e 0x192e32580468bd3) (w 0xc2a4fbc01701a5 0x15042ac46778cee 0x27ee049884093f3 0x1c1432d86410e7e)) (q (w 0x167448149fd9182 0xcd426184f09207 0x270e04989c293ff 0x9a4027829310a5) (w 0x183a429c1d7038e 0x4f4307c5e30dea 0xbac1c24a01808e 0x183c02342eb88ae))) (q (q (w 0x94448189ea8c1f 0x222a481c2970b3a 0x2062501c431085e 0xdbc0a3836106be) (w 0x9124c7c68b131e 0xec0c24a05854e 0x282612e8908940f 0x255a505c51f1131)) (q (w 0xa444fa841b065e 0x106e2a9836704d2 0x9a420d81d71211 0x9a450382989213) (w 0x281e04689bc92af 0x281c3924a0d8e56 0xb0410d8a0d0b36 0x1e62507c3d5058a))))) (q (q (q (q (w 0x255c507851d13aa 0x1ea4484826907aa 0x1e6c28f89d4941f 0xf544848a0f03b2) (w 0x273c38b49098f52 0x256a4e7ca070e3a 0x273a507c08d090e 0x81c508c2190436)) (q (w 0x1ea41ea841b12ae 0x8344e7441b9212 0x86c10649579422 0xa644298956939f) (w 0x71c0e883d5009e 0x1ea4484841b03ae 0x242601680da8837 0x1c8a20dc85f0835))) (q (q (w 0x255e420885f811a 0x11b2509c4871265 0x81a35cc7090d72 0x26242ac4a15843e) (w 0x285e04989bc9313 0x1cd250cc0b7041d 0x286e1ea841b142e 0x24c50ec3d51379)) (q (w 0x27f44e0879e943f 0x28861ea829d0522 0xcc2511ca170e8d 0x9444fa841f065e) (w 0xcc6510855306ce 0x107e4fe8a170e65 0x15644fac84303ed 0xf54198841e93fb)))) (q (q (q (w 0x26364c681f08663 0x196c37e86410d16 0x1612345c6f30dd2 0x1a2c2984a21879a) (w 0x289e10d8208944b 0x1cfa514c20d009d 0x28ae1ea851d1352 0xf5451589031445)) (q (w 0xd9c20e833103ae 0x2e410443318aa6 0x286c198841e883b 0x5ba198c3d50836) (w 0x179420dc6f70c52 0x12740cd810f008e 0x249411f85751366 0x1be438486430e0e))) (q (q (w 0x150428e81e51182 0xa643bc876500a2 0x107e13d829d0522 0x72e0ee81cb1451) (w 0x12044e545e58436 0x230437d86fd0dd2 0x1d942f2874907aa 0x86c16382c304a6)) (q (w 0x28722f2c3d5083e 0x17962f28719011a 0x18a62cd89ef0ef1 0x1ba43148a0b0ee5) (w 0x1d9446086fb0dfa 0x107c10d82c104a6 0xe3a314c5e507aa 0x281c38c46fb8846)))))) (q (q (q (q (q (w 0x81a314c3d50c52 0x107c31485e5057e 0x287c39742bf87aa 0x1a3c1988767057e) (w 0xcc643a86e6857f 0x3a400185c30c11 0x170e0768248883f 0x20922f2c25d0489)) (q (w 0x3a412146098106 0x76c0e4804e8c53 0x1a3e38488548393 0x285a42ac48b0a61) (w 0xa8c103490387e6 0x27be34786e69397 0x14ba503c51f1299 0xdac2a381e513de))) (q (q (w 0x18da4f7c1e5129a 0x286e4208a178d1e 0x185a50ec59911f9 0xc0a585bd0dea) (w 0x287e21d85848b7b 0x150428e880b0aa9 0x190e38486429447 0x196c3234a298c6e)) (q (w 0x151c40585568c8f 0x28b624387e69457 0x28ac4de851d1325 0x128403b829d0f32) (w 0xa4415f89af031a 0x86c16082990076 0x12f2517c7a904d2 0xc340c68a2f0b62)))) (q (q (q (w 0xa6401d80ff01e2 0xb2416082910536 0x9a415f85530436 0xfbc185418d8f52) (w 0x191437e870a897b 0x17062e080028c8b 0x1ea42f2c2910bc9 0xf940468720945f)) (q (w 0x196c32089d51082 0x27563cc852f0de6 0x28424c9c9931419 0x1c86390872507ca) (w 0xf943ab84870fbd 0x1c8404689c512b6 0xb14160859b0432 0x144c28e8993053a))) (q (q (w 0x6343d4826913aa 0xf440784721945e 0xa6401d883701fe 0x9a42d882c50536) (w 0xec05281009327 0x2102052c2690532 0x1e7c39589d5811a 0x6fc325828a941b)) (q (w 0xa2e2b984ed0226 0xa2a25ec3dd0979 0xa2e2ba84ed035a 0x79c325c1470b89) (w 0x25340fb867b1423 0x1bcc32d8641097a 0x12a44c744bd8a5e 0x132c14584a3097a))))) (q (q (q (q (w 0x1e6c3a6808d090e 0x1c1c37486fd0e3a 0x1bb436986e70e12 0x255c2a0852f0dd6) (w 0x1bcc32d8641141a 0xb142ce89930a5e 0x29416082190e42 0xd9c15f818d145e)) (q (w 0xa2e3d4826903da 0x1cac3b08a0f0fe5 0x264c14585130a3a 0x86439082c50b3a) (w 0x63451780a50582 0x9a40f68367057e 0xfcc4e140a58f52 0xc49785f6831b))) (q (q (w 0x12f62f480468517 0x29648180a50e7d 0x15622f4c43f08c1 0x166c1634641932a) (w 0x27fc231467b853a 0xa7c2ce84410b0e 0x161e2d58996853f 0xa375c5210a5d)) (q (w 0x171c00145cd8b9a 0xe2e580028b8f 0x11a2e5c5e7008d 0x17ac02345e38bc6) (w 0x179e2f78074808f 0x7aa03ac5f100e9 0x19fc18541eb8c6a 0xc8e34183228617)))) (q (q (q (w 0x127a1e5c69d0795 0x1b0c24f45eb8d8a 0x17be36e851a893f 0x146a2f8c6e30a35) (w 0x1b7c28d46358dc2 0xf2e38483ca8a37 0x19c224fc709093d 0x1b5c35f46718dae)) (q (w 0x1a0e36b86d48cff 0x19ca2f5c6d70bd5 0x1adc34c46738d6e 0x179e35b85e68d33) (w 0x17ba337c6ed0cdd 0x196c31845ef8dda 0x189e32d86268c63 0x178a03ac65b00e9))) (q (q (w 0x1bdc2ef45e38dea 0x196e37b86c68bbf 0x19e22e0c6f70b81 0x1bdc0f546798dee) (w 0x17d637285f483d7 0x18622fcc6e50bf1 0x1b9430f46198dca 0x171e36685c68c3f)) (q (w 0xa330c6ab0cc1 0x1aac02340038d56 0xc2e355830a808f 0x18322fec64f0bf9) (w 0x193c30a460d8c9e 0x173632785cc8c2b 0x25c2327c48b12a5 0x155c1f083f50a86)))))))) (q (q (q (q (q (q (q (w 0xcac1bf469d8aba 0x79c2e246ab865e 0xa41ab80648d6f 0x936153824c8d7f) (w 0x1b0e0ec85b10589 0x86c160820d0c65 0x1b1e14882510d8b 0x13c01381d302c1)) (q (w 0x82c10380b50546 0x7160e981c48d9b 0x10cc02b85ed0d59 0xad42ac81090786) (w 0x21d432c883d1366 0x150437386f30dd2 0x6bc251888a8dab 0xd642cc84668daf))) (q (q (w 0x13cc31186d28dbb 0x1b860d882b48dbf 0x1b8e37081390edd 0x1f52078c0f101fd) (w 0x13f427987f3087e 0x12842338461066a 0x18ac0b744fd88ee 0x1e12376c0030dcb)) (q (w 0x2340f846f5919a 0x194c403884c8def 0x1c1e1b0836e8dfb 0x60227ec4fd0a69) (w 0x57a019c1b30066 0x222a384c0210912 0x15a2390c427085a 0x254e135892f896e)))) (q (q (q (w 0x15d24abc66f0e19 0x23e24c7c5230996 0x21d44c748f98a4a 0x19e24cbc6511327) (w 0xcd423149c3898e 0x265c15a49ff8846 0xa04506c1bd132f 0x51c3044a0f8a9a)) (q (w 0xa044cb4a2f8276 0xf8c34049978a9a 0x25440c4a3187ae 0x28d610b81fa9467) (w 0x4e43c282170de9 0x2184371c5a10dc6 0x132c2a682810aea 0x1bd62c5878f0a46))) (q (q (w 0x25e4430c54d131d 0x1684371865110ea 0x1bd410b886f0b16 0x1bd610b853a8dc7) (w 0x1c8a51bc54d11f1 0xf9c1b746e38dc6 0x11241c74a39810e 0x168c3d440b98172)) (q (w 0x1b8e3cc86e31477 0x28f63d581390fbd 0x168c2d0859f0dc6 0x4ac39e46e38e46) (w 0xe7c27e4a3f8272 0x290e43782b49483 0x1dc522c0a90185 0x23e2523c1ff0416))))) (q (q (q (q (w 0x291a524c54d0502 0x99c3d44a4b8bae 0x6c43b84a4d8ace 0x2946095873e949f) (w 0x1c8c2b38a5384e6 0x1b8e3718787149a 0x194c15a828112f1 0x172a4bcc841100e)) (q (w 0x1e62526c283050a 0x168404681bd12f2 0x2e41c949798b16 0x28f44bc8a3a8173) (w 0x25e62d185a10b3e 0x2584007831b0071 0x50c0c0831b8bbe 0x1da44c0835d1477))) (q (q (w 0x2b42e24a3d8f6a 0x50c0a385cb0eda 0x8424480c302be 0x13f252ac08d147a) (w 0x260227ec7d1076a 0x14d41da876f1476 0x28ee52a84fd06ba 0x14d452ac39f0fb9)) (q (w 0x128439f82751476 0xa0413e85670ac6 0x18bc3418653056a 0x201c30185d50ba6) (w 0x234420863f0c7a 0x4d40958799037a 0x28ee4bc8139024a 0x224a52bc4df0929)))) (q (q (q (w 0x25d41a248938706 0xd744b0831112eb 0x295c174889309fa 0x128427984ed0986) (w 0xad4140827d0ac6 0x201c2ea86830ca6 0x234420863f0c7a 0x4d43cc8477037a)) (q (w 0x25e451d8139024a 0x9d425b874089fb 0x28ee1c18a409127 0x57a520c1430ee1) (w 0x290451e80210906 0x28ee25087dd1476 0x26040c0835d0635 0xed41d1876f0fa2))) (q (q (w 0x224c52085351476 0x9f42b385630942 0x1a0c32982b50502 0x201c2ea85d30c5e) (w 0x234420863f0c7a 0x49409a812b0f32 0x159a18dc9790272 0x224e09585631126)) (q (w 0x1dc251dc35d1471 0x25e418d81b11126 0x224e25b87e68637 0x23f451e4a598ac6) (w 0x18fc2ea87c10fba 0x29044a2863d0c5e 0x296e24687e6947b 0x842b184a1147a)))))) (q (q (q (q (q (w 0x18f42e9847702be 0x1e4251eca41128a 0x28f4140879b091a 0x4ac010827b033a) (w 0xad409c8125026a 0x174c23b815f02b2 0x251440386530c7a 0xc6c52c8a4f1482)) (q (w 0x1ea218dc97909fa 0x13f64bc856704d6 0x179a51ec21d0a6d 0x17b41b080e10156) (w 0x5ac4b886810b8a 0x2ae04681e502d2 0x1ea22f3c0a9041d 0x28ec3ee4a4f947a))) (q (q (w 0xed41d187d30e7e 0x9b452b821d0a72 0x293c2ea87a90ace 0x13f452081f70c7e) (w 0x1c8c04689790636 0xb0c14d863289fb 0x295e10e8a3b8592 0xe40b585bf0bb9)) (q (w 0x2aa52cc18102fa 0x6040be8037006a 0x18f4317863f0066 0x82a019c143128a) (w 0x8406180a9043a 0x18fc301808d0f72 0x1e6452d81e50dee 0xc6c27e8a4f0f52)))) (q (q (q (w 0x1f1c39186e312f2 0x2ae43d84ec806b 0x99c18dc21103f5 0x1b8e144857689fb) (w 0x21ee27884530af1 0x25e61af83d706dd 0x293e26585230ae5 0x1a0c31e4a5b8846)) (q (w 0x297e0e782c494bb 0x218201ac0350fd1 0x98c51a4a6184f6 0x299613d857494c7) (w 0x1faa533c29b039d 0x9ac51d4035806a 0x2186140886094d3 0x1c32535c2810aed))) (q (q (w 0x19fc23645ef8bde 0xd43ac467f8e1e 0x17041b0868e806b 0xa1c26785748e1f) (w 0xcec4e14a6d8a9a 0x17024e1c4f309da 0x1b8a537c07d0116 0x2602371c54d085a)) (q (w 0x183c0a0470f8e1e 0x41c084857694e3 0xd8414580b294e7 0x216c4ea4a7586ba) (w 0x29de28e852f0de6 0xd7c1eb84270795 0x170409b898094f3 0xd453b878694f7))))) (q (q (q (q (w 0xd7c1e1836e94ef 0x29fe2a68a7294fb 0x1c3e297870f0dcd 0x2a063f685910f51) (w 0x2a0e3c785910ef9 0x2a162c885a70fe5 0x2a143d8858d0f55 0x6ac13e82b4950b)) (q (w 0x2a2605980c2950f 0x17ec16880010032 0x4942f184bd0cba 0x194c1b88317150e) (w 0x144429086030baa 0x271431f88070916 0x794420895b129a 0x2a3609c87849517))) (q (q (w 0x2a463c78a8f8b1e 0x2a0454881351515 0x1e3c5478a829503 0xd453b8a81011a) (w 0x2a0653e843294ef 0x170227ec4fd0f51 0x2a0e05980c30032 0x1a3a545c4d50ae9)) (q (w 0x170430e4a8f86ba 0x132c2784a91802a 0xdbc18b83f89527 0x1aa4219835d1156) (w 0x29f42f184bd0d3e 0x172435183f88d3f 0xdbc18b8370952b 0x4e426a869e862f)))) (q (q (q (w 0x15dc2ba81350256 0x207c53f84fd0502 0x14bc37386e910ea 0x1c3a27ec51d0a9a) (w 0x115a387c00103d2 0x2a0a54bc33b07c6 0x1bcc2eb868f06ba 0x90254cc52f0dce)) (q (w 0x115426284eb0936 0xc5c14680e90cf2 0x2a6428c836f1472 0x1b9c32189790e1e) (w 0x193424386ef0d06 0x17ec4c08607008e 0x19e2146c52f097a 0xa3428a854f062e))) (q (q (w 0x1a3a146c9791302 0x13ae37384c583d2 0x193600c801502bd 0x1324278833d05a1) (w 0x17144d689710cba 0xdc418b84eb0c9a 0x1bbc341862712f2 0x2a22275c1ad0de6)) (q (w 0x25e440c470f8bae 0x99c13887669473 0x13b425084a50ad6 0x6451c44c98992) (w 0xd8421b870f152e 0x1ad44bc84eb06ba 0x121c29786f30de2 0xb42275c6a50bee))))))) (q (q (q (q (q (q (w 0x121c0d683710c9a 0x197429786f30c4e 0x1c3e4bc83170b7e 0xcf40ae819f09e1) (w 0x1a0c37986270042 0x1c3a3b3c1ad0dde 0x121c3b384eb0a2a 0xc641ba44eb8a5e)) (q (w 0x19e419d83e309e6 0xa340d684c909d6 0x1a0c4bc8a85090e 0x22aa0d6c52f0dde) (w 0xd84059428d85a2 0x4e40d644c986ba 0x13ae32e82d0835b 0x49c0d6470f935a))) (q (q (w 0x16343f341278a3e 0x1bc429984870fda 0x12f2093c1270baa 0x6b61fc86a3150e) (w 0x1d9e13882730e5d 0x9f44c084c50b81 0x154415a81bd0c9a 0x6f41b78371035a)) (q (w 0x13243274a398256 0x178c25e84eb0bf6 0x14cc37986270c9a 0xdd454381bd090e) (w 0x4ac51c835f035a 0x1bcc31386590dce 0x6b628f84870a66 0x260425e85fb1505)))) (q (q (q (w 0xd741b082b504fa 0x19640de81ad062e 0x121c29986f30bae 0x16343ef41ad824a) (w 0x16943f244c98b1e 0x1ec2275c4c90fe6 0x16a43f24897912e 0x6b444b4a398b22)) (q (w 0x14cc3748a39103e 0x49e09384eb090e 0x4dc51c8135112d 0x29dc01a84fd024e) (w 0x6b648c873e824f 0x1b82275c08700ee 0x13ac09344fd8502 0x4ec4c0412794ee))) (q (q (w 0x225e18b8a9489d7 0x8fa48cca7d06de 0xd0c4c04a3983ca 0x1c8a4e1c4f31386) (w 0x132c2764127824e 0x2932541c1bd14ef 0x79c0a38a858b8a 0x2a5635b89709513)) (q (w 0xc3a093c1270f31 0x27543c34a998976 0x2a6e29986f310b6 0x1d8a54ec1a70589) (w 0x9cc39f4a9f89fa 0x99c52987a89543 0x4ac3d44aa38ace 0xd4c2314aa58e7e))))) (q (q (q (q (w 0x2aa62908926954f 0x2a6e2408aa31535 0x57a551c9350fcd 0x2a6c3cc41b38366) (w 0xd63918127006a 0xa04093c1bd0569 0x2aae21185769537 0xd63f580350f8d)) (q (w 0x90a4e3c211138d 0xfc1994aad80de 0x2abe34f85768667 0x1b9c43a851d14fd) (w 0x154418b868094ff 0xe2558c5150a9e 0x5f4559c17b0642 0x2ade09a85ca956b))) (q (q (w 0x27aa55cc43b061d 0x844161429f853e 0x8444cd49eb853a 0x256600c89589337) (w 0x299e1648a670585 0x108c41b4abb8422 0x2af613d82990aee 0x118255fc1b90e91)) (q (w 0xd43ac439d873a 0x2b0e1ee888a9583 0x155c2ac84a90946 0x4d432c883d150e) (w 0x14cc09286f30dd2 0x1552562c7c70a8e 0x2a4a563c3ef0952 0x222c564c1bf00b2)))) (q (q (q (w 0x1fb428e8a6d14fe 0x21d43d487dd0b3a 0x14cc37786830dce 0x994131872e9597) (w 0x1f40458818959b 0xf941ee8aca959f 0x2b1c2ab85590946 0x151c29986e9107a)) (q (w 0xfde33e83f69597 0x19f6160841d0c65 0x1f1a568c4c70ae9 0x2b165608ac51596) (w 0x2b2e28e82810ae9 0x2b4e3ee85990fd9 0x9bc3b74ad58fce 0x9bc3b94ad78e7a))) (q (q (w 0x2b2c56a4ad98e82 0x222a565c5470932 0x2b2c0928adb826a 0x15641f2831d07ba) (w 0x21d42a38a870aae 0x20f437986590dce 0x134c2ba4acb8dd2 0x29fc0a044d3850e)) (q (w 0x185634086150a66 0x1ea2556c1e91559 0x1f9a565c5331596 0x205256ec7dd0b62) (w 0x2b7e29986e9107a 0x1b222d8c5b10fb9 0x2b72259c4b30616 0x20f4565855907ca)))))) (q (q (q (q (q (w 0x1f1c2a385330dd2 0x1852364cac1158a 0x14cc37786831592 0x2b1624c888a8c2b) (w 0x260403d80890b81 0x2a1c09281351082 0x2b2e32c885b1593 0x1e8c56586f30a65)) (q (w 0x8fc0cc816e9597 0x18ac4b883c70486 0x22418e80030b8a 0x2104460855700f6) (w 0x190c42d883d12a2 0x151c37386f30dd2 0xf944e04add83ca 0x1b26364872295c3))) (q (q (w 0x2b8e0d582830569 0x292364c6c90f31 0x10fc1ce4ae583b2 0x20f440a8ac0873b) (w 0x18a2573c5330dd2 0x1f72314c51906c2 0xacc1204ae987ca 0x7a42e280e90c9a)) (q (w 0x182c31483710d1e 0x190c28f85cb097a 0x1f404588248483 0x90624d824115d7) (w 0x222c1ee83f30a8e 0x4941f783dd0c4e 0x1bcc32c8135150e 0x14cc37386e9103e)))) (q (q (q (w 0x906120888a95db 0x2b045738aed0f51 0x20f456085470ab2 0xb22573c5330dd2) (w 0x1fca576c1a70422 0x27ac164877903b2 0x41432749eb8422 0x2bc628e89ea95df)) (q (w 0x186c1b8866105a1 0x11b2330c14d14ea 0x17ec33382e109a2 0x432688ab0166) (w 0x13144d646618cc2 0xda4326814d0c2e 0x57c416866105ea 0x134c4f5436993d6))) (q (q (w 0x50457782d0898b 0x19e42df86110cba 0x50408280c289a7 0x19e430884d30032) (w 0x40e081823e89a7 0xdc40a08519020e 0x50633c84d30c22 0x534314864d06e1)) (q (w 0x740df815f02de 0x186c30580450086 0xc2c2e481410c56 0x151c1f983e507ba) (w 0x189c373864303da 0x128c15886f30bae 0x1ba440f84a90956 0x20f42a385590a66))))) (q (q (q (q (w 0x2062021c5330dd2 0x1f425484a307ba 0x1c22022c0430116 0x19740a682d115da) (w 0x2b340f689ad0c2e 0x189c567835f06da 0x1f4374881f0de6 0x11429980870116)) (q (w 0x128c25584a90086 0x11653f89ea8087 0x5620a6c54710ad 0x1120b7c19f032e) (w 0x13145384045959a 0x6fe56682b110ea 0x30c02c805706d1 0x7b425981bf003a))) (q (q (w 0x1bc433986270dce 0x1ba440f86f30bae 0x14cc5668af1008a 0x51455685c4808b) (w 0x740af80c302f2 0x190c4b8814100ae 0x1bcc2eb86270dce 0x50629986e9103e)) (q (w 0xf741f78045094e 0x2b7c158854707ca 0x14cc374883d029a 0x27ac53282c2808b) (w 0x15620dfc4990422 0x1ba441e8547008a 0x21d40df40458a66 0x6fe5668af10966)))) (q (q (q (w 0xfbc0df84a71031 0x534373854707ba 0x1f429986e9107a 0x10c02285590116) (w 0x1ba441e8ae715be 0x2b042a386c90a66 0x9ec42540438f8e 0x126c253823d0ed6)) (q (w 0x9fc08140458a8e 0x69c0eb829e8117 0x6fe19885768207 0x902021c0430e45) (w 0xfbc09a8a87024a 0x15642ab877d07ba 0x207c41e89d5029a 0x1ba432c862710b6))) (q (q (w 0x151c29986e70de6 0x90456587808483 0xa7408188028483 0xa7e15886148207) (w 0x9a414f81030f1d 0x1a0c25184ab0ec6 0x53439885570dde 0xf943c283ef07ba)) (q (w 0x1ba441e85470ab2 0x14cc379885b13aa 0x1e3c28e8abc8207 0x50214fc6c3053a) (w 0x155c0a684a7159e 0x15641f783dd07ca 0x14cc374883d0a8e 0x1d8c134829e8283))))))))) (q (q (q (q (q (q (q (q (w 0x1e1408187890282 0x27542ac873107ca 0x21d442d883d029a 0x14cc37386f30dd2) (w 0x10c12082b10a8e 0x155a081cac10d92 0x1ba456e883d0946 0x1ce20a0c5330a8e)) (q (w 0x1dac042804504d2 0x20f44a888410aae 0x1ba456e864310b6 0x1f2429986e70de6) (w 0x40c3c081e50282 0x2b042a386c90482 0x147c4f740458086 0x24dc374883d1182))) (q (q (w 0x10c022871f0e36 0x10e24087991582 0xdb2022c3e5115d 0x402081c6ff0d1a) (w 0xf7434040418082 0x5062f684af094e 0x29e2120c3f31381 0x9bc51a429f81c6)) (q (w 0xda644784568617 0x131625581b51309 0x134e2ca839f0bd1 0x126c074860d0d01) (w 0x119a2dfc23d047e 0x17262d58353076a 0x27542f4c8431181 0x25e4166888a8c1b)))) (q (q (q (w 0x210c0f7437586ea 0x10a42b946118aae 0x21f427646158a4a 0x82a315c92d0c53) (w 0x2140f8464d842a 0x101c1a684668cc3 0x1b0e16b83768ccf 0xb82364c14f1115)) (q (w 0x87429c4803909e 0x11b40a788029097 0x23640f9480388de 0x21f60a38824909f) (w 0x15ee403881f0af5 0x2782447c25703f5 0x123417248d9873e 0x24e249bc5ab0a6a))) (q (q (w 0x2c427493983c2 0x544b0484f8012 0x199633282e093d7 0x223a4f7c595130d) (w 0xe641c7488f8456 0x29d646782d694cb 0xca61bd832905ad 0x159a53cc58b0a71)) (q (w 0x259253fc4090b42 0x162c2c14965845a 0x221a55ec4c3155b 0xeac29c4acb8426) (w 0x2b3e3128708959b 0x1bda56ec1a509b5 0x207c34a4adf914e 0xd741b7838515cf))))) (q (q (q (q (w 0x1852577c3e715db 0x1a6438683850a2a 0x1af623686c10d7a 0x159a360c5a31095) (w 0xebc4254af187aa 0x290e32c8a4295e7 0x14d257ac4010acd 0x15ca57bc48d0776)) (q (w 0x10041bd4af98a96 0x2bf60d3816095f7 0x2bfe38986590569 0x152c4454b01837a) (w 0x2c161ae83849607 0x1852581c5491605 0x177401c4b078996 0x21942bc45dd8bc6))) (q (q (w 0x81c105827b0152 0x2c260a1815e90cb 0x102453aca7506ed 0x2c362cb85389617) (w 0x81a587c4cb0c55 0xb944b74b118afa 0x2c56265846c9627 0xe1258bc5f90161)) (q (w 0x21fc22b45d18ba2 0xb7c179487f8aaa 0x19c0584b1988f6 0x2c761d183249637) (w 0x293258fc8750ae5 0xcdc4454b218d6e 0xcf423d89109647 0xd7404689989223)))) (q (q (q (w 0xd741f2891c964b 0x7dc50881f0923b 0x133c263888a964f 0x2cae2a185569653) (w 0x2cb60d786d71116 0x22fa595c4a31655 0xa144454b2f8926 0x85c1034b318506)) (q (w 0x16141c682089667 0x1bdc28a8858966b 0x216604689150ab2 0x1bfc42d868d1319) (w 0x216604688590e0a 0x22e24c1c9830ab9 0x1ec0f844f989f2 0x26042e585c10d6e))) (q (q (w 0x23b61d788ec966f 0x7dc0f780890d6d 0xdea59dc8071673 0x8844144b3d87aa) (w 0x260e0da8982967f 0x109621584251115 0x1a522e8c5d108ad 0x165c41c4b41907a)) (q (w 0x2d1609d888a9687 0x155c18e83d912e1 0x15142ac4b478ab2 0x20ba5a5c3d91693) (w 0x2d042ac482f8b26 0x14da5a0c545136a 0x132c0554b4d8b26 0x27c4424b4f931e)))))) (q (q (q (q (q (w 0x2ae055857496a3 0x172423283cd13d1 0xd4c184802f00c2 0x2c32017c3b50b56) (w 0xfa433c45c9844e 0x1a9421a4b0d87b2 0x2d4e16f838a8d4b 0x1b5e0e084a90dad)) (q (w 0xb925a6c48f1699 0x129c2ab4b558926 0xe641bd4b578a86 0x2d6e1cc853a96b3) (w 0x5425aec6b90dcd 0x14b230ec5c10c3a 0x2d8628f8b5f8902 0x15aa5b1c29d0585))) (q (q (w 0x7c25b2c419096a 0x64c2374b6780fe 0xe6c4b74b69832e 0x87c05a80d896d7) (w 0x7c4289852e96db 0x194c32a880710d6 0x26a61f389a896df 0x24b25b8c91503dd)) (q (w 0x115a5b9c933101a 0x2d221edc3db084e 0x2144de4b4987c2 0x3241054b7587da) (w 0x2de64a4853296ef 0x1af25bdc9950aa9 0x1af616f85250852 0x20f40f785170ab5)))) (q (q (q (w 0x15044d24b7d900e 0x2dfe1f989f0934b 0x205c2ea86ff0c81 0xc406c4b818c7e) (w 0x2e0e46f85768063 0x209208ac1150175 0x4ec159823d0322 0x2e1613781f8904b)) (q (w 0x27925c3c0771239 0x162c29b49e58846 0x2c9457389269713 0x16b43f34ae78852) (w 0x167c3d74b258f52 0x168c3f84b8b8f56 0x26da5c5cb8b0b5a 0x6e43b84b819702))) (q (q (w 0x132c4324b8d8f52 0x21961ae85270852 0x2e3e3e6859f0f91 0x2e1e2a08b871111) (w 0x26225c8c2a7040d 0x7f25c9c08707e6 0xc2c3b54b9584b2 0x2e662a38798972f)) (q (w 0x155422b84e30c29 0x150437f86b30e1a 0x2a2a271c3e50852 0x81a359c5230506) (w 0x12ac4964a8b8522 0x2e7608a82089737 0x9325cfc2ad040d 0xca41be424d822a))))) (q (q (q (q (w 0x2e865cc85568653 0x274640f883d13a1 0xf4a56ecadd0b01 0xe0c5654ba387fe) (w 0x18d634c8634974b 0x142a5d0c2591741 0x15042b944dd89ba 0x82c08d8206974f)) (q (w 0x23e428a83849753 0x96c0fd4bab8852 0x11ec26586bc975b 0xc341e686c2975f) (w 0xe641728a650172 0x9545ce89428173 0x2ec605e8886973b 0x1faa5cec2911739))) (q (q (w 0xf9442c4bb38956 0x2ede5d787d2976b 0x4404b4bb98f72 0x123c2d5853c812f) (w 0x7c404785c09777 0x2efe00385f2977b 0x11325e0c48f0a79 0x167c1834bc3879a)) (q (w 0x9f409d85ca978b 0x169c4a94bc7856a 0x2f26449877092a7 0x268a5a1c2331685) (w 0x154414f49a38b56 0x19860f28660853f 0x1b32017c48d005d 0x54c01a46cd843e)))) (q (q (q (w 0x2f2e10c8a8a806b 0x213a5e6c5270d71 0x14945d5484f812a 0x13e628184f89757) (w 0xd1a281c1c11659 0xc442f186850996 0x249c088845700b2 0x1ad417588f90342)) (q (w 0x1bfc346836d0e06 0x1a4c1ae85250852 0x156437c88750c2a 0x1a5a175c3e50a82) (w 0x3b41e943118a42 0xee411a8bba868f 0x24c1ae89aa8d2f 0x183c09f4b2d87ce))) (q (q (w 0x183e24688be827f 0x262245fc0991729 0x2ca5ddc3f306ba 0x57a5e7c4bd0bf6) (w 0x6842b94bd18c4e 0x52435b4bd38aee 0x7bc0bc855697ab 0x190c42d883d0486)) (q (w 0x79437386f30dd2 0x2f66435853097af 0x121c29988c30e11 0x2f6e046836e9187) (w 0x1ada480c25d1201 0x24540f84bdd811e 0xcfa5efc807107a 0x16543d3401f803e))))))) (q (q (q (q (q (q (w 0x143c2ab433f8f62 0x1dd42ca877897c3 0x1594197856697c7 0x1ee25f3c58b17cb) (w 0xc3a5f4c7e70912 0x11f43f34beb882a 0x263c3c44bed8eb2 0x2fc654c856a97df)) (q (w 0x2fce480825d082e 0x1eac3d08baf0f61 0x45c0274bf58f4e 0x2fe601f830e97ef) (w 0x2fac07f4bfb9202 0x1d625f5c90104ba 0x23e25fec4df17d2 0x1fcc3f88bff8a82))) (q (q (w 0x2fec0e481849803 0x974122824b022e 0x1e240de874a9807 0x1fb42a0898e980b) (w 0x301e093865110ea 0x1ea2604c87517fd 0x2d3e2a08b4f037a 0x1f9c5a78c070f61)) (q (w 0xa9c5f687590fd6 0x209c0934b4f84f6 0x2faa605cb61104f 0x6140e981a317ee) (w 0x2d3a0e9cbfb04ba 0x214c601818b0942 0x74c12e8bfb17e6 0x74e5fd825d030a)))) (q (q (q (w 0x912429c1c50309 0x1faa0e9c25d03a6 0x24045fd818b1532 0xa2c58d418b84ba) (w 0x21ea145c0950106 0x20c2e046d38da6 0x2d3e111894e90f7 0x2a2a5f5c27b0489)) (q (w 0x14943c14bf3843a 0xafe15f87a297ef 0x1ada480c901061d 0x1f9a601c1f7012a) (w 0x17943ac87a9180e 0x244c4298a050316 0x6222f2c25d17f6 0x1f7a0c4c1c90972))) (q (q (w 0x1f243c48725176a 0x6245f585e48e4b 0x9745fd89011226 0x179642f87c68313) (w 0x132c49988a109d9 0x214e3b0875b0eba 0x217e3ad8a2d0fdd 0xb8e1da839f05c5)) (q (w 0x24065d489cb009d 0xd1a5d4cbb90fb9 0x24fc5b04bb9880a 0x2fee11381fa927f) (w 0x5f2603c22102c5 0x222a606c1b10286 0x21ac2974c0f836e 0x304e14882c29823))))) (q (q (q (q (w 0x266a60ac0991335 0x9542b2499b813e 0x30661f689c0982f 0x7e260dc13b0bd9) (w 0x307e04c8c1d842a 0x2932610c01b02bd 0x96c0fe4c238276 0x309e12d8244984b)) (q (w 0x30a620882610ad1 0xad4608cc110ca9 0x30b65f582b49857 0x7da617c21503f5) (w 0x15c42364c318286 0x284650889449867 0x156261ac0a90715 0x21d441e85730786))) (q (q (w 0x1b3e2a086cf0da2 0x30de43c86fd0569 0x25c261cc3bb1095 0x9841224c3b8c96) (w 0x2f765ee81f6987b 0x249a61fc09d1839 0x7944ad4c418852 0x2a3e54786e69887)) (q (w 0x912622c4ab0aad 0xfd42ae4c478522 0x9bc60f4c498952 0x3136254855c9897) (w 0x18aa627c2df0709 0x140a628c1b90956 0xad40458559078e 0x190c32c883d047e)))) (q (q (q (w 0x315627482b498a7 0x81a62bc1d10149 0x131c2f54c598432 0x316e04d837a8bd7) (w 0x14e262ec2131199 0xb341b64c5f8b42 0x31862d0898686db 0x1f2c3a184170fe9)) (q (w 0x319611b820898c7 0x1bc07488a90165 0x17602e810080df 0x159a454c3fd061d) (w 0x1ec2e6481d903a 0x24ae49581ee98cf 0x220a634c221165d 0x148c3f64c6b84c2))) (q (q (w 0x31be595888a98db 0x1f72638c5270fb5 0x31b42ca8c738272 0x31de0c4879898eb) (w 0x31b42cb8c750f51 0x278c520874898eb 0x31ee1d587dc98f3 0xad4276827b1579)) (q (w 0x31f629387d2957b 0x29d263fc5270fa9 0x102c1ce4a758802 0x4ac39f81390fba) (w 0x31b429a849518fa 0x31f2640c4df18ea 0x8846408c838732 0x321629387b49903)))))) (q (q (q (q (q (w 0x31f41c7843f18e5 0x31d447682e518da 0x321e09c875691db 0x23b664088ed0fcd) (w 0x23b2640c5270e75 0x149c3d248ed9906 0x23b410e87a89907 0x158c2508abc91db)) (q (w 0x195431e8683037a 0x4e43f14abd902e 0x31f42698abd1913 0x31b428889ab07aa) (w 0x23463a853508ee 0x23b43e385130dee 0x322e47687c6957b 0x2b7621f8add11f9))) (q (q (w 0x2a8a5edc3d517b5 0x158c27a85810886 0x1f9c3f58bdb18fa 0x322c37b863f0baa) (w 0x31b42888513157a 0xe7255ecc750a6a 0x205c37f855907aa 0x12543ee85e503e2)) (q (w 0x144c26f8c7d0272 0x31fa1cec0bd0a1e 0x143e246872515ba 0xb9463e89e10fb9) (w 0xe743e38bb50a1e 0x31b405e81ed157a 0x1d6463a853511da 0x1f0a1cec21d0f52)))) (q (q (q (w 0xe7c63e450f8a4e 0x1ea41ce872598e6 0x1d621cec221043a 0x16543ee48ed837a) (w 0x16bc2cb87e4957b 0xb945888a6497b7 0x2af43f64b11965e 0xcfe5ed833e98ff)) (q (w 0x2f6e3e284110e71 0x322e3f2839f18e1 0xe7463a87250a71 0x125427a88b88e4b) (w 0x31b463e83a30f42 0x1c941ce85390a6e 0xd2646cc750aca 0xf9c2b3873504c2))) (q (q (w 0x1e8c04689c507aa 0x2f43a78c83111a 0x31d42a98725073a 0xebc1cc8c848e6b) (w 0xf9c1368c809907 0x143c04689c5191a 0x31d429c8c830e6a 0x9b439b450f873a)) (q (w 0x2344e283e716c6 0x320c28783a30f66 0x31b41ce8c750a72 0x239464043e78e6a) (w 0x31d429c8399025a 0x2cd2287c735073a 0x143c1df8b35853a 0x14e405e83e705d2))))) (q (q (q (q (w 0x31b463a844f073a 0x1c943d443bf8e6a 0xe3445b84da87cf 0x31f414e88b90b0a) (w 0x31b41df882907ce 0xe361ce8c750a72 0xefe04683e51389 0xf9e29187f90f9e)) (q (w 0x2cd43d783bf0f45 0x14e463e888d07ce 0xe34392839d18ea 0x261c59a87a6871b) (w 0x1c941c68c8b18fa 0x148c1ce8c750a72 0x160c22288c6871b 0x1f5a1cec9db0b0a))) (q (q (w 0xe343f443bf8a4e 0x252448f438d8a3e 0x111619a82f287cf 0x143e2c785990fe1) (w 0x159a392c59111c9 0xa9c1074735880a 0x22de076830e9053 0x2d8a1dfc51f077d)) (q (w 0x42c03748b98b22 0x42e0928b3680df 0x28224e2c52318e1 0x13f43ba4a09935e) (w 0x2cd613082750f32 0x23225b1c99d0569 0xee405b839316aa 0xe361c6872298db)))) (q (q (q (w 0x13a314c6290aad 0x4a44124c718052 0x31d601480da904b 0xe3663e8b4f0719) (w 0x27861cf893713c1 0x107602789db0839 0x159c2b284051531 0x9745044a9984ea)) (q (w 0xe361c687e89413 0x1f5263ec39b11f5 0xbd23f9c7f30a4a 0x8cc29c4c81866a) (w 0x12b401b81809907 0x192c1668970990b 0x323603488249917 0xe32647c21f129d))) (q (q (w 0x2fdc3c7438d8a3e 0x14943e14bf7871a 0x1ffc07e4c918f9e 0x208c45384fc9927) (w 0x20960418824992b 0x7941408841056a 0x216c32c86f90c86 0x15041f285590e0a)) (q (w 0x293421689b2992f 0x2542e085c51302 0x21d40f781f700d6 0x1564382885b0df2) (w 0x1e6264cc54107ca 0x51c3ba8c9704ba 0x2b8c09d8c990286 0x15042ac87050cb2)))))))) (q (q (q (q (q (q (q (w 0x50c64a4c9787ca 0x9843ba8799192b 0x325c64dc7f504ea 0x63428c8988992f) (w 0x1d0a64ec0930a82 0x325e64b8c9f8266 0x2d8a00dc01b0d6d 0x15042ac87050cb2)) (q (w 0x2545424ca18362 0x21340fb82b500d6 0x50c0d886370ca2 0x112c1a3893480d7) (w 0x220c2dd89130ad6 0xbac64d4347882e 0x14da64dc78b0f96 0x229c4114ca38b3e))) (q (q (w 0xbac3a948a79536 0x4cc3964ca58eaa 0x32a6099873e994f 0x1d12655c1330e6d) (w 0x249c3e34cad8266 0x10a452487110d32 0x15040224caf8fa6 0x32ce51788409963)) (q (w 0x32d60a3809503ed 0x213415a813b1641 0x1822590c7650362 0x2c8437188410276) (w 0x2b8c42d86e710ea 0x32d429786f30cb2 0x182629786f310b6 0x208c11e81750569)))) (q (q (q (w 0x1d240f2854d0502 0x1b9c32186090e9a 0x14bc379885b0cb2 0x1d2c54f877a82eb) (w 0x14bc379865902ea 0x1de44a8879e82eb 0x5d43c787610c13 0x1bcc42d827504c2)) (q (w 0x6c45b141758a5e 0xad40a388248ef3 0xa04412c8231082 0x16ea54fc1e50a9a) (w 0x30b265ac56b096e 0x1bcc32c8c2d8362 0x3b44d04cb78a5e 0x15ac2dd84b5061e))) (q (q (w 0xe6c20b88830896 0x51c646444b8ea6 0x208c420823f056a 0x1e4c0f2854d0502) (w 0x1db452487649343 0x2c842458c209973 0x25440d881430f22 0x2c864d0839b1972)) (q (w 0x26843a946098c12 0x1f64524879c9843 0xa0422889b29977 0x32fe65a8566997b) (w 0x2a7c3994cc187aa 0x2a7e4d487470e5a 0x330e39d8a490e65 0x1cb439780b70ef1))))) (q (q (q (q (w 0x14a41b389a9077a 0x331629786f30cb2 0x1d125eecbdd03dd 0x33264d48cc79962) (w 0x1e3c3c68c190e61 0x50c601884c9997 0x2c12601c76d0b96 0x1c44a64ccd8852)) (q (w 0x28ca667cb1b0162 0x21345ab81f703ce 0x15c09f4a338286 0x1fc4a64cd1856a) (w 0x192c5ee407f83ce 0x48409785ca99a7 0x1cf403f8cd319ab 0x3366033864a99af))) (q (q (w 0x25340f781470be5 0x1bcc42d851906ca 0x17dc58d45f38a5e 0x14544a68bbd070e) (w 0x216c37386930a2e 0x2ef603f852f0de6 0x21d45de8bd30b95 0x216c03f8cd30dce)) (q (w 0x2aa25dec52f0de6 0x1725e9c69310e6 0x87c10589010192 0x240660486e680bb) (w 0x1e5a604c5470089 0x1143e14cdb89fa 0x1d7a66ec54117fe 0x4cc3974cdf994a)))) (q (q (q (w 0x338e15a81b119c3 0x31063ec8c410f99 0x9c412d8cdb0edd 0x2c843c04ce5983a) (w 0x3f2590c17504ea 0x24a41ca4ce7880a 0x1cc454f873899d3 0xf41874a9f8266)) (q (w 0x324c3ff80ed0202 0x98448982a3009e 0x24a46494ceb841e 0x33ac5908395872a) (w 0x21d432182e50736 0x189c42d86590dce 0xe944ef85330de6 0x33a41254b21819e))) (q (q (w 0x1cc466287389927 0x97c09983a50736 0xe6c5908a9f1926 0x216c32c86e70c86) (w 0xb944ef85330de6 0x5d41ca4b21874a 0x1d2c3a989a90e5a 0xe94172839b1642)) (q (w 0x2932067c20b019e 0x2aa458d813b0bf2 0x1b9c349842912e6 0x32dc3b54175850a) (w 0x2c86370876c872b 0x15e426a813b0979 0x17ec2fc8c230252 0x1b9c43a8129199e)))))) (q (q (q (q (q (w 0x9841ca4c239276 0xc5c2fd8b1a872b 0x2b8c649cb03097a 0xd7455481290276) (w 0x21d459088f90852 0x196440f8cb78d26 0xe5437386f30dd2 0x27641c34cc58a5e)) (q (w 0x10a41ae8c231276 0x33143a587530eaa 0x2f40c4820f04f6 0x308c5544ce9819e) (w 0x27cc3ca879319d7 0x1b9c34984fd0ef6 0x33b629786f30cb2 0x1b8c42086b3145d))) (q (q (w 0x1f0c3ca854d1046 0x216c37388750f06 0x324a517c52f0de6 0x2aa4677c1290276) (w 0x15e43c9851509aa 0x28bc2148a4911f2 0x207c37388750d26 0x2674678c52f0dd2)) (q (w 0xcc449d4cf3817a 0x33d63a687551492 0x33a60678ce919e6 0x2d9413088b701f9) (w 0x26c13085670b76 0x13f43bd48b7882e 0x32fa304ccb90c12 0x18225b2c41704ea)))) (q (q (q (w 0xec41b38529116e 0x196437388750c86 0x32fe379862710b6 0xb7c2148c230715) (w 0x32fc3a587510eaa 0x14cc373869316ca 0x2f467483b113be 0x1f0a5b2c0cf0a52)) (q (w 0x33a63c1873b1352 0x308c679c1330e61 0x14bc37386931552 0x33e66748cf78852) (w 0x33e467dc1330e71 0x15e426a8cee99f3 0x207c373887511f2 0x33be1ae84290dd2))) (q (q (w 0x2ef267ec1330e75 0x10a43978cff8262 0x57c0f38bbe9a03 0x21340998bbf83ee) (w 0x216c68081b10286 0x33cc29986f30c4e 0x1964671828519fa 0x1cda671c5330de6)) (q (w 0x340e0998d0185be 0x1b9c43a86931756 0xb7c2f983849757 0x10a405e87371a0b) (w 0x277c29986e70d26 0x33f46798d078266 0x2f467c83670762 0x2d946538b65019e))))) (q (q (q (q (w 0x12046608174819f 0x32e43ca879304ea 0x1b9c67888750502 0x2d96294852f19da) (w 0x182413a8cb51105 0x21d432c885b0c4e 0x14cc37386f30c86 0xd9c1d8841713be)) (q (w 0x182629480bd16ca 0x190c32c885b153d 0x2a7e29786e70de6 0x1d5a067c0cf0fd9) (w 0x15c15a4b658ef2 0x2a1c045813f0502 0x1dba65ac54d03ca 0x4fa5b2c18916ca))) (q (q (w 0x34260af8cc180aa 0x1b840a18ae3050a 0x2d943cb4d0b8362 0x1d5c05e80f3196a) (w 0x1bcc32c86e70c86 0x2d963f287851276 0x334c686cae319a9 0x2d94687c73d00fe)) (q (w 0x24ec379865910b6 0x33c3c287e50eae 0x9845f58cc4819f 0x2d946768cb896cb) (w 0x1b9c43a80bd197e 0x2aa43c94b659276 0x33c4140879513e6 0x1b9c34980bd0312)))) (q (q (q (w 0x14a445b8608997f 0x2d9465f80cf016e 0x24ec06780b70152 0x1e041d8877e8c13) (w 0x1a4c1c58aa905be 0x120421485330dce 0x1a4c5544b658f06 0x98449d844b0dce)) (q (w 0x18243aa8cf50852 0x2d405b80a90a52 0x338a225c7ed019e 0x33e41b383b113be) (w 0x4a45de4609817a 0x33a42148aa90e72 0x2ef649d86e70d26 0xd9c1d88d0719f9))) (q (q (w 0x13c0288bbc997f 0x32fc54f825f120a 0x182405a80a9017a 0x2d9406780b70896) (w 0x329c06780b70152 0x4cc3a340cf8896 0x33e22580cf0e8f 0x342c3cb81890edd)) (q (w 0x120405e80f3196a 0x1b9c321844b8eae 0x24ec37986270cb2 0x1bcc32c885b1a1e) (w 0x1e143f287571276 0x79434740cf819e 0x33c3d44a9f8a9a 0x33c65887ea819f))))))) (q (q (q (q (q (q (w 0x20c645897c96cb 0x145c2a1854513a6 0x1f0402283e517be 0x14bc3748b650ff2) (w 0x2d961d289df019e 0x1daa5decb571689 0xf645de8c8b8312 0x3084571812907d2)) (q (w 0x2d943e787cd13f2 0x196437386430736 0x1ba441e86f310b6 0x1dda5b2c0cf0a5e) (w 0x10a46114cb58312 0x2f465887d91882 0x14bc373869306ce 0x25f418c8c3a997f))) (q (q (w 0x1514188855d0106 0x2f7c24085170a86 0x1fe43ed804507ca 0x14bc374883d197e) (w 0x19e42fb8cce808b 0xfa41ec838709a2 0x10a42f981290c2a 0x1f343e1854113f2)) (q (w 0x20f437388750d26 0xe1a61dc52f0dd2 0x1f6421485f31846 0x308e29786e70d26) (w 0x1da465fc4291a09 0xf641f48bbd0eda 0x1ba441e8c2313f2 0x4a457186e70d26)))) (q (q (q (w 0x308e29786f30cb2 0x33163ec8cbf0f7d 0x293c671c4d10965 0x27ca676c541174e) (w 0x32f41ec8ced03a6 0x331449689f907d2 0x20f443a80f3017a 0x14bc37386930dd2)) (q (w 0x30ec1d88c2302e6 0x2d9405e80f3008a 0x6842394c23819e 0x12f40d5814f056a) (w 0x7c2158ccf0bf6 0x1f0416f83850712 0x1f3c24085f30762 0x2d940228c230fb6))) (q (q (w 0x20b434980f3017a 0x19cc37986590dce 0x116067852f0de2 0x2d1c3e0c5f9199d) (w 0x185416f84d10716 0xec43aa87510852 0x150465887530736 0x1143b0875f0252)) (q (w 0x1ba43498875107a 0x33c05e852f0dce 0xe6c6588780808b 0xf940ba4b658f1a) (w 0xd9458b8a4c9847 0xb7c1c2801f0716 0x308c3c083b10efe 0x1e0c2148bff050a))))) (q (q (q (q (w 0x1a4c43a867316ca 0x120449d86e70de2 0x1143c7874b0f1a 0x1f32022c0cf017a) (w 0x1d123c7c7391832 0x33b258bc42919fe 0x24b45b2c3e907b2 0x20f443a8b1713f2)) (q (w 0x1b9c21481290dd2 0x33f430481730a5e 0x33243c7839b017a 0x1cb460c875e8c13) (w 0x11466587470c12 0x6ec09f4045819e 0x112c3f24609856a 0x189c32c86e70c86))) (q (q (w 0x1acc66b852f0de6 0x1b9c379887510b6 0x1d5c3f185410a5e 0x33c02287850fca) (w 0x1e9465f87a0808b 0x32c43d1839b0762 0x306429786e70d26 0x1ec43a787a70f5e)) (q (w 0x2f406780450efa 0x33e0c48770808b 0x2602225c3b31915 0x248c04a85c1085a) (w 0x201c42681f703ce 0x194c26a805110ea 0x1b8461b804f0ca2 0x50c107827b0546)))) (q (q (q (w 0x244c0c487750362 0xe9c1cd87cb016e 0x69c44981868e9f 0x1c4c32c82b5024e) (w 0x22d42bb47a18502 0xb9405b87a11127 0xe941cd87cb192e 0x1e64140854d074e)) (q (w 0x22d464a8774916b 0x1f2c64b874f0f32 0x1d3e02283a70736 0x248c47c842d1805) (w 0x21d4403884d0a2e 0x30dc328865309aa 0x33c0b981b1056a 0xa8c027805104f6))) (q (q (w 0x22d61308913048a 0x21d440389231099 0x2f143ea4b178ca6 0x1e863b687a110c2) (w 0x1534524835d0bdd 0x9d43d045ef83ca 0x1e6464a85ef0eda 0x17be1b383bd116a)) (q (w 0x6c415a8b170ca1 0x1fa245acbeb0f43 0x1d3c02285ef0776 0x1f5c1d987c28bdf) (w 0x9841a383bc962f 0xd1c45a844a868f 0x2c5c214889b04c2 0x2cd404d80fc868f)))))) (q (q (q (q (q (w 0x3cc2a983bd18c6 0xecc610444b9136 0x191c11f80dd0896 0x2924389865910b6) (w 0x1e642a6828103ca 0x1d3c2f78b17068e 0x207c4c64347808a 0xecc39c444b900e)) (q (w 0x32a22f7c1330e86 0xd1e3f68759068e 0x192c43d83611331 0x32644c085cb028e) (w 0x1a3435981290276 0x27e437c86ff10ea 0x1fd43a7c54107ca 0x1d3c3ec487b8eba))) (q (q (w 0x22d617587ea8e9f 0x21ec1d3874f8e9e 0xd9c43d83a719be 0xfa41ec8b4490f7) (w 0x1e846508285131b 0x10a406681890eea 0x120c35e84d509a2 0x3361cd87d70eba)) (q (w 0x6243ba886f0f41 0x1f5c214875d019a 0x6c5a340cd8736 0x189c41e884d02be) (w 0x50c34d869510b6 0x205c37f8b468037 0xd9405881ef0bf2 0x6c1c2838b0a32)))) (q (q (q (w 0x6c40a187a1050a 0xe2a00dc4290a82 0x208c4208b4719b2 0x1c4442d883d0d32) (w 0x1e6452487130e16 0x13440998743019a 0x1f5c35e842905be 0x1ef41cd85410906)) (q (w 0x226c3ae87cb0fea 0x222c19b8456819b 0x1c0c094813b0d6a 0xcde21489f91682) (w 0x196442d86471341 0x6243cc8a490e26 0x1ce4268801b0ed6 0xb7c24181330d7a))) (q (q (w 0x2c5c3a987cd0f66 0x2f406683a70766 0xd1c3f6887b1136 0x2f12022c787008a) (w 0x285c41140cd84ea 0x1c0e1f98c9c868f 0x1163d480450fb9 0x19323d0c2151759)) (q (w 0x246c67e887b816e 0x96c0998cc29343 0x21d44d08383185e 0x268648d852f0dce) (w 0x327a5a0c87b0fad 0x2686022891b1342 0x114658887b0fb1 0x2d064d080451682))))) (q (q (q (q (w 0x2aa405488df19dd 0x2f449d86e70d26 0x1fd25e2c429042a 0x26845a08bc505d6) (w 0xe6c3e549a1808a 0x246c39f4b418fae 0x21ec0224bc58266 0x1cec137876c97ff)) (q (w 0xfa41ec83ed177a 0x1acc60e89c10252 0x1f643e18541013a 0x1ba443a883d17fe) (w 0x26845e2893b0dce 0x2d064d08b41008a 0x27045dec4d11319 0x222a601c7cd174e))) (q (q (w 0x12bc631c3d9003e 0x27042ab82df16ae 0x1e743c88cb90a82 0x29241c1825904de) (w 0x13441f48c629917 0x1cdc5d389c105be 0x322c09984290e8a 0xec404e89df183a)) (q (w 0x19cc57181291806 0x1bc443a8659107a 0x24ec37386f30dd2 0xfa44fc47378852) (w 0x7c4da81291116 0x1c4441e86730d32 0x26d63cc8a490e16 0x134426a85ef04b2)))) (q (q (q (w 0x120c35e82df183a 0x226c3e587bd013a 0x2f145a087370fea 0x33f22f7c0451342) (w 0x333239bc91b074e 0x292438886991a06 0x246c3d087990e6e 0xe9c3e947378776)) (q (w 0x1a6416f8ccc9137 0x292417587110f7e 0x268610a88bf0f32 0x26845a0c2eb1959) (w 0x1cde1dd87371136 0x26d24d0c91b19f5 0x1f3467d8215117e 0xb7c26884d51342))) (q (q (w 0x2c5c3d984830d7a 0xe9c1dd83b30e6e 0x17be02285ef0a52 0x17bc022891b194d) (w 0x1d7c5ff8ca48e6f 0x1cde2f783670e6e 0x329a4d0cbd90e19 0x2684524874d04b2)) (q (w 0x2743aa89df183a 0x1cdc3a9839b0762 0x337a39bc5ef008a 0x1c3452487990f42) (w 0xd7416f838510c6 0x1d543a887530852 0x1d741d383bb0766 0x17be02285ef0e6e))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,27179237380),(13,95044101763234542751137666468507906432685735321870360),(15,99135754568056224639950865),(23,75264524615074624495222936),(24,65289373785574159936569488),(25,17946403570428333224464582416668008473),(26,8117522257817988202537),(32,66498447197157976588845200),(33,66498742336053757327908905),(34,628941247809623316968261230710),(35,222654191878160),(46,544759208448099456751573901465),(53,1020100978902165366639656509456),(55,405371247342608407),(58,130869245464505973024653331),(63,545000429654876179),(69,11585104753182225350687),(75,83418980773062377245679634),(82,53199119199509666771501109),(83,98966516703317),(85,2576168112700828914875934930616368),(92,9372067508911399936200),(102,1139547611097047197),(103,12550643756),(120,66498963705999737104867468),(129,1715922041267961924),(133,93089686425772099390013444),(138,117658147291287),(147,1441214007528112169),(159,3541982044229646614544),(160,309517956481406796339882475536),(166,1711436583582261277),(183,10920972448372451778596),(186,513166913265637371332120454763206068920344),(196,12550774941),(197,102815948316796),(198,4612235504314728464413),(214,139100368830492),(217,89464347776934416151093256),(223,13909417055807806881854),(226,97318390276254),(228,132503030833310),(229,7121298997548036726937),(231,132504104607902),(233,117110539133085),(245,1769946542883889170),(262,104465953972377),(276,117110136447129),(288,572025880273657885),(294,1148535565274251415),(325,3136185199805159628821),(326,841897152915563688474618003460),(329,106115691405456),(330,153388986351692),(332,12953575568),(335,124826276785104381853261853),(340,140200551866512),(341,1148557009912299708),(351,66800973817955370804969525),(365,8560262144282467025032),(369,136904298930375),(373,572025878663061589),(381,999917328266346633),(387,1153060609002537133),(389,136901345779869),(392,544986138285875268),(395,1531270608053706772),(397,12953551029),(401,126941195970631135958433804),(402,1121515067961442473),(404,118761551626388),(408,3137913),(409,71334740861516989100040349),(411,172884213976857684588979751622333895811118),(415,1157562001888378944),(419,36876591299175193877299236),(421,9445746396616225038537),(436,314473646569911886701293961296),(438,12544200348022960922697),(441,12544348970109400285204),(442,56494339996465087726966928866201993232),(448,9335174021313602289812),(454,974901),(458,42041135700575502930511066541958111273),(462,1153061708514386064),(479,16644751479),(485,124826092304153396034289690),(493,12987079838376621899805),(499,4464440857750923452452),(507,32040076413534074370097180),(525,1769972930760245291),(526,1148536114828918928),(527,3320549056651515281412),(528,1693419988264558633),(530,32040113316027771239383056),(546,12102005421855090458632),(549,1878051627853062164),(591,15237560104519016996906),(601,4132561623150479638572),(606,220455168622608),(610,37783433377475084706750505),(612,1157565308946219104),(617,1148554809278431447),(622,77380624486820779138613422),(625,126941897095542867908812885),(629,1765464384605634590),(636,1148550411768570033),(638,11806488200064876781609),(641,940872212958121492495670321182),(647,1157565307067269232),(653,1909593320133902386),(671,9445854489603344892057),(700,1720444884026638398),(701,1878047778421514265),(707,1121528813467541688),(728,141303418986592),(734,198180376320032772),(735,427414925790639929054041969334664504246290),(736,26373931012),(737,986392784616775837),(738,26642366468),(739,26910801924),(740,1148554808674230453),(741,217706389553168),(742,27447672836),(743,102766701459479113979428884),(744,292183169190877664491053121606),(745,3481897),(746,3514709),(747,3547417),(749,3252489),(750,22971287808256118655918084),(751,3219725),(753,213858098855952),(754,116558433525781),(755,1556503),(756,169882935853115),(757,128453054356550356233445418),(758,224853215133712),(759,42207532663246308626862509191099850817),(760,1945622117152866354),(761,2454463742188359474492970235035672),(762,3252501),(764,3252503),(766,3350807),(768,3449113),(769,3514649),(770,167678610489360),(771,3219739),(772,6490608777303409500866889977659416),(774,4612100396326310027289),(775,1121528812662235320),(776,4612235516959112183844),(778,14093884496544365551703),(780,3252517),(782,207187575708991492),(783,3252519),(785,3449129),(786,2531625),(787,3547433),(788,37783433377478385121165360),(789,38388006967750141965828144),(790,2531629),(791,3481901),(792,3547437),(793,106114751766686),(794,1544801750316892210),(796,4612231004563391750185),(797,111225344855152483302449200),(800,14021056788618216644628),(801,3383611),(802,3137851),(803,3547451),(805,1787958191875989522),(806,12147957910),(807,4464440851152175808532),(812,3547457),(813,3219821),(815,3252549),(816,1387141124380139545),(818,215510050996295),(819,9445818456959042101453),(823,3449161),(824,3481929),(825,3514697),(827,3911115109379162546180),(828,216061149134924),(829,1148550409084141744),(830,7932969250889412313261),(831,1724943535851765830),(832,224307486343244),(833,3481969),(837,1697907642758242324),(838,3449173),(839,1860053724232826930),(841,3383639),(843,1121528813467279513),(844,3514711),(846,1783634368037486621),(847,56494705077362980072706904352641679376),(850,14462814860124271362078),(853,130306423758996),(857,1720444884831707183),(858,3514721),(859,218256615301124),(860,1860051524672880710),(862,4685968447862351781961),(863,8892235963820397437068),(864,139104932790465),(865,990910679573168328),(866,869299194305028249),(867,106115422855321),(868,32039854976017055135023120),(870,102815948415129),(871,13614269152277721628763),(873,8519557858111279840966143252086832),(874,7646782895129943963369342866276398),(875,37783101318059661837344798),(877,4612235522459287830578),(878,9408924968811891458193),(879,10957874945921974403120),(880,1441187619047579689),(881,14093884494344469569567),(882,1819512526661320747),(885,25233924183),(886,3910916933401425625092),(890,136904768684213),(891,1387155418031472665),(893,118761685827679),(894,1445684620799877161),(897,572025877857476637),(899,1531274456545263635),(900,89464679944432381115793433),(903,342313158729416708),(912,38387305919409498479771664),(914,1148557007496159389),(922,1153060607526142109),(931,1144000075715584065),(935,5111697096844783730854133361975337),(947,1139514621720625180),(956,1441234348493086761),(967,76170148757840259835502676),(976,139100771754137),(992,119990352240271678402396183),(1017,1144046261109710960),(1021,1441214007528112173),(1022,16107118697),(1023,16980353181),(1024,1153061708514181295),(1025,7261394825205866711036779169038352),(1026,71334740879533037481164940),(1027,3416373),(1028,3088693),(1029,25569468534),(1030,3121529),(1031,209465086230632),(1032,4612235524110300315752),(1033,77380144857964064948953233),(1034,208915598770235),(1035,3449141),(1036,477431043624943620),(1037,12617949205),(1038,140754468741308),(1039,3416405),(1040,16980353237),(1041,169328750534692),(1042,3568546677595504933232791226105534925962100777),(1043,1697919186288230441),(1044,17114292374),(1045,12147957908),(1046,3383655),(1047,1148554810351853737),(1048,140754200363189),(1049,117110337872025),(1050,14295670937),(1051,9445818456959444811921),(1052,1153058408100200601),(1053,140754200207513),(1054,3416445),(1055,3121473),(1056,169328750534676),(1057,3121461),(1058,37783433354950488090910740),(1059,103366442524693),(1060,169882667630696),(1061,140754200232129),(1062,1387137825644060713),(1063,3136315816840481808389),(1064,117110606307485),(1065,628948502212983106156177522728),(1066,1693419988264230953),(1067,1711436586065502237),(1068,563000536660877337),(1069,3547445),(1070,123709890855069),(1071,1117024660258422889),(1072,1720444884227727419),(1073,3449175),(1074,6788973838406708289621),(1075,1139540462392541341),(1076,1860051524672880678),(1077,3449209),(1078,12752191511),(1079,1507391),(1080,3137895),(1081,1507351),(1082,3383679),(1083,11585253403306211369010),(1084,4685968426419525935152),(1085,14429888665),(1086,16019964395016545544323088),(1087,37783433354953239219109968),(1088,1121523864859771033),(1089,1153060607123488925),(1090,1013428677709635732),(1091,14362804376),(1092,16711590036),(1093,3911115109377417396240),(1094,1153058408234655928),(1095,1121499123700572329),(1096,140754200232117),(1097,945851177082421079301335990334),(1098,977391630326628438),(1099,56494705102122083385215507311068676116),(1100,206716307161201),(1101,136903761535062),(1102,833258850064728116),(1103,72846340934460285912662152),(1104,3088753),(1105,106115221594285),(1106,3219755),(1107,38387564029691549584793636),(1108,139103322218700),(1109,1531271707766587412),(1110,139101174431925),(1111,563017031751745628),(1112,106114751733918),(1113,37783433354926297895436300),(1114,1134976931596001365),(1115,5152358511949068606926017791238297),(1116,1148557006153941176),(1117,1139547609419489464),(1118,11342651542),(1119,842274297536028825),(1120,208915598639163),(1121,36574175336292354722398233),(1122,102816686530710),(1123,1148550412170936464),(1124,136904768684201),(1125,1121520015763742889),(1126,139100570427565),(1127,140754468577477),(1128,8892375579808234807432),(1129,176475173322772),(1130,139100369035412),(1131,140200283406486),(1132,1148554809278390470),(1133,106115422945430),(1134,1139547610493231288),(1135,12349259839),(1136,1139529467276009620),(1137,1153060607593291933),(1138,1153060607123529885),(1139,1121515067961417897),(1140,1153060607593193629),(1141,1153060607928795293),(1142,92366560567345),(1143,742854090684827965437199548428),(1144,1153058407294771353),(1145,102816686661782),(1146,1153060607593242781),(1147,846777897163399321),(1148,14093884496543493054526),(1149,1139529467276009625),(1150,1153061707440644286),(1151,1148557008301646014),(1152,13909417057455664980030),(1153,563016479579480093),(1154,12617998511),(1155,103366643662992),(1156,7969898764534040174740),(1157,139100570427549),(1158,139100369002653),(1159,12617949353),(1160,13577375657532561563721),(1161,103366643671197),(1162,208915598639155),(1163,1139543211976917165),(1164,6896326306411387140988765131210772),(1165,139100368904345),(1166,4612235510914080219156),(1167,206716306792489),(1168,25235013753),(1169,1720444882952634419),(1170,11585127269531094761514),(1171,12618104422856248696854),(1172,139653010940059),(1173,4686035995256739479588),(1174,208915733127276),(1175,9445872508950931800237),(1176,14093884491595690729534),(1177,206716709838952),(1178,139104396091610),(1179,1121528813467664583),(1180,132503030800542),(1181,25233973369),(1182,1153060607593291957),(1183,563017031751663657),(1184,4648863265240255807504),(1185,106115490078874),(1186,1387155418031357977),(1187,1139531116543770772),(1188,207261499015204),(1189,209461327675440),(1190,545000429655048212),(1191,14429913241),(1192,1387141124380270633),(1193,1139543211641413805),(1194,119859250946199),(1195,3137865),(1196,89464347790447414392070149),(1197,544992733073653780),(1198,206716307161161),(1199,25233924169),(1200,12544168821175362166809),(1201,118210252054681),(1202,1153058408905482393),(1203,140754200305817),(1204,1153058408234418329),(1205,1153058408234492057),(1206,118210252177561),(1207,118761685827737),(1208,217710416576588),(1209,4464580490782332067860),(1210,29017208385604198326321168),(1211,122610177753243),(1212,1531277205727518740),(1213,959370087072440477),(1214,4464643547771903033380),(1215,1153058408100274329),(1216,215507366297616),(1217,309519165960714326864380141609),(1218,37783433377477285340905520),(1219,1153058408905760952),(1220,4612235508165166907412),(1221,37783433354950489835978772),(1222,37782843009601083642593310),(1223,1720444884832100414),(1224,101167217877149),(1225,1860056473280585790),(1226,1531291499445788692),(1227,572019279445581872),(1228,12544348973407935283220),(1229,117110941851805),(1230,1228863),(1231,563017031751663720),(1232,210564597858408),(1233,136905372737737),(1234,1711437685778554909),(1235,1711436584387567645),(1236,4464643543925759844381),(1237,3394583760614417907732),(1238,26105495556),(1239,8117414164280441471121),(1240,206716307046487),(1241,14093884498194169839678),(1243,1387141124380196884),(1244,118761685434463),(1245,131949784834093),(1246,563016480049242132),(1247,66526023950356),(1248,69827377963100),(1249,61147063951932887628704169165414842398),(1250,17047404663),(1251,17114341557),(1252,7674638261116592070796),(1253,12550865071),(1254,12618104419007823659030),(1255,106115624067225),(1256,1878069770264944708),(1257,1697925785170124868),(1258,1387155418434150425),(1259,563016481794523228),(1260,3088727),(1261,17114325136),(1262,140754602934416),(1264,1148554810352214231),(1265,92362533871653),(1266,12618577332155284381778),(1267,15906611418),(1268,77380144830936419401334960),(1269,102761830983060319459549189),(1270,972895729361297556),(1271,1148554809278390456),(1272,1531274456680013844),(1273,9371954913421210411066),(1274,209460522156052),(1275,972861642219094025),(1276,208915733127260),(1277,1387155418434150429),(1278,4612235508163019046932),(1279,1153045214429700177),(1280,2361390423512235311120),(1281,38387305910397901178519568),(1282,17114300603),(1283,66524010659860),(1284,990894733969825940),(1285,25233924209),(1286,4686022496003534864425),(1287,572019279445581865),(1288,119997251173936459480899609),(1289,1693423287000768553),(1290,12752068761),(1291,1391679362986295346),(1292,14429962393),(1293,36876591299175193877299220),(1294,1148550411231879358),(1295,1153061707440677054),(1296,1153061707172241598),(1297,572025880273846364),(1298,36574359943368872475140116),(1299,106115624018070),(1300,2580789),(1301,563016481794523195),(1302,131949516365865),(1303,291316934399185508076493466910245566029865),(1304,1837526928593756245),(1305,7708078258234087215087476103553065),(1306,16711647413),(1307,14093884482798926413883),(1308,11585104751532957933594),(1309,1153027620096901293),(1310,140754200363201),(1311,123155771826201),(1312,94561557094437),(1313,238056615977008),(1314,1261090910469521416),(1315,1261109062880403464),(1316,14093884482798926438459),(1317,1950159805868089352),(1318,1783495275789672464),(1319,1720444884832100446),(1320,10469515289),(1321,1139514621720797209),(1322,136903762042976),(1323,1153058406758056109),(1324,408356786708674301568382375699105685045252),(1325,1720497661725851761),(1326,3023157),(1327,9445818439365111021726),(1328,1720480069539733563),(1329,136902151151789),(1330,1121518367436087494),(1331,1153054008711545016),(1332,1153060605781278893),(1333,115457101795695840444555323),(1334,14093884494345543311407),(1335,216059739316245),(1336,3542063117819166556176),(1337,1720444884832141343),(1338,9445872496856035664072),(1339,13577375657532561621040),(1340,1148557009912266936),(1341,3578875532376864342020),(1342,1531276106215890964),(1343,1139547610023633084),(1344,866660789736636187310775582740),(1345,111225861386506744799698985),(1346,4685765763333829558276),(1347,1441187618846269481),(1348,314456417347583799656418942992),(1349,12953542840),(1350,1008905276939993113),(1351,13909394535608566325298),(1352,162182595911698),(1353,13577375657532292988976),(1354,3911115109377887330308),(1355,12987016787982040080461),(1356,140754468315293),(1357,11806488226453558616105),(1358,1153027620231151665),(1359,15237582626913455136821),(1360,139100905971740),(1361,139104127500400),(1362,12886179865),(1363,9445818456959444811977),(1364,12618117933655130808342),(1365,14094316844858177667134),(1366,1148557009912447166),(1367,285877394561786718474769175353450126205365024633028624),(1368,15054074455645969932308),(1369,49851485797593561216010795713260814340),(1370,6085386431465328322524682710548484),(1371,1783461189653872665),(1372,140202833862860),(1373,1153054008711545013),(1374,141304358969440),(1375,6346436628220253446184),(1376,8117522257819062173820),(1377,309517049787042101860742971408),(1378,33551713289879779272802320),(1379,14020088513050473832525),(1380,96725429056286153989496857),(1381,117659892261016),(1382,1153058408905744568),(1383,93393688858179925933588505),(1384,115457101795695841719967806),(1385,141303418437728),(1386,141295700803680),(1387,8264992624863697272860),(1388,8855288435223476666396),(1389,32039854976030249744318489),(1390,1153061708447359191),(1391,1445702213187289113),(1392,572025880273756245),(1393,1441221704109383721),(1394,596745435989486164342141878325),(1395,2576175540340474227751786383613974),(1396,123153691680853),(1397,3136153674607835127824),(1398,35666780080896418228256788),(1399,292183169190855145392598917140),(1400,140754468438109),(1401,1153058408100339905),(1402,1153060607526346940),(1403,1153058409979388057),(1404,14093884494345342271579),(1405,1139531116745236628),(1406,101166412267569),(1407,210560839303216),(1408,1724940784052453417),(1409,4686026979260921790480),(1410,12618104422856248696902),(1411,14093884496544566878295),(1412,89464347812967062064930824),(1413,9445872500154570547400),(1414,1769983380147675229),(1415,4686036006805303001136),(1416,77682892871232035357130921),(1417,118761685844121),(1418,13208440778807485202502),(1420,12101573066945483841544),(1421,1252017190694215701),(1422,1121514518205628585),(1423,15237582629114894729310),(1424,96721961550300300934889513),(1425,262472608100405038008898928656),(1426,141303955193920),(1427,1788098380413870100),(1428,38387564236874176417480720),(1429,208915598811243),(1430,3579060210200035606557),(1431,1121513418694000809),(1432,38387305887873854989656080),(1433,16711663797),(1434,6490997545788787330584058949804073),(1435,93089243672380336876158980),(1436,1788098380413829145),(1437,1878219301228675097),(1438,118761551200349),(1439,140754200436905),(1440,76168082591883120215760961),(1441,1148554808472903833),(1442,32040113293503725050380318),(1443,14611532742964030554209),(1444,208915598630941),(1445,208915598680155),(1446,1148554810351878313),(1447,16711868569),(1448,1013428677709832349),(1449,12618104422856248598550),(1450,136904835653801),(1451,208915598762029),(1452,1121517267924459668),(1453,1121523864994226360),(1454,1697921938087542854),(1455,206716307161129),(1456,25233924137),(1457,175931927306288),(1458,7748194943148202374041923538886700),(1459,1387137825643929619),(1460,1612353544764399663),(1461,118211795796121),(1462,972870438916137096),(1463,176479736864788),(1464,14020912673430140526628),(1465,572025880273846376),(1466,4612231007312170688537),(1467,119309360898197),(1468,544992733073653796),(1469,114860497212369227316109332),(1470,15385147566806989709348),(1471,12544348967910376710164),(1472,37782326446705131743641620),(1473,115459204850625982581620830),(1474,828761848849604756),(1475,75262310564391227646206037),(1476,1148557009912398008),(1477,1157562001754292288),(1478,105564659916849),(1479,9482747966750479745108),(1480,17114292408),(1481,4612235504316674449433),(1482,842274297536028820),(1483,9187433411344698343468),(1484,12483272827),(1485,1711437685778685997),(1486,9335016377732713349272),(1487,17114267823),(1488,14020376775865171681388),(1489,1013431976647172250),(1490,99517144957015),(1491,14093884498194169970782),(1492,1008923977697976433),(1493,933467241668113620214884081726),(1494,139100771778741),(1495,572019281593294921),(1496,14362804249),(1497,138546049294381),(1498,563003285439946777),(1499,963840146829746249),(1500,1139532766213791901),(1501,4612235505416387403796),(1502,314474553005963631645115662366),(1503,419277059592018817600697519178545453301784),(1504,9445854494552153850025),(1505,1144036915731415198),(1506,1139510221795500097),(1507,119695462494940364351602718),(1508,139104126631980),(1509,12953542825),(1510,1860047126223577158),(1511,3173047162755119988752),(1512,15975348768584749056008),(1513,15237839333742288232533),(1514,1787958192547143717),(1515,113945870734168820793319450),(1517,9335047913369357680668),(1518,1788098380413829149),(1519,1878069770264682516),(1520,208915598860396),(1521,9482639858369324580908),(1522,140754468577468),(1523,1148557009912176828),(1524,131954817966121),(1525,12617998399),(1526,16107503721),(1527,115461271021070226872057908),(1528,1139531666635063469),(1529,16711688379),(1530,76775644991600613758001216),(1531,139652339499127),(1532,119858378547341),(1533,136902151209141),(1534,109962437992553),(1535,628941247809726906356760518774),(1536,945862966101815997614869110846),(1538,8855247895676850700337),(1539,136904768356521),(1540,4612231018859996028987),(1541,544997681681383465),(1542,90673421260580225223573545),(1543,262470491963639807555798409246),(1544,21542936694),(1545,1153027620096925880),(1546,106115020071065),(1547,1153060608667033787),(1548,572025880273756189),(1549,1842025578270933022),(1551,103366241001625),(1552,435613608105142891903751753851597599809589),(1553,513166913346809101823867491154679795539992),(1554,1139513522411446420),(1555,139100973129909),(1556,9445872506202488266909),(1557,545000430460452912),(1558,11806762986712758329385),(1559,12617949337),(1560,1387137825308483604),(1561,108203546859985970372591679),(1562,12618253054838561235014),(1563,314470017836881974026100383785),(1564,1153058407294967961),(1565,23021037256278514836236828204234588438233350373400),(1566,139100973129885),(1567,117110606307481),(1568,6937208070914024457543753111707670),(1569,544992733476331540),(1570,1711436586065731629),(1571,12953551035),(1572,1711436585461456925),(1573,99517413433497),(1574,1711436585461579853),(1575,12618104422856248672329),(1576,38388006967750141697073197),(1577,589438353893290395652807965889937373880370),(1578,11806425173862436577342),(1579,477897147441417632216276009013),(1580,12953567401),(1581,990910679572783257),(1582,139100369035433),(1583,1139547610023657656),(1584,1139547610023649464),(1586,74960485221614209822032022),(1587,1842001386330562564),(1588,136903493492905),(1589,1153060607123480733),(1590,1121520016703168665),(1591,940872212958121492494395097104),(1592,905319193217540233),(1593,15032918041),(1594,7969898764532966391953),(1595,11611119674),(1596,94569274712101),(1597,136903762026592),(1598,1139528917520195737),(1599,141303955308640),(1600,12102005421855090442248),(1601,1153058408301600921),(1602,90673605782061409068417053),(1603,1008898679870128153),(1604,1135030259721707545),(1606,52174673528709608358139667354122100740),(1607,14429790361),(1608,1144031967324332116),(1609,56494765991437530723899210023485759504),(1610,4685765761137155350569),(1613,337595336361280376985632441838610443411497),(1615,1116978477548707905),(1617,1139547611097530552),(1619,756690505815302184),(1620,10469777473),(1621,900805693891215425),(1622,1134992876326625345),(1623,529902414568586805812016930838),(1624,4686036011204020543573),(1625,51177245441920269218865595930605035550),(1626,1135009920971669548),(1627,37728802575884671778644080720965974061140987420696),(1629,945862360236710454566627057729),(1630,945824578021020791015201054779),(1632,3541982044229646614537),(1635,623968932592814624241806385180),(1636,623968932592814624241806385205),(1638,103367843581523604846321734),(1639,84024809106736460454887447),(1640,792310641760670105085552066584),(1641,14648101932350423932946),(1642,217707664752669),(1645,792349331851302600522772881449),(1646,7748410371009506720292057096396862),(1647,76170222797040674197479464),(1648,774704904324784172),(1649,38387527343396475298742316),(1650,53174251835678205927327755316157227049),(1651,9335038892980057620628),(1652,529902416524112827608766095446),(1653,465527381896740648768421787346750532919320),(1654,7748194943148202374040274002870316),(1655,7646782886666319478383227676327959),(1657,810733701343748148),(1658,529894558063432870359497973800),(1659,29910794275532121139320225378190499864),(1661,954848889419759681),(1662,963856088674517057),(1664,900805693220118556),(1665,7379400244357843443777),(1668,49183545452339663421078462234458554392),(1669,435610613670768815328968427508578063187992),(1670,14611262528082074214429)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076739,get4 s2076739 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076739 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dbc0d888df0569 0x85467280c9119a 0xfcc60f873c8e6f 0x336a4dac83d13f2) (w 0x1cf44da8ad704b2 0x1ba441e89f907e6 0x1bcc32c87370fc6 0x1cde3f084810a66)) (q (w 0x85439b88330f89 0x17be2f78757008a 0x1cde44480c90c99 0x17be3d485ef008a) (w 0x1e7a3f1c91b0e8d 0x8542ac8547172a 0x120429986e9107a 0x1dc3a387f90ec2))) (q (q (w 0x1f8c3fc83e51332 0x1145ff87db06ba 0x1f9429986e9103e 0x1d843fb84810f62) (w 0x20cc3e747478bde 0x17bc02282150e8e 0x29aa022c0450e6e 0x6fc29745ef8a9a)) (q (w 0xd9c64783bc837f 0x1acc26887208e6f 0x1cdc02247218aea 0x1d1e28a88928e6f) (w 0xad23d8c8bd0089 0x24e40b247e396de 0xb43fbc4910fcb 0x15242a58b308ff3)))) (q (q (q (w 0x293c54b85791127 0x2aa43fc87d50996 0x1bc434988750d6a 0x1e524dac0510dce) (w 0x13c55489cb0bde 0x21d4349821f136a 0x2bf436949b58dce 0x11e443784cb043e)) (q (w 0xb410f87f90faa 0x21ac43a89b50852 0x14ba369c52f0dce 0x1b4a4dacaa913b2) (w 0x2d41d286d38152 0x277e02287370f62 0x24c45278a971125 0x10a402887f90fde))) (q (q (w 0x29243cc8261120e 0x1a4c43186af0e1a 0x10a409989270e86 0x2a405a89df112a) (w 0x11410f87370f62 0x26a4175878c8d5f 0x1cde1b38ce9198e 0x258a3fcccb10fb1)) (q (w 0xdb4390490784f6 0x4ec48389b30e8e 0xb943de88750d1a 0x225437c86ff016e) (w 0xf9417589f90fae 0x1abc4ef87f50a82 0x2314027436d808a 0x11fc4d08a488d5f))))) (q (q (q (q (w 0x1c863bf877b0f06 0x87c47980270d5d 0x1abe10f80d181a2 0x34610f809b01a1) (w 0x196411f8c8d0569 0x153437386f30c86 0x1d1e00881e50502 0x16ec27f84fb02cd)) (q (w 0x105c13088830ad6 0x15341c3879482cf 0x2d4c3ca44178a2a 0x105c2bb82810f22) (w 0x14bc373869310ea 0x25343a3897c882f 0x1ed40f2847f0a5e 0x105c4f984290f06))) (q (q (w 0x33f4681838a89f7 0x13fe29786e70d26 0x59c27f842919f9 0x1f220b3c3bd09f6) (w 0xe1c28a8a4f0fee 0x14bc373869310ea 0x59c1d887c30852 0x2a405b80b50196)) (q (w 0xdb4022821f0f62 0xf64268829482cf 0x27e45d38ccf063a 0x20f465d8129125a) (w 0x14bc37386e910ea 0x1efa14ac4170e42 0xe1426882df168e 0x253428b85190c2a)))) (q (q (q (w 0x333c2fc86af00ee 0x21d441e812919fa 0x14bc37386e90d26 0x34427f80bd19e6) (w 0x2d12068c0bd052a 0x2e9c359812909a2 0x1b9c1f483d910ea 0x10a42a0852f1382)) (q (w 0xef63e187cd052b 0x2ef21d2c3a50762 0x27045d386b30252 0x25a20bc7d90a82) (w 0x2d1c4be895b0bea 0x15cc3df84d108d2 0x146428a836505be 0x21d420b83870716))) (q (q (w 0x1b9c34986e9107a 0x27641c540978a5e 0x1e0c23f82df0a56 0x13fc07980970efe) (w 0x1f6422889c0812f 0x2a405b80970852 0x2f40b383a50f62 0x134430a416786da)) (q (w 0xe960a485c486db 0x1fa20c9c19308e9 0x14545c1416782ce 0x1ea220bc693070a) (w 0x87c5d6416782ce 0x13fe45f879c88d3 0x3263d880c903fd 0x59e0b38045043e)))))) (q (q (q (q (q (w 0x58220bc875082d 0x132c3ef85f59272 0x1edc23f82df179a 0x1f443f0852f0dce) (w 0x15c0d4813e8d5f 0x1dbc4378721856a 0x196410f80bd0d9a 0x3cc3d3852f0de6)) (q (w 0xa043598cd08f23 0x3cc3c887970a9a 0x19643738875017a 0x1e463d3852f0de6) (w 0x5435985c519a9 0x25340fb85cf0a2e 0x1e4439e809300fe 0xec43e28aa90862))) (q (q (w 0x2d406587d10d5e 0x207c45e80a9016e 0x1ba4349887510b6 0x1e1429786e70de6) (w 0x1e9c3f08045043e 0x11410f80c902ce 0x59e5d487e68193 0x59a2e7c09315dd)) (q (w 0x2c8c2e846af891e 0xb7c02e83d50252 0x24e460087bb04c2 0x152c26a86af02ca) (w 0x23e449885790a92 0x32c1dd83a704f6 0x272c027805106ba 0x218c3868a490f32)))) (q (q (q (w 0x87c0548429124e 0x17610f8207016a 0x1f240b2c48f0fc9 0x226c02e87b3175e) (w 0xecc1dd8045043e 0x1ec406580b50192 0x4cc5d7874080bb 0x1abe24785d19956)) (q (w 0xbac2e88ca31959 0x87c44d86af19f6 0x11402e83b30776 0x5945fa405d8192) (w 0x2d4065805d0f4a 0xe9c022821f0f62 0x2222022c0c90776 0x280c527405d96ee))) (q (q (w 0x32e23d8b148193 0x582022c0450fb9 0x19c1c441c5838a 0x203c2ac406786ca) (w 0x11602287ec8ba3 0x34a357c4cb0d71 0x25ba35cc045016e 0x11458986b905fa)) (q (w 0x1e9e16e896e8f23 0x1d943cd84b70a0d 0x1e7424086e10d5e 0x196442d88230e9a) (w 0x14bc65886e70de6 0x142c25b85b68f63 0x229c3ba87ef0a0e 0x1ec43ae8799192a))))) (q (q (q (q (w 0x9ec0d181a50546 0xe4c63882f9041e 0x15e23d8c0b7008a 0x2fb4265846d10e2) (w 0x3f40c185070fce 0x24a422483cd01f6 0x69417d8c790846 0xbe4107827b0346)) (q (w 0x2dc1c98c710f62 0x60e0228b130d72 0x47e107811f0721 0x2dc3c887a70306) (w 0x26a439f4183808a 0x1020c1c183193e 0x12d42af8561096e 0x69428585070b6e))) (q (q (w 0x31c417c820f0346 0x1e24069802905fa 0x12041c982dd0d5e 0x1e2c29786e70e96) (w 0x1145898215016e 0x11405b8183023e 0x10610a818319e6 0x1e5208fc99d1641)) (q (w 0x1043e941838502 0x6ec3e08a4c8083 0x267467741a3850a 0x1a4c2148aa9034b) (w 0x6ee05e852f0dce 0x10217ccc7101a5 0x2c6c14641bb8376 0x28c44b885fd0cbe)))) (q (q (q (w 0x51c23585730a92 0xb7c214815f02ba 0xa361eb83e30902 0x154649836d1115) (w 0x68c1f183d7051a 0x1204142828302ea 0x189c43a835d19de 0x2aa4374881f0de6)) (q (w 0x1b9c3498ccd0852 0x1ac3ba41758a5e 0xb7c66681850d26 0xa402d80610f7a) (w 0xa8c027805101a6 0xd9c3ae8c9b054a 0x32cc411405b8f16 0x196442d8ae30252))) (q (q (w 0x83a030ca490e26 0x1e2c030879900b6 0x85402281bb0eba 0x33dc64f405b8082) (w 0x10410a80bd00b6 0x1e6459a824480b7 0x29243fa875d0e86 0x1c3409982eb0a5e)) (q (w 0x1a4c43186590dce 0x2a410183870d36 0x104214835d00b6 0x16e4dc85768083) (w 0x196442d86471049 0x1043d4418583ca 0x145c63c81f28083 0x9ec0c4805b0347))))))) (q (q (q (q (q (q (w 0x216c3738875041e 0x47a0ddc52f0de6 0x1dc02281bb0312 0x1bcc32c8041018e) (w 0x29c05e81750a5e 0x1b22053c2150082 0x14542a48471062e 0xb74094813b00b6)) (q (w 0x20b4107827b0726 0x207c4bc86e710ea 0x47e240852f0dd2 0x83c08f827b196d) (w 0x1dc02280bd0312 0x1bcc32c86e7018e 0x33cc29786e9103e 0x29e10a8041014e))) (q (q (w 0x9ec2bb84510d15 0x1cb40c4820f0346 0x1dc053874b1352 0x1b9c43a8041018e) (w 0x85429786f310b6 0x47e4208798814f 0x14bc379885b00ee 0x15dc4dc87828347)) (q (w 0x1dec2a682811492 0x1b9c43a80a70346 0x31c10a80450a5e 0x19543bc40a78082) (w 0x1dd40a181f7102e 0x327c0d1c0770312 0x1e2c3ae8041018e 0x16a0ddc215014e)))) (q (q (q (w 0x1840c287d70e26 0x6ec3cc854d0502 0x114053875d0f16 0x1ea402080c7042a) (w 0x23ec0c483948083 0x26e4676405b808a 0x270449f831d07b2 0x1b9c43a87770a82)) (q (w 0x1bcc32c877916c2 0x10a45b240a796c2 0x1db42a089c1127e 0x2d8437388750eee) (w 0x50c4fb815e818f 0x29c06341bb8362 0x2d8437986270376 0x29e02281890902))) (q (q (w 0xb9202dc04100b6 0x83c152839305f2 0xa36670825f120a 0x9ec15282f91755) (w 0x11467e820f054b 0xa34670825f120a 0x2d8437986270376 0xa3602d80450902)) (q (w 0x1b9c43a89b31959 0xe44211899d05bb 0x10a467642f996c2 0xc741ec82f90e76) (w 0x1d142a0893f13f2 0x6ec02d828d0266 0x1b9c43a8481008a 0x1ba441e86f30c4e))))) (q (q (q (q (w 0x2efc426405b96c2 0x31a0ddc1b10286 0x31e61d81bb03a6 0x189c42d8481017a) (w 0x30f40798b610de6 0xe1c09985f283a7 0x1b9c3498cfd0852 0xe1a146c0a916c2)) (q (w 0x74c14642f98be6 0x2f402d80b70406 0x6ec3b5405b8082 0x2f4079809b0312) (w 0x216c3138ca903a7 0x80e2408b610de6 0x16e3ac804100b6 0x1e1a146c2950f19))) (q (q (w 0x308202dc21500b6 0x216c32c86e70c86 0xbdc06942fb8de6 0x34e1c982e506fa) (w 0x2d8417d88fb1951 0x16c020804505ef 0x1d4c0698cf486db 0x16c020804506da)) (q (w 0xbde17b8cf486db 0x104022836d016e 0xa543ca436d80b6 0x21d465d89f9197a) (w 0xdf6374883d0dce 0xdf4069c0b701a5 0xf5e0228b6105f6 0x1d7c14a80d30ea9)))) (q (q (q (w 0x1141b683d70ea6 0x14ca1b6c05b0082 0x1e0a1f1ca490662 0x1dec24083e301a6) (w 0x1141b6874b0f02 0xdb602d8041042a 0x2d84379885b023d 0x26c653445180ee)) (q (w 0x33ca228c4510ea6 0xdb422887810136 0x1fa4020821500b6 0x2b8c4c689f88083) (w 0x1043d4405b8252 0x1db40d88b088083 0x33a406d80170316 0x154c05e848102ea))) (q (q (w 0x1bcc313894f03da 0x23cc638436d9276 0xb7c054875101ae 0x244c2148ccd1552) (w 0xdb4396875504c2 0x253c49d86e70d26 0x1ae09d806a81af 0x1a4c03581890ee9)) (q (w 0x354035c0a9124e 0x1d743a187d70852 0x114020894f01ae 0x1ce40c5839481af) (w 0x154c06b87cb0ea6 0x5d451740d78266 0x7b405e894f19ea 0x1d4c17d8b6086db)))))) (q (q (q (q (q (w 0x253c3eb42fb86da 0x1d743e5879900c2 0x35e02080d705f6 0x249c17dc0a901a9) (w 0x2d8421486e70d26 0x1e044a7874b0f06 0xdb6612878b184a 0x12041f1894f0f05)) (q (w 0xe565e2874b0ef6 0x1e2c228c91b193d 0x11406b836d072a 0x5d43af40d78082) (w 0x1d4a1b6ccb10ff2 0xdb6099836d1876 0x1fd41cac2eb0fad 0xdb61b6846b8f96))) (q (q (w 0x12042978c231201 0x141e3a587830f1a 0x253c3fc88bf1681 0xef44a780bd0a0e) (w 0x253c1b6846b129e 0x60c66e446b817a 0x1b9c43a8cbb05d6 0x12041f141838a5e)) (q (w 0x1d4c3e187930abf 0x60e4a781830ac3 0x1f2c3fa894f0729 0x10406b846b0306) (w 0x624618876c81af 0x1dc05e817519fa 0xe5649d86f310b6 0x33aa235c1890e91)))) (q (q (q (w 0x2f41ca87550852 0xe5649d86e70d26 0x10a449380a90349 0x1b9c34983950f06) (w 0x253c06b80bd1276 0x1ce20d2c7a10082 0x1d4c240813303a6 0x74c5e2878083a7)) (q (w 0x14cc379885b0c4e 0x35c0d287530902 0x1d0c03581a2834b 0x10a43ae878b0266) (w 0x6943eb84510f96 0x1ae06b8041129e 0x141c04c8b410ff1 0x253c1b683bd017a))) (q (q (w 0x1ac06b8041017a 0x1e2c04c8c9e8347 0x1ac0d1894f06da 0x1ae06b8041017a) (w 0x28bc0ba83e30ef5 0x2f45e28cf50902 0x1b920bac94f0ac2 0x1acc023892509a2)) (q (w 0x4a409d86430aea 0x79464a86370e26 0x1dc3c58841030a 0x1934140854d0eba) (w 0x5d43cc87cb016e 0x11e035804101ae 0x1d0c04c88410f15 0x2924389885b0266))))) (q (q (q (q (w 0x5d43cc80470fae 0x1ac06b80770082 0x21d44dc89b2808f 0x27e43eb86f9016e) (w 0x1fd414083e505d6 0x11c0c187cb0f32 0x11e020804500d6 0x120429982a50409)) (q (w 0xe1c12f89050152 0x2f40dd85f319c2 0x10a4379862710b6 0x1b9c349894f19fa) (w 0x33cc09984810a66 0x1140238367116e 0x329a035c041184a 0x114023806b11c2))) (q (q (w 0x2f4063878280d7 0x189c42d848106ce 0x31e5b080f30de6 0x2f405380a905f1) (w 0x31c21480f306ce 0x2d843738693129e 0x29e4a780c7051a 0x31e09982950e89)) (q (w 0x29e4a780a719fa 0x35e3ec89a50e75 0x14cc374883d018e 0x253c05388bf0902) (w 0x1d5414a875e814f 0x253c023806b014e 0x1cc2035c7e90082 0x26c1b381330406)))) (q (q (q (w 0x329c0358047013a 0x1ae023806b0136 0x1d5406b880d16c1 0x1ae03587e8814f) (w 0x1e0c3bd855f0e95 0x11406981ff05ee 0x1ac02383670082 0x35e1468782818f)) (q (w 0xdf41eb86eb0ea9 0x13f43b640d781ae 0x29c379826f0cb2 0x29e24087950a5a) (w 0x29c1f182950f39 0x35c0fe87590902 0x10402280c701a6 0x106035804706ce))) (q (q (w 0x11c020809b1951 0x2f4c37340418fd2 0x1043d440478a56 0x334c0f38b668083) (w 0x1f72053cd0d00d7 0x196405340418082 0x1c144d240a790b6 0x1d1c41140c7814e)) (q (w 0x34e379885b1082 0x1b8206bc6f30a59 0xe1a0bac14311a6 0x2ebc3b941838222) (w 0x1b820c2c76d0ed2 0x98461641a384f6 0x6960c284fd0f32 0x6c40a1862302bd)))))))) (q (q (q (q (q (q (q (w 0x6940c280170caa 0x167c0c48c7501b6 0x13c29d84770a72 0x98448982450546) (w 0x21943b540178446 0x5d40c4876d0ee6 0x14e42cf801700ee 0x88c130824504f6)) (q (w 0x1e244328782802f 0x167c00b81858f02 0x1f5200bc2230a72 0x6145078b8f00c2) (w 0x21943a040618f32 0x224a0ddc133034b 0x24c430a8343062a 0x1b6438984ed09e2))) (q (q (w 0x1ce426581bd014e 0x154c67e81bb171e 0x5c0c284770b3e 0x167c29d855300c2) (w 0x1145a782230a72 0x21943aa40178082 0x167c3ad8753169e 0x11400b82230a72)) (q (w 0x1d3c3e340178082 0x10400b8b4f0f0e 0x5c0208b4f19be 0x21bc5808930802f) (w 0x167c3e987e70446 0x21bc49840619076 0x2d3c030418590ea 0x1863ac8041002e)))) (q (q (q (w 0x6ee1728b6b0fa5 0xcdc3b883d51411 0xb7c26884d50036 0x2f43f587b90d7a) (w 0x88c44084770136 0x1fac063873e8037 0x16a00dc1bb0036 0x8f43f5892d0936)) (q (w 0x1c2c32c8647107a 0x7943e98a370e26 0x6c3cc854d0502 0xcda00dc2e516d6) (w 0x4cc398809b167a 0x1af416f84d109aa 0x6c3c687830efe 0x2dac111888108ee))) (q (q (w 0xf5462d401b85ca 0x134426a83370e5a 0x1d4435e82df0266 0x2dac00d875f0eaa) (w 0x1842dc860f05ca 0x5c41d888108ee 0x5e0208223008a 0x1e9200dc8650f49)) (q (w 0x16e1728bf512de 0x105a00bc0170f51 0x28d2030c693186a 0x340466640c784b6) (w 0x1c4434c81330e72 0xb944b78cfd11f2 0x1e6448d82810a9a 0x1040228017018e))))) (q (q (q (q (w 0x25bc17e80d88377 0x74e37a8223016e 0x33f409981a50e71 0x167c48d81bb03a6) (w 0x88c02280170a72 0x88c41941a58082 0x16c0e9801a8377 0x6ec0d28b8b0f46)) (q (w 0x5c29c85530b3e 0x6e0208223008a 0x22fc3cc8873195d 0x1e9202dcca90446) (w 0x16c5c587a3170e 0x25bc41982230a72 0x16e426f848d05ca 0x5c37a85390036))) (q (q (w 0x1f740208223008a 0x6e0f28346802f 0xb7c020c0610dcd 0x1fa43dc84291242) (w 0x114172896f0fa6 0x1f1a02dc017043e 0x31d404d80d90da6 0x272c1308913009e)) (q (w 0x1f4c37580d30f32 0xb43f48787191e 0x5c10f804500b6 0x104295405b9952) (w 0x69664780168083 0x74e1c582df0f65 0x10623f82df0081 0x1e3a02dc05b0f51)))) (q (q (q (w 0x1fe43e142039992 0x2a414a8c40851b 0x24ec3738693117a 0x87c06d428d851a) (w 0x272c27d42958136 0xa54013802d009e 0xa3445e80a9016a 0x69400b821f008a)) (q (w 0x80c3c0428d80b6 0x306439d42038e6e 0x237c16e42958fb2 0x36a151c21f1276) (w 0xe1c28c81f100ee 0x216c10f82a30152 0x24ec37386930de6 0xa8e14a842919e6))) (q (q (w 0xb406880a9012d 0x2f414a84290546 0x69414682030e6e 0x1fa402d8017008a) (w 0x74a02dc7dd0f52 0x5940b34097924e 0x323c45e80b5043e 0x16c192801700b6)) (q (w 0x3460228017043e 0x59c24781cd180d 0x16c45e80b5009e 0x9c0168017191e) (w 0x14ea02dc01701a2 0x2d43f240d196aa 0x2d42fa4165917a 0x16c0b3821f0c9a)))))) (q (q (q (q (q (w 0x11400b82e512de 0x73624882da834b 0x21943f787fd008d 0x1b9a023c429043e) (w 0x1f2c3e48a0b030a 0x1f743e9821f008e 0x5c64782e7039a 0x87c41981a5008a)) (q (w 0x7fa023c05b002e 0x31610f820b018a 0x16a0c2c6710ddd 0x11e00b8047018a) (w 0xb94247896f02cd 0x16c02388e70dea 0x21f200bc045002e 0x5c3f64045950e))) (q (q (w 0x11e5868980802f 0x339a02dc059027d 0x120c3de40c581da 0x15045638b2882cf) (w 0x73637e86e0834b 0x26aa0e9c1291835 0x8b429c420386c2 0x3be08b80ee8417)) (q (w 0x1c1a146c275125d 0x132c43442958106 0x914077824a8547 0x31613080c481df) (w 0x1e2a101c0830405 0x92e44e874311ee 0x1b0a152c48f0b71 0x474224830d0802)))) (q (q (q (w 0x34458e8a650726 0x316062830e81a3 0xa965ad82a51119 0x22c16ec093027d) (w 0x6bc42d864703e2 0x21844cb87130382 0x2645c242f78a9a 0xbf60c5871885f3)) (q (w 0x1c8a192c6b703dd 0xcde3ee8139002e 0x1f12101c1e70405 0x12ec2b543478272) (w 0xdf628b898e86db 0x2c721c9c1b9132d 0x18140e143958442 0xef624988c88387))) (q (q (w 0xf5e37b8bd51289 0xf8e18b83c707f1 0xa0440b86550ff5 0xd84074441793aa) (w 0x132c61b40e986be 0x11464cb87988893 0x1be21bec37d03e1 0x2cac56144fb9326)) (q (w 0x4d437f89f9158e 0x141e2a08945102e 0x2f7c0f883dd1529 0x1bfc4fc453b900e) (w 0x2cdc445881707ba 0x157e25484a3026a 0x1c1442d8135166d 0x141c0a3855f125a))))) (q (q (q (q (w 0x12641ee86788ac3 0x27e40928981063a 0x15d45718135125a 0x205c43a86550dfe) (w 0x338a2dbc5410c6e 0x15d449683dd07de 0x194c43a883d17be 0xc3a2f9c5410ca2)) (q (w 0x2d5c29d45f58b86 0x50c25945fd907a 0x183e5ab8c0e8c0b 0x251219bc3370f51) (w 0x2cca311c6f310b6 0x84c5d6464784f6 0x1ae655185648ce3 0x17720c9c1970325))) (q (q (w 0x84c0fe45dd800a 0x11ae235872c83fb 0x21b2364c1890ee5 0x225c4ca46d38426) (w 0x1bd648787568dcb 0xa0437ecc270f31 0x6243a2470784f6 0x1cde10982068e33)) (q (w 0xcda3a3c0cf0e7d 0x1e1a3a7c56d0562 0x1cdc3af46478c8e 0x1dae109875e8ed3) (w 0x21ba01ac3d50069 0x4d44c047798442 0x1e460cb81c28f1f 0x2c3a3c9c1a90c1d)))) (q (q (q (w 0x2f3437347a58956 0x11fc16f85710a56 0xb7c06547a78082 0x1ec61ee85588197) (w 0x1dc23d9c35d189d 0x1fa217cc73f05f2 0x155c37f886b0a56 0x92e137824a8f6f)) (q (w 0x596016849102c9 0x222a3e0c491113d 0x1dc18b87c3825e 0x7fc03b891906ba) (w 0x15d435984d106ba 0x1ba440f874f089e 0x11fc29586e710ea 0x11b23e2c431085e))) (q (q (w 0xb7c3e2856f8ade 0x1b9c41687d30082 0x1d023e2c47f0a56 0x7fc03b83170f86) (w 0x263c268842f0862 0x207c2ba86b30aee 0x14ac37386e910ea 0x1f043fe87d306ba)) (q (w 0x246c3dc83b7005a 0x1f263a782e70fd6 0x1f2e4c783311415 0x40e1f9810310ad) (w 0x132c33fc67f131d 0x20b42b780608fbf 0x15be17387c080c3 0x158a081c5410205))))))) (q (q (q (q (q (q (w 0x1f0649a830f081a 0x1fac2a08a0d0fcd 0x1f963ac820704f6 0x1504053870510ad) (w 0x50c5e887048fef 0x4fa3fcc1bd1736 0x20365718127050a 0x157a17bc1e505ed)) (q (w 0x14ea2afc507028e 0xb3c29dc83d1656 0x21641f7808d0af6 0x2b8c0848608904b) (w 0x192c041853a8c13 0x189c4b8815f028e 0x13c436c86d10d9e 0x113c406805900aa))) (q (q (w 0x12a425187f70e9e 0x2cc202ac1bd0c56 0x156427883dd00b2 0x194c32b883d0d06) (w 0x1504506871b00aa 0x132c31584a90946 0x1e1a367c1bd08fa 0x283414182850abe)) (q (w 0x11f4265862b0a82 0x25d22afc6cf037a 0x1c240af84f1003a 0x157a367c6210da2) (w 0x157e3f282170446 0x158614182850ac1 0x216c07380730ded 0x156437c87050796)))) (q (q (q (w 0x26041ee835f0c0e 0x1fdc2a081351662 0x1ce14282830502 0x4d437b8a891289) (w 0x156438280e790b6 0x15c403943cb8a82 0x1ce1e583ef09a2 0x1adc00c8a4516c5)) (q (w 0x15cc219835d0be2 0x216c43a86030caa 0x7dc31b863f102e 0x2342a0874f089e) (w 0x2cdc1b08a168033 0x51c219c64b0d6e 0x29342f686ad0032 0xa0c2a08073026a))) (q (q (w 0xacc1e583dd050a 0x2b8c09a810a8033 0x5d44a281470be6 0x1f9a00cc0190b6e) (w 0x88c38b40738abe 0xf2e00a86b68217 0x216c34686f706e6 0xf742ac87050dfe)) (q (w 0xd142774373811a 0x18ac380847b0d06 0xdcc59884a31656 0x150452685ed0d12) (w 0xa1414185070996 0xfbc42c4507826a 0x27f2283c5070abf 0xdce04683dd06e6))))) (q (q (q (q (w 0x19e437c816d093d 0x260445281b90a06 0x157c0b6c6d70382 0x141c0e08a4d06e6) (w 0x15041408283050a 0x4940b643738996 0x5b656383dd035e 0x20f45ef82b513aa)) (q (w 0x1c4c385865910b6 0x42c0468373131e 0x1d6c26582170e96 0x1d3c227854100e6) (w 0x201c36740738fca 0x10cc526410b83ee 0xa0c142810b028e 0x6f423e84cb011a))) (q (q (w 0x1bda085c74f089e 0x2c0c08544339422 0x1a0c27684f1062a 0x4d452684330c7a) (w 0x11f40de8283050a 0x21e456f410b8996 0x132c0de810b056a 0x576010815c8217)) (q (w 0x88c3c6810b0e51 0x1cc3af87f1042e 0x70409f40738fca 0x26cc15a84cf0212) (w 0x1c1443a86590aea 0x1cfa085c5410df2 0x139415a430b8616 0x13960c48740893f)))) (q (q (q (w 0x2ada283c601148d 0x2594391455f824a 0x14e22b8c74f0b56 0x259c38d45f18446) (w 0x15c63a785ab0ae2 0x1ca2f9c109027d 0x141c32a45718ae2 0xc2c01087710dc2)) (q (w 0x1e1c09582170f72 0x24b2283c5710c8e 0x24dc01746018942 0x1cc2838607876a) (w 0x141e2b880bd0e9e 0x4d457181eb1301 0x141c3ac41eb8cb2 0x15c64b387228a0f))) (q (q (w 0x18ae039874f0b56 0x6626f808d0031 0x191e57184330abd 0x141c03980190c55) (w 0xd3401f88048033 0x643ac40738972 0x16842b840198fd6 0x23d2283c74f0032)) (q (w 0x9d42b445718822 0x2072344c4110c57 0x12ec2b446cf84b6 0x15c452847e5881a) (w 0x20362088ac0900b 0x2f42a9812b0e7e 0x642d08367100a 0x1f9a00cc5070e9e)))))) (q (q (q (q (q (w 0x85c62f4507941e 0x2196095872c900b 0x11ec3f58c510ee1 0x223c3f387b90996) (w 0x53417c447b9196 0x20f43f587231736 0x6411588610e16 0x1d3c23d87990fce)) (q (w 0x290c38242f98032 0x1fac3b88b8d1736 0x11ee11582b1111e 0xac44cb830b1719) (w 0x6423d87990256 0xed41de42f985f2 0xbe617c87e68617 0x1e3a1dec6b70abd))) (q (q (w 0x1de400c447b824a 0x1e3e11a886e8ef3 0x25c3e948698032 0x4240828c6d0616) (w 0x215c0e081af027e 0x196441e8699056a 0x263c389870b0e22 0x113c1b3872310d2)) (q (w 0x25e2a080190e9e 0xad21b9c44f06e5 0x196441e8bdf02da 0x132c4c787130e16) (w 0x25c1b9808d0a82 0x1d3c11c87eb0f0e 0x113c17b409785f2 0x26cc1e481a482db)))) (q (q (q (w 0x21d437f823f0aea 0x4d431b88170c86 0x7940b689d5024a 0x153414087eb0f0e) (w 0xbe43a780970f32 0x16ac59f40978fce 0x25e04b874f0032 0x11420b6c5710e75)) (q (w 0xac462e8bad171a 0x69604b80190456 0x18dc37b85170fbd 0x1f4c16f87790d5e) (w 0x261c3dc872308ee 0x88418589670a6e 0x6943c385a10032 0x1f9a0d2c74f012e))) (q (q (w 0x25c2d081a5167e 0x1cfa00cc0190e9e 0x1fa412087711896 0x132c3c38c510e46) (w 0x1fac00c8bed0fce 0xa141ee8ada812f 0x270425184a90506 0x1fa43ac899f141a)) (q (w 0x1f9c5f685410032 0x1a7a04bc0970fd6 0x18242bb41a595d6 0x1b9c37988750cb2) (w 0x13c420789fe85f3 0x1a0c2e1830f149e 0x194432b825d10ea 0x11f462880550eea))))) (q (q (q (q (w 0x1d0c0de85410996 0x1e6400c874f0fee 0x2a4a02ac28104f6 0x1a0c42b837380b6) (w 0x121c37486ef107a 0x1d3c22780550842 0x6f414282830a82 0x16c27840558ac2)) (q (w 0x20f4341885708a3 0x11e429686e90dde 0x15043a7844f0996 0x1d7414282830ac3) (w 0x27e2304c0550032 0x1ba436b883d07ba 0x11e42a0852d1022 0x643ae82850c12))) (q (q (w 0x27ac4a2460980aa 0x1ba429d885b103e 0x14bc28c83ef0de6 0x195e046894d10b2) (w 0x6402a875d0c12 0x18262a08a0c80ab 0x21ac2ba84e10a59 0x1386328865510ea)) (q (w 0x140c27489a114e5 0x2b1c1ee84e1056a 0x202c2a0892d13f2 0x6402a86090eba) (w 0x189c68586c880ab 0x1d0429686f30cb2 0x1fdc3a7844f10be 0x25c02a875b0fde)))) (q (q (q (w 0x15b400c82b10b6a 0x39c379852e89d3 0x1d6c140879b09d2 0x16d404b80550fde) (w 0x13a600c856d0562 0x1d3c22782f90a5d 0x1d6c3fb87ef0a82 0x6415885b500aa)) (q (w 0x182627480970ada 0x2342db8b6f0c8d 0x1d6c3f784e90c12 0x6415885b500aa) (w 0x32d202ac0970ada 0x39c3a2844f1a16 0x13a605386270cb2 0x49a2dac5150dc9))) (q (q (w 0x2a6c3ce874f09d2 0x121c29686f30cb2 0x13a63af80190fea 0x15d42bb84cf0d3d) (w 0x15242a585b48b6f 0x15427487f08a97 0x2042e24055812e 0x40c4c480130103)) (q (w 0x1d0c66a83f30a82 0x1f5c1ae890f04b2 0x1c9c3cc8213129e 0xa0c14080190f16) (w 0x40e4358898812f 0x70444544e98dfe 0x2cac2a08ac70ac2 0x1826374883d0ac3))))))))) (q (q (q (q (q (q (q (q (w 0x1822323c6cd0ec5 0x1ba441e89f907ba 0xa1404b84790a5a 0x215a04bc0550506) (w 0x1e2a27dc54109f6 0x1dd2125c7430496 0x1c9c085824b1736 0x14b44c986e68217)) (q (w 0x113c00c810b0a82 0x42c23c84fb0e9e 0x13ec3a7844f0032 0x204204bc055012e) (w 0x14b43798659093e 0x14b437388750aea 0x6e44a58b9a8217 0x42e2a0810a893f))) (q (q (w 0x19642ba84e70569 0x13ee37c870510ea 0x1fa2270c4e118a9 0x2cac56d46098032) (w 0xf7429786e9107a 0x2b1c14282831382 0x150429786e9107a 0x1cc40c487628d33)) (q (w 0x25c34c86088d5f 0x1d0c10989908d33 0x15400c878b0eea 0x25c34c812b093e) (w 0x49453e888a893f 0x1b3610981fe8d93 0x4d4364807700aa 0x2b1c2ba84c7099e)))) (q (q (q (w 0x21d434c89b3107a 0x1ba440f85410dce 0x2fbc04b849f0a5e 0x127c29786e710ea) (w 0xdc202ac5410d32 0x79c23781511522 0x25e1ae81f103ee 0xa144fc83dd0ac1)) (q (w 0x195c30484e90506 0x24b202ac0550c12 0x182408584fb09c2 0x1563f3854100aa) (w 0x65c30780570385 0x26cc2ba82b50862 0x1b9c37988750cb2 0xf741f785410a5e))) (q (q (w 0x65c36a410b93f2 0x1d3c227810b056a 0x1ba441e86f30cb2 0x150437388750aea) (w 0x11440e08a848217 0x25c04a80830126 0xa14141874f089e 0x1b9c41684790996)) (q (w 0x1ba440f86f310b6 0x25e37586ef0d06 0x7c202ac0550fd5 0x4240e081af05ba) (w 0x15d42bc82b50a2e 0x1bcc43a865910b6 0x132c23c852d0dce 0xef216ec74f089e))))) (q (q (q (q (w 0x30c4a689450012 0x14bc37985d710b6 0x541b84009811a 0x25344a28519077a) (w 0x1ba440f86f310b6 0x221dec08d0a5e 0x2613d82830bce 0x11462a581250b6d)) (q (w 0x2ca444584a509d9 0xd744b9831707be 0x206048808087bf 0x15413d8c270f0d) (w 0xf7c46687648123 0xa141418a4d0102 0x8544b68795037a 0x207c140827b0e3a))) (q (q (w 0x14b437786830dd2 0x1d343bd812f090e 0x182414080550122 0x246338871a8103) (w 0x13b427883150689 0x1a1426580cb068b 0x113c15980cb8bc6 0x11e414282830e9e)) (q (w 0x1bbc34186e7105a 0x11a43c1812f0dd6 0x24613d809112c6 0x4bc41686830195) (w 0x1bac23c86e70dde 0x253c3b287950372 0x1c743bd821f18ba 0x1d3c22780810122)))) (q (q (q (w 0xa14141828100aa 0x29c06b40818c12 0xa8a065c4870123 0x187c29686e702a2) (w 0xa0c526847902a3 0x40c32a40cb8196 0x32e09780ca8207 0x2021efc0a70eb1)) (q (w 0x7c2040c6090196 0x127e04180cb83ce 0x1cb21b9c1bd06e5 0xa0c2278373187a) (w 0x14b43778683050a 0x15413d808108f2 0x1e621b9c6090e9e 0xdcc3cc44cf8502))) (q (q (w 0x30f438a43738502 0x20402a827b142a 0x25c3ca44e186e6 0x87c0a9827b12da) (w 0x246c3bd82810e3a 0x1384140871d0e66 0x204304805506e6 0x1c9c413852c8103)) (q (w 0x5442e540978032 0xad40e081af0242 0x1c9c29686f30cb2 0x25e04b81518032) (w 0xad21b9c2151199 0x1bcc32c84e191da 0x643f484e98a5a 0x15863d0864689f7)))))) (q (q (q (q (q (w 0x6e42b0809306f9 0x21d432c885b056a 0x1fa429686e70de6 0x20404b84fb0032) (w 0x11f43ae409780aa 0x11e4393437d88f2 0x11e43f444fb8032 0x29da04bc0970032)) (q (w 0x1bbc341856b0942 0x104413081bd0a5a 0x1d3c39387150e2e 0x6f422445618032) (w 0x246c3c5818b0eea 0x13a42a9875d0e86 0x15404080190ac2 0x1fec17e418b812e))) (q (q (w 0x1c9c29686f30cb2 0xbf638a85530032 0x24da196c32d05ad 0xe3421042e385c6) (w 0x13a61c689a88893 0x1eca0c3c257030d 0x169440e45618a4e 0x10e0a980428b6f)) (q (w 0x1fa292c52515cd 0x14c2ee407f871a 0x3461cc80d080a7 0x1b3a151c5230545) (w 0xe3400d45dd8b4a 0x8a611482da8037 0x173a16dc5410a95 0x151c5eb454b871a)))) (q (q (q (w 0x8a601682288b9f 0x15404b808105f9 0x64393847909be 0x24cc413815085fb) (w 0x6439384df0102 0x15c2f9415189f6 0x17ce2bb84fb856a 0x1bcc43a865914da)) (q (w 0x226438e854d0dce 0x6439382fd02a2 0x1d3c22784df0102 0x15340408a0c82a3) (w 0x1d7426f80970f32 0x27ec60242fd8032 0x6e43a6874906e6 0x14b2304c4df037a))) (q (q (w 0x21d4374857509ce 0x1d3431b88070a9a 0x137c02a81bd0c12 0x139c08182b489cf) (w 0x54404b808105fa 0xbdc3c5410389be 0x643cc877518ba 0x6e4081874f089e)) (q (w 0x15404b8081056a 0x21843b242f789be 0x1dec2a68bee85fb 0x137c02a82fd18ba) (w 0x24cc37388750372 0x139c049811e89cf 0x1ff449986f310b6 0x25c04082b505ee))))) (q (q (q (q (w 0x1e62081c10309be 0xbde328887510c2 0x25e26f80970206 0x137c00c837d0315) (w 0x301448d872c8207 0x15415a84df037a 0x25c0a884df0102 0x15dc322808a8317)) (q (w 0x4fc27d854d03ca 0x7040d7874d06fb 0x2040c582b5024e 0x25c3a7844f09be) (w 0x40e08182f70206 0x137c02a84690f0d 0x1cba0c5c1510206 0xb72234c26104be))) (q (q (w 0x643f484df0102 0x92c3ba418b8316 0x1dec2a685f28497 0x6e40d782fd18ba) (w 0x1ff449942dd856a 0x92c16e870d10d6 0x15400c82b50372 0x1d3c22784df0102)) (q (w 0x62c081809702a2 0x5461be87988207 0x92e03b83a113d9 0xad40e081af02a1) (w 0x113c04b818b0206 0xbdc26f80810e9e 0x16c27940818316 0x2062918080812f)))) (q (q (q (w 0x152081cc710609 0x62e26f81518a46 0x62a0e0c5230031 0xa043cc827b184e) (w 0xbde0e087e885bb 0xbdc16e81bd1855 0x4ac3a142dd8a46 0x1d74109890b05fb)) (q (w 0x2040e0818b05ba 0xdf612d8bea860b 0x214a273c12b0101 0x15ac23584a10372) (w 0x15b439684790822 0x243c12d852909be 0x14743a782dd09ce 0x11ae0c5825b060a))) (q (q (w 0x113c0c5855308a1 0x21d4374881f0e9e 0x147429781350dce 0xa0440d84518102) (w 0x62c396874d04e6 0x139c235830505ba 0xa04486873285bb 0x7f43fd87668be7)) (q (w 0xb742f9845100ee 0x1bcc32c846b09ce 0x62c182851d0a5e 0xb760e0878a83fb) (w 0x139c398826117d5 0x147400481fd0316 0x1e1a004c08105ee 0xbdc0048451011a))))))) (q (q (q (q (q (q (w 0x260fe808109ce 0x7f416e418b899e 0x7f43bd854d0f96 0x106a0fec18b0012) (w 0x29b42ba847b098e 0x18dc3218875124a 0x27542a6841703ca 0x62c00480810f32)) (q (w 0x1faa004c1fd071a 0x2d84374883d10ae 0x2042a087ea8103 0x20445f873e8103) (w 0x1e6414082f88317 0x2d843a7844f0316 0x1d120c5c0810a3a 0x62c2a6854109fe))) (q (q (w 0x21ec3e940818102 0x21ec3e287c88317 0x9043af886f0a3a 0xedc248822883fb) (w 0x11fc16f80608453 0x14bc37382290f7e 0x1d7c43d82e70fb2 0x13ea030c51d0a82)) (q (w 0x1f4c2b082df1866 0x21d432c86b30f72 0x1b9c3798693105a 0x14743a7844f0a5a) (w 0xc1623f87b885bb 0x21ec173822905ba 0x15403081fd0eb2 0x1c8c040851d0e9e)))) (q (q (q (w 0x21bc055406185ee 0x132c29185410956 0x2ae2d58acc8103 0x2060d8847d0101) (w 0x20120fec31d0b7d 0x20cc3e342298756 0x1c9a16ec2f70e46 0xb7616e8217042a)) (q (w 0x14a20bc25d0be9 0x13143fc88b30672 0x6f42a084ab0286 0x2fdc00b441b8912) (w 0x1e02228c3a70772 0x1f1a17bc2dd05ee 0x12261c6846b8032 0x168441d42f785ee))) (q (q (w 0x1f9c4378a0c898b 0x150441d82230b56 0x15b415880170eb2 0x1c8c17b8787071a) (w 0x1e3c33f44c785ba 0x1ee43e9847705be 0x15041858c6d1192 0x5c34b87e70996)) (q (w 0x131c1c6856d0562 0x1e1c2b682b108a2 0xc3a228c2dd0e46 0x168457d8381119e) (w 0x114426287ea8703 0xe342b682b1002e 0xb7439182f70f0e 0x1a2216ec7e9002f))))) (q (q (q (q (w 0x21b44e642f7896e 0x114613d82df0d26 0x15ba262c1e50f31 0x131e1db802d12c6) (w 0xa1431380a71a11 0x1b8425944e78506 0x1ac40b8655024e 0x15d418e849912e2)) (q (w 0x1c4c49685591692 0x15041c680a70e0a 0x324400487f289ff 0x20f4496456f8ada) (w 0x17ce291846a8b7f 0x17d63e380090fcd 0x16ac10b89871389 0x2ce435b8a168c13))) (q (q (w 0x12e4199460f871a 0xd8c1c24333869a 0x2845ac461f8786 0x85c4bd464587aa) (w 0x1c1432285588c8f 0x1cfc1d58b508c8b 0xb7463982dd0256 0x19c63c386578be6)) (q (w 0x57c2af8b3b0c41 0x11dc2d585348c43 0x106c0d886210fce 0x4ac39f81890ee2) (w 0x294220dc3ab0042 0x1e6420d8c790312 0x54c14082850506 0x255c179441b85ba)))) (q (q (q (w 0x119c21183351366 0x28343f385ab08c2 0x15041c6848305be 0x102c1d587b90042) (w 0xb7420d84ff0e7e 0x17cc3e98c730f72 0x143220dc67105ba 0x2ec416e467f8972)) (q (w 0x106c3ac86898442 0x120c15986208837 0x188614187b90042 0x62439f80a70c89) (w 0xa043cc86211482 0xb742a081ed017a 0x141c2d586668c43 0x5d43b881890f32))) (q (q (w 0x22141bb807705ae 0x188427f873f0816 0x19c42f9841b0732 0x47a0bac2dd18e6) (w 0x1dc050885b0312 0x15cc5ac87710e26 0x132c211845b18a2 0xb9423b87e714ca)) (q (w 0x2324152888d0156 0xe640ba87590442 0x15b415885410836 0xe340f685f3017a) (w 0x31da055c2dd0ce2 0x2ac3f5411f8502 0x192c03d8b268157 0x216c09a8a4d1672)))))) (q (q (q (q (q (w 0xa961c6833682eb 0x43c1e4807b03f9 0x26cc420892d1182 0x21d4403883d047e) (w 0x150432886530c86 0x7f60f28281071a 0x7f21e4c49908d9 0x7ac34741fd8256)) (q (w 0x178c34283488837 0x2ae05587e88693 0x116e1ee835f1311 0x13fe2eb85e70185) (w 0x141e25784a70d01 0x2342bd82cf0bf9 0x17f61ec85068bc7 0xcdc39c85a10ae1))) (q (q (w 0x642b682b10256 0x18861d58b0a866f 0x45410746458b42 0x2fdc19b4667848e) (w 0x191439e43378ada 0x4ac39d46718256 0x30f409c86708d0b 0xcde13d8707066e)) (q (w 0x1e1a310c6210ead 0x168458544898912 0x15b41ccc3990172 0xcde19b87070912) (w 0x342338c22118c1 0xcdc3cc40d18442 0xcde05582dd0502 0x31c34bcbf708d5)))) (q (q (q (w 0x191463940c78ada 0x15bc23540c7818e 0x15bc304846a8adf 0x641a3446b8ada) (w 0xd1e235856d138a 0x9cc32342298452 0x8a61148347147e 0x15da1a3c56d0d2d)) (q (w 0x6f4230842315fe 0x10241d585a10a9a 0x8a45fb83470fce 0x1dc1c043478ada) (w 0x15dc389885b1082 0xeac20484610846 0x16841a3874b0ea6 0x8a45fb80190a9a))) (q (q (w 0x29243ee43478ada 0x1f4c54d865110ea 0xd1e1a387e7190e 0x1cfc3b88bc90c55) (w 0x15dc389865909fa 0x102409584610846 0x642a687c70756 0x137c2b6822917ee)) (q (w 0x1dba1c0c3470b3e 0x28fc3c280cd192a 0xd1c11483810272 0x167c2278620819b) (w 0xd1c0668753190e 0x15b41148bf70032 0x2ac16e80c70f32 0xe642fa40c7866e))))) (q (q (q (q (w 0x33606380ab0ada 0x148c00c8b0b0f8d 0x3342cf80c7073e 0x85c44640198156) (w 0x3342cf80c70be6 0x6405c84890156 0x1a2400cc0c70ada 0x2e433880d08173)) (q (w 0x2ac2b680190be6 0xcac2b540198fd2 0x10b4491823e8157 0x25c205cc54d01be) (w 0x31e20f85c507d6 0x33612c82570e5d 0x334398825d0ec5 0x161c1158606819b))) (q (q (w 0x1d6410b808081a3 0x1f9c00c830b0fd6 0xb7405e801901a2 0x9da040c2570ee2) (w 0xed4158817316a2 0xb72040c0810032 0x9bc3a440d18256 0x9bc39f40df8e5a)) (q (w 0x20406882298ee2 0x265a040c5f30f0e 0x2012068ca0f157e 0x1e1c00c8081076a) (w 0x19640ba81268103 0x4ac12e873e82eb 0x5d43828b9b0ee2 0x7f454d422b8eb2)))) (q (q (q (w 0xb7411587990eb2 0x181c3f380810fd6 0xc2c00c82dd017a 0x98452840818032) (w 0x9d4507886483fb 0xb740fe879901a2 0x20600c830b0102 0xb7405e86070fcd)) (q (w 0x6418580810032 0x34663982dc8103 0x47c4d940818102 0x4ac1fb873f0786) (w 0x27e45cd84a90ee2 0x1c14389892d1656 0x47e22782dd02ea 0x1f9a0bac6570911))) (q (q (w 0x1e1c3ac838d023e 0x5d430383670cae 0x34400c82dd017a 0xb54187411f8fd6) (w 0x17ca0fec37702eb 0x34408f808114fe 0x2041ca86890103 0xf5a00cc7e90032)) (q (w 0x1e4c2e5870510b6 0xad409281350352 0x251400a88aa8103 0x47e10a896c81a3) (w 0x8ae3ca82590e75 0x182039c073082d 0xb563918061842a 0x87c4b187a70fa5)))))))) (q (q (q (q (q (q (w 0x1c8c13d8a330eb2 0xfbc1ee86e9107a 0x14bc379885b1382 0x1e1c03987710a3a) (w 0x154120873f05aa 0x1ee43f587c70f32 0x64140827b0a3a 0xb5601688d080e7)) (q (w 0x215a06bc4e701ad 0x147406b42dd901e 0x278c0d884810032 0x33c3ac844f0032) (w 0x1843c387f70e7e 0x1e6402a84c70eb2 0x1cc39187eb0f8e 0x64140827b0a3a))) (q (q (w 0x6428e874e80c3 0x35e4e087ea80e7 0x64039806107aa 0xcde4df837080c3) (w 0x87c4b184510fa5 0x1b9c13d80a70eb2 0x6428e852f0de6 0x170c5518c28868f)) (q (w 0x2d821b8c5a504c2 0xe5605383818de6 0xd1c3dc84c70eb2 0x1f9c3c383710e7e) (w 0x1c8c37e80190012 0x1cc13d828100c2 0x1863e382810f32 0x147400482f90215)))) (q (q (q (w 0x281a085c5410032 0xd1e04982f983ca 0xe6600c82410fd5 0x14ba1cfccb50e89) (w 0x113c1cc87eb0216 0x6428e806100e6 0xe6604981f68217 0x11a43f288a90ad1)) (q (w 0x1e1c1b987708757 0xdce32c80a70dc2 0x104414686e10ee1 0x1bcc32c83730e7e) (w 0x1f9c2d2801916c2 0x1f143dc43738012 0x87c2a9887b02ca 0x1f9c03083730eb2))) (q (q (w 0x1cc08587230012 0x70a0b2c0190a3a 0x15d40cb8cd517aa 0xad428b812f0242) (w 0x1e1c049839903e2 0x1964373887502ca 0xdcc29786f310b6 0x42c391800900c2)) (q (w 0x59600c851d00e6 0x2aa416d824b0fa5 0x1c84084810514e6 0x1cfc208828d0ee2) (w 0x21d432c881f02ca 0x1b9c37986e90d26 0xdcc3ac821f0a5e 0x42c39187e70b4a))))) (q (q (q (q (w 0x240308073089e 0x1cb2030c0190a3a 0x1ce2d2874905ee 0x169439882f70ec5) (w 0x42e24882d48213 0x59604a814903ed 0x79450d424b8b8a 0x426084878885ab)) (q (w 0xbde2d284b70755 0x169417b85710e5d 0xe662d2828c86e7 0x1d7a1d5c1250f21) (w 0xac03243eb921e 0x19620883988057 0x6428e83ab0ae9 0x62409587408733))) (q (q (w 0x14743a78009122e 0x1d6a1d5c25b0032 0x177412d8773185a 0x19643a780090756) (w 0x6428e852f0de6 0x241ef87888757 0x14bc379874f122e 0x97c1d580190a3a)) (q (w 0x1cfc03287e687bf 0x14743a7800907be 0x50c4a243df8032 0x105e3c487730eb6) (w 0x4ac2b880e70e61 0xeac1ef84170b4a 0x2429786f310b6 0x39e00c851d0e9e)))) (q (q (q (w 0x4943b184330b95 0x2b8c07382b50362 0x1bcc42d8659026a 0xeac00c851d0a5e) (w 0x278c4a240e787be 0x39c3a580730867 0xeac1ef812b082e 0x1bcc42d874f0012)) (q (w 0x1ce00c851d0a5e 0x2b0420889170e81 0x154c05e82710256 0x154c406873281cf) (w 0x13f4406872e8757 0x1cb21d5c5530756 0x2f409583ab101a 0x1943cd43ab8aa6))) (q (q (w 0x4ac08489d50e66 0x1cc1d5817301ce 0x19643a7800906ce 0x147429786f310b6) (w 0xb6c55740658032 0x11ec53780738a3a 0x6a402b812501cf 0x16dc3b9837d056a)) (q (w 0x2412d8c5d0256 0x1b9c43a874f089e 0x1ba440f86f30cb2 0x154c00c851d0a5e) (w 0xbdc272406580ca 0x1d3c00481730256 0x157a084c0190a3a 0x243c4877307ae)))))) (q (q (q (q (w 0x147429786f310b6 0x1cfa17bc2830032 0x2413d82f706e2 0x19400c851d0e9e) (w 0x172a17bc12b0212 0x1dcc1eb83718352 0x1bcc42d80090f12 0xdf600c851d0a5e)) (q (w 0x30a403b84b50189 0x154c227873100e6 0x23403940c58b4a 0xdf41b981a9018a) (w 0xbdc15a8057024a 0x113c03281090256 0x196437388750e9e 0x14bc374881f0de6))) (q (q (w 0x1962a980190a3a 0x15c0cb8aeb00e5 0x153409282b50aea 0x19409587990502) (w 0x21d43a7844f0aa6 0x207c37986590dce 0x6428e852f0dd2 0x6428e841a80cb)) (q (w 0x2b40f540c5850a 0x2c1684109850a 0x197c084864f0186 0xa0c2eb80190abe) (w 0xd74455868f0eb2 0x126435485731502 0x21d4227888b097a 0xa140f6881f0dce)))) (q (w 0x150437981350506 0x14bc374883d125a 0xe7c4e083ef07ba 0x1d3c03282390256) (w 0x5c0190a3a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,27179237380),(4,69826572361793),(5,31074375933596909212373022472910610452),(11,1121466134257213464),(12,8523808833),(13,549484238475796516),(15,99135754568056224639950865),(21,7674750854956640772236),(23,75264524615074624495222936),(24,65289373785574159936569488),(25,17946403570428333224464582416668008473),(26,7822257240354746769449),(32,55615273720268096669409353),(33,8117522257817988177961),(34,6490532023207253013954378537779216),(35,37782843009601082367393808),(41,2804112281281264459785),(42,9298239946887090839617),(45,3542139679012831854616),(46,1121515616576381081),(48,954832945695694872),(50,1139480530417885209),(51,12618104419006816624659),(53,1788098380413870109),(55,405371247342608407),(57,34897142890843105262227714309988101468999399931920),(58,130869245464505973024653331),(63,66524010487827),(64,53171655355451990924188403437477928985),(69,11585104753182225350687),(72,314473344338429943851298136093),(75,61146779985817826891276210774172991512),(82,53199119199509666771501109),(83,15975452360722832760861),(85,1139531665762721980),(92,945881095376780156388046528541),(98,4828673503056002390583123298941599657127780370),(99,262472608211126011207027408900),(100,7748194942241323528373916913745936),(101,169328347611155),(102,851283137400242204),(103,12550643756),(104,841892317212285217310381342725),(105,13909417042060354478133),(107,138546988916828),(111,6973684503756694421532),(115,285877394561786718308169435628329811966623108915470352),(116,10404346509172259651611),(119,119859385426076),(120,66498963705999737104867468),(129,534852968530387177594783252633),(133,8892235968219786322073),(138,117658147291287),(143,118210252152985),(147,1441214007528112169),(159,3541982044229646614544),(160,309517956481406796339882475536),(166,1711436583582261277),(168,1135039056016220225),(174,89464347903039054343880729),(178,1387155418031431685),(179,1117002666804584489),(182,77380587521265140666908700),(183,10920972448372451778596),(186,119861063262405),(193,103367511432038389123637279),(194,3088713),(195,1062952328544780461),(196,12550774941),(197,12147957846),(198,4612235504314728464413),(201,1612353542482698287),(209,1441256888481456169),(210,56494705077362980072706904352641720336),(214,139100368830492),(217,89464347776934416151093256),(221,136903493329049),(223,4686022500405138407486),(224,136897721180225),(225,33851730937318615227285520),(226,828757450534666376),(228,132503030833310),(229,7121298997548036726937),(230,2398355981899552628777),(231,132504104607902),(233,224856637972526),(254,990911779286196425),(257,50583239565331),(261,1153058408301502617),(262,104465953972377),(276,103915995889692),(277,7896057743388835266588),(288,572025880273657885),(293,14648101949943415414802),(294,1148535565274251415),(325,3136185199805159628821),(326,9445872508950931677341),(329,106115691405456),(330,1531274456545533971),(332,12953575568),(335,124826276785104381853261853),(337,1860056472676532262),(338,139653010686005),(340,140200551866512),(341,1148557009912299708),(351,66800973817955370804969525),(362,4501537023825096908820),(365,102763380694233738505322516),(366,37783433413511579918049309),(369,136905372737735),(373,572025878663061589),(380,66524413337620),(381,972878684850651159),(382,1116978477548445721),(386,13422764137),(387,1153060609002537133),(389,136904298799273),(392,544986138285875268),(395,1531270608053706772),(397,12953551029),(401,126941195970631135958433804),(402,1788098380413829124),(404,118761551626388),(406,13423386765),(408,3137913),(409,72846082657519208192385181),(411,12544330952411214946324),(415,1157562001888378944),(418,7464758664006427647793953608433680),(419,544982288115867677),(420,33853465088905123471802384),(421,9445746396616225038537),(436,314473646569911886701293961296),(438,1139531665762648237),(440,14610114067294798987280),(442,56494339996465087726966928866201993232),(448,28992020521),(454,974901),(457,572019279445581869),(458,4686017966014822948893),(460,519972560624358347573154650699403593195536),(462,1153061708514386064),(463,1135009918756421660),(466,1787958192144424978),(478,36574359857785634000584729),(479,16644751479),(484,13208400241462633889862),(485,1787966988774432805),(493,12987079838376621899805),(497,57828314142947229433182057222967091220),(499,4464440857750923452452),(501,1135010472338096168),(507,32040076413534074370097180),(526,1148536114828918928),(527,3320549056651515281412),(528,1693419988264558633),(530,32040113316027771239383056),(537,11363951000875283357721),(546,12102005421855090458632),(548,1693419987928522793),(549,1878051627853062164),(557,563017029738209300),(573,215508641497113),(591,169330495365139),(601,4132561623150479638572),(606,220455168622608),(610,12482682931),(612,1157565308946219104),(615,102263104741439),(617,1148554809278431447),(622,77380624486820779138613422),(624,1441244247319126078),(625,126941897095542867908812885),(628,544988886930464797),(629,1765464384605634590),(636,1148550411768570033),(637,792310642867488269104174039064),(638,11806488200064876781609),(639,1950163093933948936),(641,940872212958121492495670321182),(643,1837537374759501869),(647,1157565307067269232),(653,1909593320133902386),(658,314474552489409757186122522646),(669,1032479775865217114839263117316),(671,9445854489603344892057),(677,29319919505400516405796893),(687,217707664752665),(688,1540282755446382665),(696,1153060607928787101),(700,1720444884026638398),(701,1878047778421514265),(728,141303418986592),(730,6896326311549690813738761922510868),(734,198180376320032772),(735,229256698241132),(736,26373931012),(737,986392784616775837),(738,26642366468),(739,26910801924),(740,1148554808674230453),(741,217706389553168),(742,27447672836),(743,13909408013969573388314),(744,4612235524110300282972),(745,3481897),(746,3514709),(747,3547417),(749,3252489),(751,3219725),(753,1032479774832158912665614655513),(754,116558433525781),(755,1556503),(756,169882935853115),(757,128453054356550356233445418),(758,224853215133712),(759,14093884494344268292155),(760,140754200232089),(764,3252503),(766,15053106174030309466157),(768,208923115118717),(769,3514649),(770,277331515939624789600301817893),(774,4612100396326310027289),(775,119990388971630239638822916),(776,4612235516959112183844),(778,14093884496544365551703),(780,3252517),(782,207187575708991492),(783,12618104422306761334854),(785,1697903792319922201),(786,2531625),(787,3547433),(788,37783433377478385121165360),(790,2531629),(791,3481901),(792,3547437),(793,106114751766686),(794,1544801750316892210),(796,4612231004563391750185),(797,111225344855152483302449200),(800,14021056788618216644628),(801,3383611),(805,1787958191875989522),(806,12147957910),(807,4464440851152175808532),(812,3547457),(813,3219821),(816,1387141124380139545),(818,215510050996295),(819,963874786479923352),(823,3449161),(825,3514697),(827,3911115109379162546180),(828,216061149134924),(829,1148550409084141744),(830,7932969250889412313261),(831,77380144830929271703077037),(832,224307486343244),(833,3481969),(834,963856087936147481),(837,1697907642758242324),(838,3449173),(839,1860053724232826930),(841,3383639),(846,1783634368037486621),(847,56494705077362980072706904352641679376),(850,14462814860124271362078),(853,130306423758996),(855,842272089854803996),(857,1720444884831707183),(858,3514721),(859,218256615301124),(860,1153060607459033200),(862,4685968447862351781961),(863,8892235963820397437068),(864,139104932790465),(865,990910679573168328),(866,869299194305028249),(867,106115422855321),(870,12148088980),(873,104465752727575),(875,37783101318059661837344798),(877,4612235522459287830578),(878,9408924968811891458193),(879,10957874945921974403120),(880,1441187619047579689),(881,14093884494344469569567),(885,25233924183),(886,3910916933401425625092),(890,1008909682771492904),(891,1387155418031472665),(893,118761685827679),(897,572025877857476637),(899,1139510220050407487),(900,89464679944432381115793433),(903,342313158729416708),(908,1135009922045411356),(914,1148557007496159389),(922,1153060607526142109),(923,12752167081),(931,12549718044),(935,123153826103361),(948,1135011571849723944),(949,1135008823070654504),(969,940872212109508208661860032542),(978,4686036006805034106925),(984,1711436586065551445),(987,9150148077591487938664),(992,1153060609002840282),(993,32039854976030249744318493),(997,572024231006445630),(1009,4464404833901908197396),(1021,1441214007528112173),(1022,16107118697),(1023,16980353181),(1024,1153061708514181295),(1025,7261394825205866711036779169038352),(1027,3416373),(1028,3088693),(1031,209465086230632),(1032,4612235524110300315752),(1033,77380144857964064948953233),(1034,208915598770235),(1035,3449141),(1036,477431043624943620),(1039,3416405),(1040,16980353237),(1041,169328750534692),(1042,126035128889797010887450649),(1043,1697919186288230441),(1044,17114292374),(1045,12147957908),(1046,3383655),(1047,1148554810351853737),(1048,140754200363189),(1050,14295670937),(1051,9445818456959444811921),(1052,1153058408100200601),(1053,140754200207513),(1054,3416445),(1055,3121473),(1056,169328750534676),(1057,3121461),(1058,37783433354950488090910740),(1059,103366442524693),(1060,169882667630696),(1061,140754200232129),(1062,1387137825644060713),(1063,3136315816840481808389),(1064,117110606307485),(1066,1693419988264230953),(1068,563000536660877337),(1069,3547445),(1070,123709890855069),(1073,3449175),(1075,1139540462392541341),(1077,3449209),(1079,1507391),(1082,3383679),(1083,11585253403306211369010),(1087,37783433354953239219109968),(1088,1121523864859771033),(1089,1153060607123488925),(1091,14362804376),(1092,16711590036),(1093,3911115109377417396240),(1094,1153058408234655928),(1096,140754200232117),(1104,3088753),(1105,106115221594285),(1106,3219755),(1109,1531271707766587412),(1110,139101174431925),(1111,563017031751745628),(1112,106114751733918),(1114,1134976931596001365),(1116,1148557006153941176),(1117,1139547609419489464),(1120,208915598639163),(1121,36574175336292354722398233),(1123,1148550412170936464),(1130,139100369035412),(1131,140200283406486),(1132,1148554809278390470),(1133,106115422945430),(1134,1139547610493231288),(1137,1153060607593291933),(1138,1153060607123529885),(1140,1153060607593193629),(1141,1153060607928795293),(1143,742854090684827965437199548428),(1144,1153058407294771353),(1148,14093884496543493054526),(1150,1153061707440644286),(1151,1148557008301646014),(1153,563016479579480093),(1154,12617998511),(1156,7969898764534040174740),(1159,12617949353),(1160,13577375657532561563721),(1162,208915598639155),(1166,4612235510914080219156),(1167,206716306792489),(1170,11585127269531094761514),(1171,12618104422856248696854),(1173,4686035995256739479588),(1174,208915733127276),(1177,206716709838952),(1178,139104396091610),(1180,132503030800542),(1181,25233973369),(1182,1153060607593291957),(1184,4648863265240255807504),(1185,106115490078874),(1186,1387155418031357977),(1187,1139531116543770772),(1188,207261499015204),(1191,14429913241),(1192,1387141124380270633),(1193,1139543211641413805),(1194,119859250946199),(1196,89464347790447414392070149),(1197,544992733073653780),(1198,206716307161161),(1199,25233924169),(1200,12544168821175362166809),(1204,1153058408234418329),(1205,1153058408234492057),(1206,118210252177561),(1208,217710416576588),(1211,122610177753243),(1212,1531277205727518740),(1215,1153058408100274329),(1216,215507366297616),(1217,309519165960714326864380141609),(1218,37783433377477285340905520),(1219,1153058408905760952),(1220,4612235508165166907412),(1221,37783433354950489835978772),(1223,1720444884832100414),(1228,12544348973407935283220),(1229,117110941851805),(1231,563017031751663720),(1233,136905372737737),(1234,1711437685778554909),(1235,1711436584387567645),(1237,3394583760614417907732),(1238,26105495556),(1239,8117414164280441471121),(1240,206716307046487),(1242,4464643542276626882582),(1243,1387141124380196884),(1245,131949784834093),(1246,563016480049242132),(1248,69827377963100),(1249,61147063951932887628704169165414842398),(1251,17114341557),(1252,7674638261116592070796),(1253,12550865071),(1254,12618104419007823659030),(1255,106115624067225),(1256,1878069770264944708),(1257,1697925785170124868),(1258,1387155418434150425),(1259,563016481794523228),(1261,17114325136),(1262,140754602934416),(1264,1148554810352214231),(1265,92362533871653),(1266,12618577332155284381778),(1267,15906611418),(1268,77380144830936419401334960),(1271,1148554809278390456),(1272,1531274456680013844),(1274,209460522156052),(1276,208915733127260),(1280,2361390423512235311120),(1282,17114300603),(1283,66524010659860),(1285,25233924209),(1289,1693423287000768553),(1290,12752068761),(1292,14429962393),(1293,36876591299175193877299220),(1294,1148550411231879358),(1295,1153061707440677054),(1296,1153061707172241598),(1297,572025880273846364),(1298,36574359943368872475140116),(1299,106115624018070),(1300,2580789),(1301,563016481794523195),(1302,131949516365865),(1306,16711647413),(1308,11585104751532957933594),(1309,1153027620096901293),(1310,140754200363201),(1311,123155771826201),(1317,1950159805868089352),(1318,1783495275789672464),(1320,10469515289),(1321,1139514621720797209),(1322,136903762042976),(1323,1153058406758056109),(1324,408356786708674301568382375699105685045252),(1325,1720497661725851761),(1326,3023157),(1327,9445818439365111021726),(1328,1720480069539733563),(1329,136902151151789),(1331,1153054008711545016),(1332,1153060605781278893),(1334,14093884494345543311407),(1335,216059739316245),(1336,3542063117819166556176),(1338,9445872496856035664072),(1340,1148557009912266936),(1341,3578875532376864342020),(1344,866660789736636187310775582740),(1345,111225861386506744799698985),(1347,1441187618846269481),(1349,12953542840),(1350,1008905276939993113),(1351,13909394535608566325298),(1356,140754468315293),(1358,1153027620231151665),(1359,15237582626913455136821),(1360,139100905971740),(1361,139104127500400),(1362,12886179865),(1363,9445818456959444811977),(1364,12618117933655130808342),(1365,14094316844858177667134),(1366,1148557009912447166),(1368,15054074455645969932308),(1369,49851485797593561216010795713260814340),(1370,6085386431465328322524682710548484),(1372,140202833862860),(1373,1153054008711545013),(1374,141304358969440),(1376,8117522257819062173820),(1378,33551713289879779272802320),(1380,96725429056286153989496857),(1381,117659892261016),(1383,93393688858179925933588505),(1384,115457101795695841719967806),(1385,141303418437728),(1386,141295700803680),(1387,8264992624863697272860),(1388,8855288435223476666396),(1389,32039854976030249744318489),(1390,1153061708447359191),(1392,572025880273756245),(1393,1441221704109383721),(1394,596745435989486164342141878325),(1396,123153691680853),(1398,35666780080896418228256788),(1400,140754468438109),(1401,1153058408100339905),(1402,1153060607526346940),(1403,1153058409979388057),(1404,14093884494345342271579),(1405,1139531116745236628),(1409,4686026979260921790480),(1410,12618104422856248696902),(1411,14093884496544566878295),(1416,77682892871232035357130921),(1420,12101573066945483841544),(1421,1252017190694215701),(1423,15237582629114894729310),(1426,141303955193920),(1427,1788098380413870100),(1429,208915598811243),(1430,3579060210200035606557),(1431,1121513418694000809),(1432,38387305887873854989656080),(1433,16711663797),(1435,93089243672380336876158980),(1436,1788098380413829145),(1439,140754200436905),(1441,1148554808472903833),(1443,14611532742964030554209),(1444,208915598630941),(1445,208915598680155),(1446,1148554810351878313),(1451,208915598762029),(1452,1121517267924459668),(1454,1697921938087542854),(1455,206716307161129),(1456,25233924137),(1460,1612353544764399663),(1462,972870438916137096),(1463,176479736864788),(1464,14020912673430140526628),(1465,572025880273846376),(1466,4612231007312170688537),(1467,119309360898197),(1468,544992733073653796),(1469,114860497212369227316109332),(1470,15385147566806989709348),(1471,12544348967910376710164),(1472,37782326446705131743641620),(1476,1148557009912398008),(1478,105564659916849),(1480,17114292408),(1481,4612235504316674449433),(1483,9187433411344698343468),(1484,12483272827),(1486,9335016377732713349272),(1487,17114267823),(1488,14020376775865171681388),(1489,1013431976647172250),(1490,99517144957015),(1491,14093884498194169970782),(1495,572019281593294921),(1497,138546049294381),(1498,563003285439946777),(1499,963840146829746249),(1500,1139532766213791901),(1501,4612235505416387403796),(1504,9445854494552153850025),(1505,1144036915731415198),(1507,119695462494940364351602718),(1509,12953542825),(1510,1860047126223577158),(1511,3173047162755119988752),(1517,9335047913369357680668),(1518,1788098380413829149),(1519,1878069770264682516),(1520,208915598860396),(1521,9482639858369324580908),(1522,140754468577468),(1523,1148557009912176828),(1524,131954817966121),(1528,1139531666635063469),(1529,16711688379),(1532,119858378547341),(1533,136902151209141),(1534,109962437992553),(1540,4612231018859996028987),(1541,544997681681383465),(1542,90673421260580225223573545),(1544,21542936694),(1545,1153027620096925880),(1546,106115020071065),(1547,1153060608667033787),(1548,572025880273756189),(1557,545000430460452912),(1559,12617949337),(1560,1387137825308483604),(1564,1153058407294967961),(1566,139100973129885),(1567,117110606307481),(1569,544992733476331540),(1570,1711436586065731629),(1571,12953551035),(1572,1711436585461456925),(1574,1711436585461579853),(1575,12618104422856248672329),(1577,589438353893290395652807965889937373880370),(1579,477897147441417632216276009013),(1580,12953567401),(1581,990910679572783257),(1586,74960485221614209822032022),(1587,1842001386330562564),(1588,136903493492905),(1589,1153060607123480733),(1591,940872212958121492494395097104),(1593,15032918041),(1595,11611119674),(1596,94569274712101),(1597,136903762026592),(1598,1139528917520195737),(1599,141303955308640),(1600,12102005421855090442248),(1601,1153058408301600921),(1602,90673605782061409068417053),(1604,1135030259721707545),(1607,14429790361),(1620,10469777473),(1632,3541982044229646614537)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076739 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d242e18bf90201 0x1f41b580c50e5a 0x1bcc373800b00ee 0x14bc2a081ed019a) (w 0x9ec1cf89c107aa 0x147403282390256 0x504496400b8032 0x12740b8407d9382)) (q (w 0x126425840c582fe 0x22ac5e740c5818a 0x14c000800f0186 0x1702000c0c50072) (w 0xc5c1b0848112b2 0xb6c34f85730002 0x18c42eb86e710ea 0x1ba440f86f30c4e))) (q (q (w 0x196c2ef851d0a5e 0x1d7c23d8a6f114a 0x1943a7844f0012 0x8e409580190a3a) (w 0xacc09a8283050a 0x1ba441e807d0016 0xa1400c851d0a5e 0x600581350506)) (q (w 0x12843b881d5030d 0x1ba441e839f125a 0x14bc032800100aa 0x2e09580190a3a) (w 0x2d5c1ee83ef15b5 0xa14374883d1382 0x6428e852f0506 0x40a987690016)))) (q (q (q (w 0x1aba000c27b00ca 0xf2c4a2400b811a 0x22ac34786af001f 0x1aa42b98a8106ba) (w 0x222c2af84bd0932 0x1d3c22781350016 0x21d440f86f310b6 0x414182850dce)) (q (w 0x27041f783dd0a82 0x14bc374883d125a 0x2b6a005c0190a3a 0xfbc005805396ae) (w 0x1ba441e89c107ba 0xa1400c851d0a5e 0x3c2af400b8506 0x1e3404686f7066e))) (q (q (w 0x1ba440f86f310b6 0x6428e852f00ca 0xa0c000800b00ab 0xa0c00080550482) (w 0x65c56240018032 0x24b42ba83dd07de 0x1ba441e85411382 0xad402b86e710ea)) (q (w 0x1964000800b824a 0x6428e852f0de6 0x1dc3b581f880fb 0x1c643bb81a900e6) (w 0x207c3a7844f02a6 0x15c37388750dd2 0x1d1412c8125056a 0x1964000812b00fa))))) (q (q (q (q (w 0x6428e852f0de6 0x2b8c073407380ca 0x113c03e80730ebe 0x194374881f0e9e) (w 0xad402b86e710ea 0x196400081250256 0x6428e852f0de6 0x6a416d839880e7)) (q (w 0x1e3402a808d0356 0x15c095807300fa 0x113c0048001056a 0x207c37986590e9e) (w 0x1b9c43a80650dd2 0x600c851d0a5e 0x19640058009899e 0x6428e852f0de6))) (q (q (w 0x15d40cb80e68017 0x1d3c227879d0a9a 0x21d403286e9103e 0xad402b80010dce) (w 0x196400481250256 0x6428e852f0de6 0x15143d840018016 0x2e1f78c4c8013)) (q (w 0x222a02ac59511f9 0x23f202bc45b062e 0x1963b7876d17c6 0x912039c5211369) (w 0x9ec39f807d84b2 0x336257855c818b 0x5fc0be800d0071 0x3361f780cc801b)))) (q (q (q (w 0x1cfa073c51f0a5d 0x4ac062410984b2 0x506245815c818b 0x57605f80c109fd) (w 0x20f44358be10a5d 0x103c01e80f082e3 0x15a0bfc30f01e3 0x15e2a3816b14de)) (q (w 0x1582015c9390055 0x2ccc3f441878d26 0x2f405d41d584f6 0x2cac0058ada83d7) (w 0x1ba441e800903db 0x160c22088c68473 0x1ca16dc5990b0a 0x161421182f78bce))) (q (q (w 0xdf6062879886e7 0xc3c3aa803d0055 0xccc18743998092 0x14c10982cb0e92) (w 0x2a405f82091156 0x241ac839900e6 0x1cb4369807280a7 0x1b741e080530e76)) (q (w 0x15641ea83ef0086 0x1ba440f883d029a 0x287c21183bf0a5e 0x166416d88fd0b0a) (w 0x151c2948367017a 0x5363fe853280a7 0xf5402187370eb5 0x14bc374883d0ab2)))))) (q (q (q (q (q (w 0x222a1ccc3670a3e 0x20f40048b2b0016 0x2f41cc814d0dd2 0x14e09a80530a8e) (w 0x1ba441e8ae90ab1 0x9fc029854701ce 0x31413d837d04fa 0x43f640c583aa)) (q (w 0x20da062c0c501cf 0x85c4f741d5881e 0x1bdc00788aa86fb 0x1c1437f885b0d1a) (w 0xbb41704399811a 0x1e1a176c47508de 0x241426d439f818a 0x44408980728757))) (q (q (w 0xf2e2cc8b3e8223 0xf5e2cc88fd0fa5 0x1b741e0802b18c9 0x1d0c16d834d007a) (w 0xac405e830f03d6 0x110447e8a1f06ce 0x18da0f5c5990b0a 0xccc63c8945030e)) (q (w 0x1614211836705b2 0xb9c05e83cb005e 0xfcc0f5859911fa 0x3141cf885907aa) (w 0xf2c01787b904f6 0x166447e82e7017a 0x21641ea83f303d6 0x1cfc13d80c5073e)))) (q (q (q (w 0xf5c42c83f3061e 0xe7c13d8599143e 0x494637402f8fce 0x146437b88170dfe) (w 0x61e42c83ef07ba 0x2504445854305a9 0x4d41c68001030e 0x41c42c83ef07ba)) (q (w 0x63c26d42d5811a 0x7b20c7c4df05aa 0x2e7a0f6c0090dfe 0x63c2c142d58442) (w 0x9ec01787e90b2a 0x1bfc0f6402f873e 0x178c0a0814a831f 0xa3c168819d032a))) (q (q (w 0x26b4324861b0cba 0xcdc00a85c10006 0x189c40f8945020e 0xfbc37986e910b6) (w 0x26f429781e503ce 0xe34000802f140e 0x2a34001c39f011a 0x76c33f402f818a)) (q (w 0x2ed43ee40c586a2 0xe001802f0283 0x1fb2017c08d140d 0x1fac001c0010006) (w 0x76e5f3830e832b 0x1fd20f6c4431771 0xc3c6827b1666 0xb46537864e851f))))) (q (q (q (q (w 0xdba16cc1390fc1 0x23fc639435186be 0xe7e0ca827b06df 0xf2e2c68a1f0f81) (w 0x1f421ebc58f11d5 0x1a1413983d70272 0xe7e0ca839f0f06 0x1b9c34985e71551)) (q (w 0xac3af84810a62 0x103c01e86dd0782 0x161450f8423061e 0xb6c287804906b2) (w 0x1484294838306ce 0xb7c3df402b8fe2 0x1f603e879c807b 0xc13e881f0349))) (q (q (w 0x1d1413d807d034b 0x1cc09c81350006 0x1ba408885e70256 0x9ec3c6828f0dd6) (w 0x23a203ec39f0006 0xbf617e828f8ffe 0xbf21efc0bb041d 0xb6217ec27b1666)) (q (w 0x9ec59982fd0b1e 0xbf6139824485b3 0x14bc379827b02b9 0x6943cb415d8a42) (w 0x57403982fd0272 0x14bc08886e9026a 0x1484079827307ae 0xc3a088c27b05b2)))) (q (q (q (w 0x5762b38a2117ca 0xdca0d2c0a900e5 0xb640888a3f0b1e 0xb5426d411184f6) (w 0x1f4088878685ab 0x10642b1407d873e 0xbb40614111896a 0x17342fd86690166)) (q (w 0x540d0819d0b8e 0x207c4b08941128a 0x79c416885b0bae 0x1bcc374851903ca) (w 0x1f842978a070dce 0x49403e808d071a 0xb660008139026a 0x281c0f28c3d0f29))) (q (q (w 0xb6447f87d70e76 0x1f4046827b0256 0x163414642d9832a 0x2f405d8828851b) (w 0x2ac434742ed8706 0x17b431b863f0baa 0x1e6413e89d503ca 0x163c2c2844105da)) (q (w 0x41c0ca827b0fc2 0x23416c838d06ba 0xbb609c813500fa 0x1a841fc83c305ed) (w 0x207c19b8317001e 0x1bcc374868b10b6 0x4e41768a070a5e 0x9ec16c835d0256))))))) (q (q (q (q (q (q (w 0x1f4046838d0006 0x5b647f816c85b3 0x1f440f6826103b5 0x4ac09c816d147e) (w 0x9ec0ca82d90b16 0x104416a8ac082db 0xdbc3e883cb0e76 0x2f40b6812b0272)) (q (w 0x654556800306ce 0x20a20b6c2d904f6 0x2cfc16a41db849a 0x7944d583d51582) (w 0xd9c05e81db0f32 0x2ab403e808d0006 0xb6413d81950b16 0x1fb40b6835d0706))) (q (q (w 0x7944d540038002 0x5b6004879280fb 0x242814195819a 0x6a444541db8016) (w 0x7b600480cd16ae 0xad432981710ca9 0x76a0b8c1b90956 0x217216ac2b5024a)) (q (w 0xb6641b81d583aa 0x8fc03780bf08b5 0xb6a037c5470006 0x287c2208a0502fe) (w 0x11dc285417f8b0a 0x21ac15a8533034e 0x156438286ff0cb2 0x2b2c3aa804307aa)))) (q (q (q (w 0x1e544ed854706b2 0xb6e153843f0afe 0xb6c176c2d913b5 0xc1b380bd02fe) (w 0x1f54605875482ff 0x243c3ad42db9596 0x3c618680f085ef 0xabc4ed804310ba)) (q (w 0x2b7416d42fd854e 0x5fe00180bd02fe 0x14a16dc90f0eb1 0x1bcc32c8125150e) (w 0x302c502879b16c2 0xb6c17e800305b6 0xd9c05e817f0b32 0x14e09c87dd0e7e))) (q (q (w 0xbb44ed80f11571 0x3c61b982af054e 0x8e20bfc90f0e59 0xbde17b8239835e) (w 0x5fc17b859901e1 0x1bcc32c8125056a 0x3c600185210a5e 0x157418c85431115)) (q (w 0x10c1ea83110ab2 0x1ba441e800906ce 0x199a0bfc5210a5e 0x3c40d5817f054e) (w 0x49415a8383017a 0x14bc3798659026a 0x5fa078c0030a42 0x6540d5876f0312))))) (q (q (q (q (w 0x4d4078873d0dea 0x196441e82b5024a 0x148429786f30dd2 0x2f43f4813900a6) (w 0x75402140538006 0x143c47e82a713b6 0x10e21f8c0b0fe2 0x3c632a886b16c1)) (q (w 0xd9c05e80431911 0xbf401540438006 0x2f41f583671816 0xfac02187d90006) (w 0x14c3a287f51912 0x1d940b8879a8057 0x75641b839c80a7 0x166421f82ed0b09))) (q (q (w 0x4e43cb822b05ef 0x110405d422b84b2 0x1d5410985850412 0x2ee2cc80bd143a) (w 0x14241df84a10f6d 0x1d54409893908ee 0x276c21f857f06b2 0x166405d82af05da)) (q (w 0x11ec02b823c8177 0x14bc0d485130a22 0x1a3443582b5024a 0x1c1437f86430cb2) (w 0x15e2a380030df2 0x8ac2a380bb18e5 0x15c4dd85568177 0x84c5cf841d00a2)))) (q (q (q (w 0x14c2a381710eb6 0x1dc40b887d50006 0x9643f480030176 0x6543b2405384de) (w 0x2ee092816c80af 0xfbc05d8acb01bd 0x49402b85470ab2 0x1ba432c883d056a)) (q (w 0xe0c290852f0de6 0x1fa400180bd00a6 0x1b82029c26f04b2 0x2ee001805781e2) (w 0x2ec56b82f715b1 0x2ee0018c0b0272 0x9bc05d80570ed9 0x6ac0bf40578006))) (q (q (w 0x196409a82b5024a 0x15c290852f0de6 0xc05e825900a6 0xb62029c73f0fd2) (w 0x1074644843f0b32 0x282a02bcb9f0fb2 0x6e415a865510d6 0x1ddc5d280570fe2)) (q (w 0xc3a287f504de 0x14c3af876b017a 0x304437040578056 0x15c02187d90a42) (w 0x1d143fa826f0eee 0xae001802b00a6 0x49409a81950385 0x2e82021c003056a)))))) (q (q (q (q (q (w 0x1d62029c2b5107e 0x6e40294057905e 0x9bc3f387711376 0xac51a800300ae) (w 0xf5423140538e7e 0x108c05f833513e2 0xb7c2b0838905e6 0x1a6c02bc35d0a4e)) (q (w 0x8452586750d22 0x22441da82170f72 0x16543e9883108ee 0xac0298c7306fa) (w 0x1bc3bd402b8fd6 0x2a405988d700e2 0x54c2fc823705a2 0x2f402189810b96))) (q (q (w 0x20f437386430562 0x196409a81250dd2 0x15c3c5895f0de6 0xad45b480430042) (w 0x196440f883d0ce6 0x1ba43788693105a 0x257c23f86e70de6 0xc3c5877f0a3e)) (q (w 0x752021c59909be 0x10fc2cc885907aa 0x2da41678b3680a7 0x216c2bd8125026a) (w 0x1b9c37986e9105a 0x1ed43f1852f08fe 0xe3400180530fae 0xd341874053811a)))) (q (q (q (w 0xf5423084670876 0xe0c1e0859910b2 0x10c1b380bd00a6 0x196441e82d48087) (w 0x257c029c6f30dd2 0xc3c5877f0f12 0x258400786f680df 0x61c2af885b0d1a)) (q (w 0x76c0d787050dfe 0x4d409282b50fde 0x193c0a5400f8006 0x26b42fd86170166) (w 0x25140f680150b8e 0x1ba442d883d0af6 0xbc29781e70de6 0xad4046838d001e))) (q (q (w 0x3e0018135024a 0x1ef43dd82390a5d 0x1c60018125056a 0x76c059c3990abd) (w 0x2ee09287ef035e 0x5459b847f16d1 0x20b442d857b128a 0x14bc37386f30dd2)) (q (w 0x4d4038800f0176 0xe3400182b5024a 0x5429d87ee801f 0x201c4a2857b16de) (w 0x2343298bdf07de 0x3e021806f001e 0xccc25c83010a19 0x1d0c0408775061e))))) (q (q (q (q (w 0xd4c23382b5034e 0xc2cc8aa70876 0xcdc00a870e8087 0x1be42d881f128a) (w 0x14bc0f386f30dd2 0xf741f78043005e 0xe34174885907aa 0xa9c0f54043811a)) (q (w 0x27541ea852f0f32 0x19544038bdf10d6 0x2341c680430ca6 0x282a021c00f0f0e) (w 0xc3c5878900a6 0x205c4ea8c7680a7 0x4940d78775031e 0x1c600182b50ff6))) (q (q (w 0xa9c0a4818900c9 0x275400587990a76 0x194c403883d128a 0x234227800100e2) (w 0xc05d82b480cb 0x207c068853a80e3 0xfbc0388653100e 0x1d0c3f7806510b2)) (q (w 0xfbc0374065811a 0x26f40f386f30dd2 0x234032802f0a5e 0xba40218053071a) (w 0xb341a4400f801e 0x10d2017c2f105e6 0x1a4c41e85610012 0xb7c017866b0cda)))) (q (q (q (w 0x17b435689e10f06 0xad409a81250356 0x137c22780030002 0x268c3bf84830042) (w 0x207c33780568003 0x194432986550d26 0x842ca84830002 0x1d2c3c189a30efe)) (q (w 0xb8c46c87d28003 0xb7c0c9402f801e 0x10e35d838d0386 0x17544b082cf0c1d) (w 0x2c9c2a1864b0c7e 0x30c2af888b015a 0x20402180210356 0xfbc1ee808d06ba))) (q (q (w 0x4d409282b510b2 0x52a021c5ff0006 0x26b459b86170356 0x15ec24f8945059e) (w 0xf740408043100e 0x49415a885907de 0x1ee4021c003026a 0x2794107405389be)) (q (w 0x27543cc82a70b0a 0x19443298693100e 0xe34017835d00a6 0x236459f89a30002) (w 0x6007859505c6 0x108c060844508c5 0x1a5433685610712 0x1f9a017c2df06ba)))))))) (q (q (q (q (q (q (q (w 0xbc2bd82cf0a76 0x1654046838d0fa6 0x14e42c83ef07aa 0x1eec0d780b30a05) (w 0xf741f787d300a6 0xc15a8859024a 0xc2c4c3853708ee 0x1d52029c5950442)) (q (w 0xba02bc7d5024e 0x15c0218bfd104a 0xb9442c88d907aa 0x14c1c6859505d2) (w 0x1d42017c0030f0e 0x1182021c7bb024e 0x10c1da834b1572 0xc017885907aa))) (q (q (w 0x43c380530b2a 0x83a000c02b001e 0x1e641538055049a 0x4329880713aa) (w 0xac0078787017a 0x40a08a8c8003 0x6bc1de40018056 0x43f5400f8fc6)) (q (w 0xa3c2c587e88003 0xa3c000402b8002 0x10e09c84c8805f 0xbc0218c0b05b5) (w 0x400182730056 0x1e62015c7870e7e 0x15442da402f93aa 0xd7434780538a9e)))) (q (q (q (w 0x15e20884d280ab 0xc3c02988771745 0x10fc4ed8463069e 0x1044227855311fe) (w 0x5a41e3888a80cb 0x14c11e823f02d6 0x1f5c1ae89f1062e 0x1dd4092813500ca)) (q (w 0x19622785530006 0x1a8c07483e31355 0x8fc0b484bd0c16 0x4d40f28053047a) (w 0xc3b68053824a 0x113c04680010aa6 0x18fc2ea86370c86 0x15c02a802b13aa))) (q (q (w 0x1754374852f00ca 0x18dc31f88070c86 0x9d43cc89d503ca 0x42a983d70ae2) (w 0x113c015808d071a 0xa9c0ae40558e7e 0x14c3b7405784c2 0x18dc321808d0006)) (q (w 0x4e44ea863f0baa 0xac2a987991532 0x1cfc000805700aa 0xc00787e080a7) (w 0x10c09c808d071a 0xac029858b0b1e 0x2dfa000c12b0002 0xaa44004003810e))))) (q (q (q (q (w 0x4073400f809e 0xae2c683068003 0x10e0dc8bb309d9 0x14e0f8807b0b89) (w 0x14a02ac31307ed 0x15145a340538d6e 0x43e3405792e2 0x2304421884080cb)) (q (w 0x1c604485bc80df 0x1e62040c6ed0485 0x2c4444640b39722 0x2f411088870442) (w 0x1963ac87e900ca 0x14e02981491671 0x155c0c881770385 0x20f411e808b056a))) (q (q (w 0x1bcc37486430cb2 0x1ba205dc5470dce 0x14b437386f318a6 0x2e642ac40bf8a8e) (w 0xe344a4852e8183 0x37e1f685d081a3 0x12fa073cb57168d 0x66c2ba40e9861a)) (q (w 0x29e2078c287047a 0x439541418766 0x140a0aec0190f9e 0x5a65a482b50242) (w 0xa2411f810f0aed 0xc741e484b2821f 0x19020b6c5570ab2 0x15720b8c81f107a)))) (q (q (q (w 0x88c4b441778956 0x88c05b88d682ff 0x63e0088b36830f 0x2cac5a48c490f85) (w 0x127403486ec8323 0x44492823f0aea 0xa64163419381e2 0x2d414d8a26832b)) (q (w 0x6ae14e811e8337 0x6d40fa862d0301 0xe3454f41818286 0x7561e889768387) (w 0x5ae2a6816b0bd5 0x25c20a2c1451031 0x76e5ab80cd0012 0xe340f5c6230a59))) (q (q (w 0x83e28b881083db 0x32a115c4ab03de 0x50c11540cb80f6 0x2e42115c487071a) (w 0x67466042378446 0xad40ac815f020e 0x155a11cc6270cb2 0x152126c5590bfa)) (q (w 0x1574279854508aa 0x20f42558b2b1022 0x14b437786830dd2 0xe341b5868e80ab) (w 0x1ba441e85590dce 0x1bcc42d884103ca 0x2e614480b884b3 0xb5a030c00100c1)))))) (q (q (q (q (q (w 0x8440ff426f8d56 0xb0c14d88b083ff 0xeec24a42738592 0xaa61d18538851f) (w 0x158a167c1b512b1 0x8b441c42d18b1a 0xb66404852e85ab 0x39a022c13b0089)) (q (w 0x79412140e780a6 0x12c24884dc85b7 0x78c149404b86ae 0x78e12982c30592) (w 0x201c37487fd0a59 0x25fa171c38d03e2 0x12ac4c142e98b46 0xbc62a2845a85db))) (q (q (w 0xb2416181d70525 0xbde0d084f085e7 0x7da17ec5c503b5 0x5604a8337002a) (w 0x9fc13e80471181 0xc061f288c0808f 0x295a183c299040d 0x15340c9430b84d2)) (q (w 0x28f4147884a8327 0x13602684da851f 0x1ba2188c2550acd 0x1ac4b8431397be) (w 0xcd61f9844a8667 0xcca19bc5471889 0x2d245958c49100e 0x20c41e82fc8667)))) (q (q (q (w 0x14bc50386e9012a 0xd262a3825885fb 0x11221a5c21b1825 0x202411543498692) (w 0x22c4163422b8892 0x22c415b820c869f 0xd5e23c899e841b 0xd42193c32706b5)) (q (w 0x147400c435187ba 0x145c28c898a86b7 0x175437f8b7a86d7 0xdac0fa863f102e) (w 0x39a1b5c3f30126 0x6a415a40e78a82 0x281c092818f04fa 0x1bcc42d81ef0cb2))) (q (q (w 0x63e0f2838d0a5e 0x23042e783c70a0d 0x1ba441e85470aae 0xdce0a183e686df) (w 0x4d40c7437d83ca 0xe661f289d6831f 0xe763cd8c470f55 0xcae195832f06ed)) (q (w 0x11c2077c18901dd 0x2b40614189905a 0xe8e05a804e873f 0x72a1dec1430471) (w 0x17620e5c22f057a 0xe601280390bbe 0x1f2a117c21b14cd 0xa4c12343bf8a9a))))) (q (q (q (q (w 0xf0e1338bfa848f 0x26aa1e4c0b50061 0xbf21e5c09307e6 0x6740ab42fd871a) (w 0xf4631281f682af 0x2d32102c2990409 0x8641604235846a 0x192c04a832487af)) (q (w 0x20f41994325964e 0xbce12882f28667 0x1ea41eec0190fd9 0x14dc2d082a487c7) (w 0x1f721f3cb8911ba 0x169415243b5876a 0xea43ee42a58b1a 0xfae2d487dc8753))) (q (q (w 0x1f721fcc59d0fb9 0x163c3ee440f8b5e 0x105e2d287dc8823 0x1f721dcc3b90fb9) (w 0xeb43ee44098812 0x106e2d587dc875b 0x1f7220ec4590fb9 0x10343ee440b8816)) (q (w 0x101e20387dc881b 0x1f721a6c34d0fb9 0x10ec3ee4435887e 0x10f621e87dc8877) (w 0x1f7221fc4410fb9 0xd543ee435386a6 0xd661ac87dc86ab 0x1f721dbc3b70fb9)))) (q (q (q (w 0xe5c3ee43a18742 0xfee1fd87dc872f 0x1f721fec3fd0fb9 0x10e43ee43ff87fe) (w 0x110623387dc8873 0x1f72221c45d0fb9 0x118c3ee444588c2 0x115622f87dc88a3)) (q (w 0x111a22cc4650fb9 0x113c2dd4447889e 0x117622785b288b7 0xa92227c44f0b71) (w 0x10245ed42a58b4e 0x4462c6811088bf 0x2572139c21904e5 0x149c62744618a4e))) (q (q (w 0x11961588c5688c7 0x3c2087c54d021d 0xac457240f18a9a 0x106291804088cf) (w 0x1034234c3fd061d 0x11be1db844088d7 0xdea238c4090acd 0x18223ac09d0812)) (q (w 0x6f4461447b86ce 0x122e63d88908913 0x224224ec3530a19 0x295429c44b18772) (w 0x1c8a25cc227096f 0x1ea404c84c78002 0x50c5678c308993 0x2b3c0fa44cf836a))))))) (q (q (q (q (q (q (w 0xd3422044d3811a 0x136e1dc8538869b 0x137629082d91045 0x13b402a81a10321) (w 0x1bbc41e868317c2 0x15608384ab0dd2 0x212a083c085099d 0x99455d419198f6)) (q (w 0xa414c896c899f 0x139605b821b01b2 0x159a1e4c0490791 0x1264259445f88be) (w 0x1a420f44e7863a 0x126c16d823d021a 0x1612034c0110c0a 0x124424e410d886a))) (q (q (w 0xb6e40789a6847b 0x65220fc5471089 0x273c0e7449d86b2 0xc261a9830889ff) (w 0x161222fc41108bd 0x2062281c2af087e 0x14f2071c0e101c6 0x82a285c493076a)) (q (w 0x10202ec22d00ba 0x78402540418852 0x21d455584508097 0x37c37383d506b2) (w 0x37e2a0852b0ba2 0x24ca0f0c40511d1 0x15415a450d90d6 0x15629686f30cb2)))) (q (q (q (w 0x11fc23082df16b9 0x143e204856288ff 0x150c18c82fd0965 0x22bc4e9855d122a) (w 0x14bc374883d0012 0x127c12542fd871a 0x12762d8849c8497 0x289224cc49908fd)) (q (w 0x1446042838d07e6 0x9ca289c40f05e5 0xfac139453b8b62 0x15662d882c68aaf) (w 0x15be01683b101b5 0x11022b8c3b71211 0x73a2bdc3a906a6 0xb0c16480fd022e))) (q (q (w 0xdc208bc2250132 0xd5422c4371836e 0x17141b88bc686ab 0xf9417e45878252) (w 0x20f412581da85fb 0x1bcc374885b03b7 0x20622cac52f0b1f 0xbba2cccb570292)) (q (w 0x15aa177c319062a 0x5cc074459d8812 0x584013819481d3 0xfcc0b84195843e) (w 0x9c14c8a148b3f 0x58610f81cb02c2 0x9cc10f820d0329 0x2ebc3f3416182c2))))) (q (q (q (q (w 0x64c42041958fda 0x2c0c06441939046 0x13b418a8059094a 0x6e4141828509e2) (w 0x1b9c43a84cb0ff6 0x1bbc34186f30cb2 0xa0451c40599266 0x67c30e40c98a9a)) (q (w 0x23c28f8189179a 0xe2428c836503e2 0x1b9c379869310b6 0x23e28f82df08c2) (w 0x190c06480f51081 0x3d6379885b0dce 0x34c2bb80f109f5 0x1bcc32188750cb2))) (q (q (w 0xa042a6835b0dce 0x2af42f840d383ca 0x323c3e941898772 0xb41db8308833f) (w 0x83633c86a48397 0x72a141c0b50c99 0x77c0b141cb8922 0xa1610c82c682c7)) (q (w 0x12a050c0a106f5 0x17c2025c2990572 0x2bc35242b98772 0x187c1c484630cf2) (w 0x102c1bb430985be 0x19ec27c853688c3 0x13e61188bc08923 0x19a27dc40f1095)))) (q (q (q (w 0xb9c0e5451985be 0x6840cb82b48397 0x15de1cb8376832f 0x158a0cbc19709ad) (w 0xfac23844d78826 0xc6418a82f488e3 0x8f62d8823c862b 0x190c0f2838d0325)) (q (w 0x2f0c220419390ea 0xa6c14c806306aa 0x139416182c9053a 0x16c408b4063876e) (w 0xd565958818822f 0xdea177c2ef0965 0x15f422a45a1872e 0xf64457457d8882))) (q (q (w 0x11c43d445a58a8a 0x1dc17c87e88b53 0x1d845e5879e8b57 0xcf427981b51222) (w 0xe3424285311142 0x12842d3839d0fd2 0x1dc42d588671106 0xe763d487250b52)) (q (w 0x1ea41ce85a311c9 0x23942d384be873b 0x1ea41ce88670d56 0x12fe4288786873b) (w 0x12fa279c6df0e11 0x9b43d4439d873a 0x1ba4499439d873a 0xe743e344bf900e)))))) (q (q (q (q (q (w 0xcc61988614873b 0x11e4265854d0a66 0x16ae1d6837a8b53 0x16522d7c38d10a9) (w 0x4a427545b3871a 0x109e2138af889d7 0x222a2dac397071d 0x118c1c58363015e)) (q (w 0x22e43f640af85be 0x19843cc43638432 0x118e63d85388717 0x1dc22dbca551175) (w 0x103c164426b84d6 0x16ee20784628b73 0xc2062c0c50ee1 0x1dc208ec049023a))) (q (q (w 0xfec22245c384a2 0x7643b845c78876 0xc2e18587708bb3 0x6fa2eeca690ee1) (w 0x60a0dfc51d0862 0x298c3d441838856 0x4e40dd87228863 0x6d43d241bb8862)) (q (w 0x177e0f28b2c8863 0x5f400283210071 0x2d5c023403982f6 0x205c31786ff11de) (w 0x1c00281f70c7a 0x2d5c0238940800b 0x620bdc2b50252 0x1bfc374817b123e)))) (q (q (q (w 0x1adc0f78817100e 0x22942ed8005004a 0xad40a189810b96 0x6c409481390276) (w 0x5642418038800b 0x960a185d30c5e 0x24541ec83e91031 0x30c40f7800703ce)) (q (w 0x94380863d16ae 0x4cc0a1819d0332 0x6c409c813b056a 0x25444a04005800a) (w 0x4a409d82b510b6 0x1dc2003c1b10cb2 0x17a441140258376 0x5ee25586108073))) (q (q (w 0x1ea20bec35308dd 0x94416241bb8032 0x99408b41d983b2 0x45e1ea83f30e7e) (w 0xd0c214842d1005 0x79e23e84cb067a 0x11b433c81830cc9 0x53c28a85491606)) (q (w 0x79c15185790ae6 0x1a4c4168875084e 0x132c19e83430676 0xd4c22c41e788fa) (w 0xc64009867684a3 0x15744e881710a86 0x4e41e8009115e 0x150400c835b1021))))) (q (q (q (q (w 0x3be077877082e3 0x1aca069c0f501a5 0x3d637388750a82 0x20f42a081d30499) (w 0x6449d80f50dd2 0x93649d801883a7 0xa8e00c80d31275 0x13aa190c8d50ee1)) (q (w 0x11ac16843438b82 0x1a61f4806886b7 0x172a213c46b0ac5 0x4ec0948bc7035e) (w 0x184c1ed813c835f 0x4f619e84bd1116 0x1dc20e2c1c50ee1 0x18d41c2427184e2))) (q (q (w 0x1fac63e873e870b 0x15ea1edc7c70fa6 0x90a216c4170812 0x38e0bc84ad01c6) (w 0x13ea0bcc54915a1 0x26ec1b5446d8772 0x1d434d838888df 0x7a4070807906ca)) (q (w 0x38663b877080eb 0x319a0f4c4650ee1 0x34417c836f0292 0xd961c681e50a5e) (w 0x6ca232c9bb1259 0x228c3b8401d803a 0x98e13187708367 0x1dc212ec25d0ee1)))) (q (q (q (w 0x75c3b8426984d2 0x95e12b877083af 0x9e212fc25f0ee1 0x5cc13b427982e6) (w 0x12ee25d877084ef 0x1dc201fc03f0ee1 0x9d43b841d183a2 0x12f60b984c084eb)) (q (w 0x1dc20e3c1c70ee1 0x26bc3b8403b8076 0x7260e487708983 0x1dc2052c0a50ee1) (w 0x254c3b844fb8d8e 0x152631987708a2b 0x1dc22b9c67d0ee1 0x5cc5c6457994ae))) (q (q (w 0xa3614687708bc7 0x1dc2015c02b0ee1 0x1b143b845e797e2 0x119e23387708bd3) (w 0x1dc22f5ca3b0ee1 0x144c3b842f385e6 0xdb61b687708a27 0xe72085c10b0ee1)) (q (w 0x7643b8417382e6 0xe7610b81b283b3 0x1ea22f9c52907c6 0x131c3e345f5898e) (w 0x17cc55e84b1098f 0x2af4245839d0f52 0x96012848b8be6 0x17ce51a82630f51))))))))) (q (q (q (q (q (q (q (q (w 0xf722fdc5f50f8d 0x32a424543dd8a52 0xe743d488890132 0x17f61ee87a88917) (w 0x940008b970145 0x132405145ff9112 0x165c3d485ff0e3e 0x28e2458889004a)) (q (w 0x14a4051815d0be5 0x131a051c48b004a 0x2ddc1054025804a 0x28c4448025045a) (w 0x1a3a012c39d0f52 0x1242051c1e5071a 0x17ea0aec593043a 0x164c231815d0772))) (q (q (w 0x8b611185930a72 0x161421f810d07bd 0x17ea086c22d0b26 0xe760ae822d18f6) (w 0x1c8c528840b0af9 0x276c1ac839d0bf6 0x5743d4822d021a 0x1ca400087cc821b)) (q (w 0x216c0228822845b 0x1bc38280830cb2 0x1c8a041c3e50602 0x5743d4839d8272) (w 0x140af43df821a 0x18f440b85d30caa 0x122e0a181b103de 0x1f1a11bc23707bd)))) (q (q (q (w 0x12461ef85931076 0x131e1ef85930be1 0xe342a383e50db5 0xd743cc81e5021a) (w 0xf7c26383a70fa6 0x8d41ef44c98922 0x9d44f1801a846b 0x1cfc088830f0e6a)) (q (w 0xd742c987990126 0xf7c26383a70fa6 0x8d426487eb0922 0xd740f2838d1436) (w 0x131c1d387d30922 0x73200dc79907be 0x18f43178c0d0476 0x9d42b1884d0942))) (q (q (w 0xc3c00d8735080a 0x1d642ef873f0222 0x1f4c26487eb046a 0x1e640f284c7074e) (w 0xf7c0ae87a90b26 0x6e11b8491021a 0x6c3c3805d07bd 0x22d43f6401b8b26)) (q (w 0x1ea4117826700bb 0x1f1c3e9801b07ba 0x43610582d5074e 0x8ba088caf70f71) (w 0x1ea42a5873f04da 0x17416f81c10852 0x1f6a0aec01b0fda 0x1f4a0bfc01b02fe))))) (q (q (q (q (w 0x5fc0e087a912d6 0x1f1a088c11102ba 0x20ec3e7415d92fe 0x14a40ae87a90032) (w 0x4343c381110036 0x4342d683e2821b 0x1fb2086c01b0a52 0x2fcc3cc41118036)) (q (w 0x14a400d83e282bb 0x7060b0875882ff 0x1162105c1991819 0x4760e78505023a) (w 0xc6024811b0061 0x11041e6896b0899 0xc400d835908b2 0x13e429e811d0ab2))) (q (q (w 0x106c57b817f0466 0x156414c810d0772 0x8cc27c853d023a 0x106c1dc8af702fe) (w 0x6c1ee4031821a 0x4361e187ea8093 0x1ae208dc48d0a6d 0x1cfa08ec26d0e6a)) (q (w 0x137c2d6811d025a 0x1243d480310e46 0x2cfc3ac411d8fd6 0x5fe02487a90b5a) (w 0x15344ea80a30c6d 0x4345ce87870f32 0x29543e387d306ba 0x1c8c00d87ed18f6)))) (q (q (q (w 0x1243d487eb0062 0x1ea42d68539023a 0x13143c3410d8092 0x1ea42d6802505e6) (w 0x9a42dc411d8092 0x8d602487a90bb2 0x1ee211bc4630f8d 0x1243d485ad0236)) (q (w 0x126c13d89248237 0xc542598643058e 0x107c1af866d0c6e 0xfcc1e5844b0dee) (w 0x144c39f808d0f32 0x176408e82350f0e 0x1243d485ad004a 0x11dc086811109be))) (q (q (w 0x46c24787590042 0x29c4283836a823b 0x74082814f0bda 0x174c061835102b6) (w 0x18fc31e86030baa 0x30e04689e3128a 0x133c1ae8b930e7d 0x30c3c384b90fa6)) (q (w 0x123c3ac8021023a 0x1243d485ad08ee 0x46c08681110a82 0x1243d485ad0a6e) (w 0x4161a682d68187 0x1ea42d680c3046d 0x7c05740c38092 0x18fc1f486930ce6)))))) (q (q (q (q (q (w 0x794426892b0c6e 0x10a429187870286 0x1af426884d505be 0xbac3e3401f8906) (w 0xc2c3cc801f1336 0x16b4096873f03c6 0x1ea4088810d0186 0x7e08d817f0092)) (q (w 0x2aec057c2650e7d 0x1243d485ad025a 0x1f1c5da87870186 0x16b400f87d3111a) (w 0x30c08680490f52 0x7c0188722803f 0x14a410e83e2803f 0xdda00dc01f0036))) (q (q (w 0x20f4073401f820a 0x1a4411403190b6 0x79440a85471182 0x114421c83c08093) (w 0xb2c64040698882 0x30e1cb85770882 0x136a03cc079073d 0x79426940e7957a)) (q (w 0x43610d85dc820b 0x25c2088c5b102f9 0x240058b2b064a 0x14745364009893e) (w 0x4fc02985ca8017 0x4760dc80548237 0xbd209fc51f08f2 0x1504583414f867a)))) (q (q (q (w 0xfdc07285cc82b7 0x23041b785cf0292 0x20f4379885b1046 0x103c25c40e58dd2) (w 0x78e20784b082ff 0xdb211acc150e7d 0x50c6424237881a 0xa642f4423b836a)) (q (w 0xd0a132c09b0982 0x127c0b28159033a 0x196442d8627024e 0x22093c1b10286) (w 0x151c0bd4009907a 0x6c3f4417b83ca 0x35401383a284cf 0x102c39f402781b6))) (q (q (w 0xb56635873e8597 0x1cfa17ac2690e7d 0x316c39f409b8136 0x56a185c3d507da) (w 0x23040adc6f910ea 0x12ac18580cf0f32 0x56e0ad87ec862b 0x56c4d283150e7d)) (q (w 0x56c2aa43158fda 0xc2c18a87ed0a82 0x56e00d87d30fce 0x1252185c01b0fcd) (w 0x253c0ad431582c2 0x154c00d844f0466 0x320c3d1415b8f8e 0x56c3f685290032))))) (q (q (q (q (w 0x11620adc15b1076 0x320a192c4411786 0x316a0adc15b081e 0x56c2fe43438816) (w 0x56c1d987c682b7 0x17f417487ea82b7 0x17f20adc7c702b6 0x1f52174c7eb0d82)) (q (w 0x1dc17d435185d6 0x1a344318999124e 0x1ed4271835d0852 0x8cc5db85230f76) (w 0xbee00d83510036 0x150419e86fb06d1 0x1ee4265852307ca 0x1fb417282fb0616))) (q (q (w 0x14a41f1815b05d2 0x103c18a853c85d3 0x643d4801b0466 0xba63f682e90a52) (w 0x1743e98233129d 0x1760ad82331176 0x1e6439f81e50319 0x18c21882f304d2)) (q (w 0x11dc2a081e30f0e 0x103c29f850b0eb2 0x159a031c30b0466 0x56e135823708d2) (w 0xba402e840f1871 0x1f4a02ec52907c6 0xeec00d87b9032a 0x17602e83a70772)))) (q (q (q (w 0x15041f284ab10fd 0x1f4c3f5833d0852 0x126c376418d8f72 0x78e11982f2832b) (w 0x8de02e83bb0b91 0x1562073c0e700b9 0x271c3f642e9839e 0x27e04f873e85f7)) (q (w 0x1eba18ac0190f59 0xad215fc77d057e 0x194c31880070416 0xf942ae8b7d0e0a) (w 0x82e0a184ab0372 0x13ba0edc80703b5 0x6640d0800d0676 0x11ac228400d8b96))) (q (q (w 0xd644ee433b882e 0xb4219dc4170676 0x10ec49a833b083a 0xff422242d18676) (w 0xb4420b830f0876 0xc3a168c35b096a 0x12043ac433b869a 0xd6e03087c686a3)) (q (w 0x105c213435f8f52 0xdae18784b506d3 0xdbe168835f0fd9 0xdbc1d6842d003d) (w 0x105c1b583fd0e46 0xdac0f08aa4803f 0xd7a00fc01f082e 0x105c22287ed072e))))))) (q (q (q (q (q (q (w 0xdac1fe843905a2 0xdbe53a835e83c3 0xdac1fe844306a6 0xdde16887ed082e) (w 0xc921b7c36f0fd9 0xb4420b836f06a6 0xdac1bb843d03c2 0xc961fe856283c3)) (q (w 0xdbe3cc812b05a9 0xf4c06e80c90f0d 0x21d41b785ef0846 0x147449d86e70c86) (w 0x6c1fe8315003e 0xeb4391836b082e 0x1ea416887ed03c2 0x7e16887ed06be))) (q (q (w 0x7c49e88e50141 0x28620b836b07fa 0x201c37483050a61 0x954472873f0716) (w 0xb443f6851d08e2 0xea43c38417003e 0x7c49e87230142 0x1fa420b836b07fa)) (q (w 0xeb453a40a18036 0xdac1fe80a102fa 0xdcc0e040a1882e 0xc443cc40c983ca) (w 0x105c0be87b90192 0xdac1fe801f0a2a 0xff400f893d0f0e 0x6c3f4836b082e)))) (q (q (q (w 0xff4471801e8193 0x7aa0bec41706d6 0x1f1c3c3835113c6 0xff400f893d0a2a) (w 0x1c8c050836b082e 0xb443f6851d0192 0x21c042878083c3 0x14ec0258284810f)) (q (w 0x105c00f82d103be 0x10cc3c3404b83c2 0x1e04618875283c3 0x14c4379885b03c2) (w 0x3240344087810e 0x12c1b583fd0142 0x21a025c01b082e 0x145424e821906a2))) (q (q (w 0x1cfc28e8417127a 0x1fb4064872302fa 0xdac1fe80a105a2 0x12c00f83690a02) (w 0x1102025c01b0fd2 0x8c41a7406986b2 0x2141898932810f 0x3262a382dc8143)) (q (w 0x14ba0bec4030e7d 0x7862a0851d0662 0x16fa0f5c3430e7d 0x101439f428589ce) (w 0x119c2c7893a85a3 0x216c41e804885bb 0x24c19a43118c86 0x2fa400d81668627))))) (q (q (q (q (w 0x1bfc30041678902 0xcc64fa892c862b 0xc7c31e862f14b1 0x1f44a880330302) (w 0xcc2019c1b503ca 0x40439f41818956 0x1e1c08b85d08203 0xd7c3e3851d05ba)) (q (w 0x45e02587eb0a82 0xb761af82dd0f8d 0xaae3f482ab07c5 0x1cfa18fc0851861) (w 0x5ce042808d02e6 0x1f4a198c1610e45 0x14843c387ed0356 0x9920d5c38d0a3a))) (q (q (w 0xf5439f87c704d2 0x6ac46082db0602 0x1fb2132c6e9107a 0x6742e54269886a) (w 0xcd615387ec833b 0x4bc090806b0339 0x189c1de86e102b2 0x1224379865910b6)) (q (w 0x12141c681430a5a 0x121c02a4159837a 0x6c41de419d8362 0x97612e873e837b) (w 0x4a436b82fd0f0d 0xe643798659056a 0x13aa1a1c52f0b4a 0x121419e82b305ee)))) (q (q (q (w 0x4c377868305fa 0xc641a186790f0e 0x16941cc89d30a86 0xf9429786e9115e) (w 0xaa009c51f0f8e 0x13a439f858704ea 0x207c00a849f0cb2 0x14bc379885b0dd2)) (q (w 0xf41c4402b871a 0x67c145810b06ba 0x4394838d043e 0x161c01ec75f0d26) (w 0x1b9c3f3802b008a 0x127c32c81291046 0x2104374881f002a 0xe3429786f310b6))) (q (q (w 0xae3e380610fda 0x127c32c85c5035d 0x216c374881f002a 0x1f1c1c6852f0de6) (w 0x11ec3f6402b8056 0x5600a85c48217 0x1cfc009802b01c1 0xace3e3878709d2)) (q (w 0x121c3ac821f0165 0x25040d0845309e2 0x1fec0dc813b0226 0x1a0c37986590566) (w 0xac1c6852f0dde 0x42c391856d0026 0x2ce3e380010f0e 0xa942c282a70f31)))))) (q (q (q (q (q (w 0x1f1c08580b30fce 0x4c3c3802b0846 0x49a015c0130fd6 0x69446b40b3890e) (w 0x1d7c0d0c21f033e 0x127c2c3879d0166 0x1bcc42d865902ca 0x4394838d0a5e)) (q (w 0x6bc24f80148167 0x1cfc067879d002b 0x1bcc42d865909d2 0xe3429786e9103e) (w 0x1f9c0a887ed0166 0x1f1c00987870056 0x4a424f80448167 0x1d1a022c79d1046))) (q (q (w 0xf20a8c7c709d2 0x1e7402288410252 0x216c32c86e702a2 0x1e1c1c6852f0de6) (w 0xf605980130f8e 0x172c0cc8ab31819 0x4ec35b81290bc2 0x213437081b10286)) (q (w 0x161c3ce81a10ebe 0x594030849f0fda 0x4c0008729007a 0x18c442d865909d2) (w 0x1e1c1c6852f0de6 0x2ad2009c02b0f8e 0xad409d84eb0332 0x1adc2e085e106e2)))) (q (q (q (w 0x67c4f1403d83de 0x17042fb80b11552 0x1b9c34984e9007a 0x439186310cb2) (w 0x1bcc42d849f02ca 0x1f1c094838d0a5e 0x13a43ff873e807b 0x1163c380130f8e)) (q (w 0xa3407080150fcd 0x1bcc42d8659008a 0xe3429786e9103e 0x1cfc015803d0216) (w 0x4c3e3878709d2 0x8ec252813c8027 0x2e407889c30262 0xa7c35a862f0d06))) (q (q (w 0x18fc31e864310ea 0xe340f289b70c6e 0x41c04981b50286 0x5bc1438574802b) (w 0x1fb2015c54d0a3a 0x104c1b6403d8822 0x171a030c30f008b 0x1c441140b198f6)) (q (w 0x33c3cc88411592 0x1bcc32c885b0196 0x4ac39f838d0a5e 0x1b0a059c18f00e3) (w 0x15ac19580e903fa 0x2e6205879904c2 0x2e43f587fd00a9 0x1cfc00087c7071a))))) (q (q (q (q (w 0x1f9c0dc80b30256 0x1a4007405580e2 0x29343f68ad50a06 0x43e3840b026a) (w 0xb64029400f89be 0x4ac39f838d001e 0x154059879900e2 0x46a007c38d1856)) (q (w 0x4ac1c6812505b2 0x1c400781a9036e 0x137c0cb847e801f 0xe5c3e983a90f72) (w 0x2d5c32c80010f8e 0x14c36586e9107a 0x14bc379885b00e2 0x3e2b6838d001e))) (q (q (w 0x1563f387fd0239 0x3c3f680f50abd 0x4038805300aa 0xe3429786f310b6) (w 0x13b426587ec801f 0x1ff422f84a10372 0x7c130856b0fce 0x1bbc341800f0fd6)) (q (w 0xe34158840b0a5e 0x4ac39f80010f8e 0x4e4059879900e2 0x7e21d87ec801f) (w 0x4e409584610e7d 0x31ea029c0010f8e 0x43e380530272 0x1fa2029c00f0fd2)))) (q (q (q (w 0x3c1334055801e 0x2c40ba849480d3 0x1940a9806900a6 0x15455e8c7b0a6a) (w 0x1f1c00780190fda 0x22000c1390002 0x440a54009900e 0x6bc0f881ef0c32)) (q (w 0x3e0f2865910b6 0xe404180950b79 0x1bfc346829500de 0x14e1f283010252) (w 0x2734420842b0515 0x194c34988070ac2 0xb7c000838d0ca2 0x2c64427802280ab))) (q (q (w 0x176c125863f0ce6 0x402a813b035e 0x8e1ae833d03ca 0x17202ac63b012d) (w 0x14a400b40659686 0x17e02f8326802f 0x172034c0250fd1 0x50402e4071830e)) (q (w 0x1760c4805c8107 0x8f204ac3b709c9 0x12940b5409783be 0x2ce1db82508163) (w 0x9a05cc0010545 0x12140a74027843e 0x33e29084988197 0x10c203ac0ad00e9)))))))) (q (q (q (q (q (q (q (w 0x153c05140ad88fa 0x3861f5815a8147 0x2f1a07ac3950031 0xf1c06341078252) (w 0x42e00081bc818f 0x37a08dc52303cd 0x149c18440df8a3a 0x38e25280e2823b)) (q (w 0x1fb2092c5970fd9 0x16443f641358b16 0x5062c687ec827b 0x1fb20a1c59b0fd9) (w 0x13643f6414b8afe 0x54614e87ec829f 0x1fb20adc2970fd9 0xab43f6416b855e))) (q (q (w 0x61e15087ec82df 0x1fb20c4c3f90fd9 0x160c3f6418f887e 0x6862c287ec832f) (w 0x1fb20d2c5810fd9 0x15b422641a98b12 0x6de2b6845c835f 0x1cfa0dec56d08b5)) (q (w 0x3b439f40eb81d6 0x79e20c873e81db 0x1cfa0f7c4150e7d 0x26439f403f807e) (w 0x7f6136873e8133 0x1cfa11dc2530e7d 0xec39f423d84c2 0x92e1ff873e8077)))) (q (q (q (w 0x1cfa128c2750e7d 0x3ec39f40fd81fa 0x3fe07f873e81f7 0x9da129c0f304f1) (w 0xcfc25b40f381e6 0x3b607680ee84c3 0x65a077c3350489 0x88c041426d8986)) (q (w 0x6a619a81a88107 0x92213ac335040d 0xb2c1bc424981d6 0xcd40cb42778136) (w 0xa2e0be837a84f3 0xe3421080090dd1 0x7ae1d681ea8013 0x3fa055c0ab05ad))) (q (q (w 0x9a41c840ff8076 0x2db40e2428d872e 0x15a2016c3b1005a 0x15a20e2c1fd03ce) (w 0xcc20f3c1fd05a2 0x5440cb4297825a 0xa7e0a881a0853b 0xa862d88151058d)) (q (w 0x147c151c3d513ad 0x1a402584a10fd6 0x1a6025832f097a 0xa8e28f84a10545) (w 0x1562153c3fb13cd 0x9a42da42ad844a 0x6961e681a4855f 0x257c12583130dd1))))) (q (q (q (q (w 0x1f1c034830f0f0e 0x12c15387eb0f72 0x279a125c267065e 0x27a20d2cad3034a) (w 0x13d4125835315a6 0xafa0d2c1a509ee 0x99c0258069053e 0x2b4c0d283cd07f6)) (q (w 0x1a4151822c80d3 0x6941e683fb0166 0x99c0258ad30496 0x288c02587ea80d3) (w 0x1a413384a107aa 0x86c0cd82e880d3 0x69613484588167 0xf340e781af0541))) (q (q (w 0x52a0cdc4590336 0x116428483cd035e 0xcb4080406980d2 0xd6c1d884748297) (w 0x73e61f835a835f 0x73c116c1331541 0xd4429941af835e 0x294c39141cf8032)) (q (w 0x1284541424b835e 0x12c2ce8a2d0fce 0x1d64125835b0032 0xe740e786ef0d06) (w 0x1e620d7c7eb035e 0x243c12d82710726 0x7ea0e7c04b0fce 0x6bc0e78213045a)))) (q (q (q (w 0x1c1c3f541af8fd6 0x4ae0958722839f 0xad402581b90fcd 0xeb409542138266) (w 0xd6c204830d0d86 0x4cc138835b00c2 0x4cc025814c80c3 0x184109865510d6)) (q (w 0x73c0d787eb0032 0xdfc137856a80c3 0xd6c04f8aa11042 0x159c49a81bc829b) (w 0x6bc030814c839f 0x2e43cc40618fd6 0x15aa0a6c0610f0e 0x26c145823d039e))) (q (q (w 0xec40a681331042 0xac41ad80190a52 0x1c8c0008786829b 0xefa0a6c061029a) (w 0x12c3f387990502 0x145c3e541af8032 0x9ec03b87fd12b6 0x97c2f3824515f6)) (q (w 0x6402587fc839f 0x6402c819e845b 0x8e202cc0010e46 0x1643ac89e3014e) (w 0x6e4116852d0de6 0x6bc3c38001039e 0xea402584090fce 0x18428e835b029a)))))) (q (q (q (q (q (w 0x1643ac414d8032 0x1e640e7801902b2 0xeb420487b901a6 0x14b41ad80010e46) (w 0x6428e804b0ffa 0x67a02cc04b0fce 0x29c3ac821f0082 0x1c8c1ad82a505aa)) (q (w 0x147429786f30002 0x29e00c80b90f32 0x29c0de813305a9 0x1643dc80b90f32) (w 0x64294835b0562 0x29e0a5827680b3 0x1840a680590f0d 0x43c59b40598fd6))) (q (q (w 0xb1a030c38d01e2 0x247a05cc1510312 0x32e01080cb030a 0x1432069c7fd0fd1) (w 0x1a0a5c6ff08ee 0x6c4313800502ae 0x2ea002c6590dc2 0x190c0f288410092)) (q (w 0x2d2c379885b0dce 0xc3a003c6e9107a 0x159c024cbe505a2 0x53619087ea8177) (w 0x26604c809f0bf5 0x4aa04fc2b1029a 0x27e0a6809f013a 0x27c0a6cc2f0bf5)))) (q (q (q (w 0x27e15887eb04e2 0xac41af825701dd 0x14843fe80c881df 0x196427084df033e) (w 0x1f1c1f988c10e0a 0x326158827b0bf6 0x55e114809903f1 0x8540ab80c9040d)) (q (w 0x17ec01287e9013e 0x32607787990562 0x692077c2b10299 0x13c56983590742) (w 0x1f4c08f816f0266 0x1bfc43582830dd6 0x95c1f987991182 0x3243f380ef0452))) (q (q (w 0xac43e385fb06be 0x20d401287e9013e 0x264100409f8256 0x27e158809f0452) (w 0x32615880991055 0x3be15880990d99 0x22420a6c0c90739 0x17ec0a68c7b18fe)) (q (w 0x1fa400c82b10192 0x2640d687ea829b 0x4743dc41578562 0xfdc56a83c50af6) (w 0x30440a84fd063a 0x2d5c10081090f32 0x1f9c3498659107a 0x67437386f30dd2))))) (q (q (q (q (w 0x16843e985210a5e 0x17ec2fa80990272 0x1d6415880c90e46 0x5340ab809f01de) (w 0x3be0f7830e8133 0x17ec04c810982fa 0x82204cc2b10192 0x20d409540c9866a)) (q (w 0x2b540d0411d8132 0x2a8c0a085628273 0x21bc10941418fce 0x17ec10a8099013e) (w 0x1bcc32c82b1023a 0x253c3e9414d8dd6 0x17ec10a814d02af 0x8320a6c2b1023a))) (q (q (w 0x4cc090883d019a 0x22bc37485450a86 0x1f4c03985210dd6 0xcd4064811f0152) (w 0xd7c2fd809f042a 0x5343f583f30562 0x1ce04c811d0f8e 0x1d62066c3351429)) (q (w 0x1f4c0cf811f0346 0x1c1432c82b10bf6 0x1fac03983f30182 0x26408e87c7029a) (w 0x211c5bf4121813e 0x1bfc34682150242 0xfcc03980f30182 0x1f1c2fd814d0fd6)))) (q (q (q (w 0x27c04c82b1023a 0x26409980e680e7 0x4ac03987e9042e 0xf0c3d440738132) (w 0xcf4279409980e6 0x27e23b83af0f72 0x39c3e980030e45 0x1cc3d4822702fe)) (q (w 0x492001c0990fd6 0x39e11389691222 0x1ee4073818d05f5 0xc0968723046e) (w 0x1bfc380868d0d06 0x1f9c3e383f30ab6 0x2bc00d80251376 0x1ea412787990a8e))) (q (q (w 0xe04c87eb00e6 0x194391812d0b75 0x1ea411380af0006 0x1ea2001ca3500e6) (w 0x1ea2012c0730bd6 0x1ea204cc07305f6 0x26ea073c0730586 0x1cc3d48a2b14ce)) (q (w 0x1fa404c851d004a 0xa443cc40258006 0x1ea4073802501e7 0x3064057402580e6) (w 0xc3f480730f52 0x9409680ae81cf 0xb1a08ec0730f52 0x1cc3d4875903be))))))) (q (q (q (q (w 0x9ec06f82988243 0x20f419b87e70242 0x2bc131852b0dd2 0x1cc3d4824f0f32) (w 0x37e00187e90a3a 0x37c23b81630ff9 0x1fa403987a90eb2 0x37e04c80250006)) (q (w 0x744458289037d 0x1f4c03c81450056 0x15ec3dc80210186 0x175c31386730902) (w 0x1f1c25389bb10ea 0x1bc41ea83f507c2 0x90451586e70de6 0x147406f893b1382))) (q (q (w 0x98c00187e90132 0x93c3cc8547015e 0x47403987a9004a 0x1f9c4dd8356803b) (w 0x91c075804e804b 0x264073831a8057 0x2dca03cc0730f52 0x7ec2d882631376)) (q (w 0x1e40c480030fd2 0x1ff403987a9003a 0x1e42d880030fd2 0x7603987a9003a) (w 0x40203cc00301a5 0x297a01fc1ef007e 0x84400e40c381d6 0x1ea200ec0730f52)))) (q (q (w 0xd444d840df82a2 0x1f4a073c0030fd2 0x1bfc43580e7023e 0x39e00e8723134a) (w 0x1c8c03984ff0f51 0x89416040eb803a 0x1c8c03987a901d6 0x584073411d803a)) (q (w 0x3ac156811d015e 0x7439180730f52 0x23e40c540af8132 0x1c8a073c6f910ea) (w 0x1cc3d4801d046a 0x1d7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4362510361),(1,2039989),(2,8782595357053584033469011606183972),(3,62642404879892504618801722655301140496),(4,4612231016110411391017),(5,14093884495994810753071),(6,36176269269439748595363902599582010140628311310352),(7,1072090229754504548051409272872),(9,954862085170012225),(10,1416251145018474383080336051587941450085900317),(11,136897721016344),(12,8523808833),(13,2040049),(14,12147728409),(15,122610244370528),(17,18777313049620750119637777488768507944),(18,1080932638233927725),(19,972873188366295188),(21,7121289991997847896092),(22,7859218300091782864940),(23,1387210945516183577),(24,1072182109223870141159623204889),(25,84566504869117946394705175198188213266465728940343300),(26,7822257240354746769449),(28,563000534916046884),(29,79724055724060),(30,141304223744096),(31,7859236316687905423388),(32,6788973842804754800713),(33,111230473072526271699230765),(34,1139527817471950892),(35,940872212699898594613680103440),(36,1153060607660359708),(37,16980516960),(38,16108085407),(41,37782510914149167776833580),(42,61146779985817826042725983383533617176),(43,14611532742962956738636),(44,8523841601),(45,3542139679012831854616),(46,16711360608),(47,131955422724237),(48,63477006237954729327191439346893979652),(49,616554895207687345038045216853),(50,136903493427353),(51,12618104419006816624659),(52,42540184473066575240034585982732058720),(53,1788098380413870109),(55,563000534916046868),(56,136903627595929),(57,1482817),(58,35666521727384797571129363),(60,16107610217),(62,3394583760614820585492),(63,66524010487827),(64,52174673550990715344487679884416663556),(65,139104932765849),(67,9445854468162129830046),(69,11585104753182225350687),(71,299612924788434267622133178390),(72,314473344338429943851298136093),(74,968384433756512352),(75,8892393603553935302752),(76,1482878),(77,117108257234972),(79,338959955620442225889606824085082693992473),(80,314474553374930037766137028633),(81,1860045475479511093),(82,53197348294044399526387756),(83,4462664967283018216416491596415004),(85,1139531665427177660),(86,572025879736459305),(87,132503903314045),(88,15680304481935383027757),(89,1085473625820307552),(92,869295894964453472),(93,140754468438044),(95,20771641897889357629262217726220787762),(96,208919692550236),(97,633898145016045481903858606108),(98,9445818460806594043948),(99,32040113306989232614686724),(100,102816686456958),(101,36574175444392491486617625),(102,102815679848574),(103,544995485476905033),(104,66524010659876),(105,16644964457),(107,138546988916828),(111,12818825280),(112,139101173710892),(113,52174673568336987799287594873463742468),(114,62642404865036922616961580894964260892),(115,115156862728768681912574014),(116,131957301927981),(117,12147728412),(118,846779544685084700),(119,121510666346524),(120,115464000900497403604779055),(121,12953575482),(122,571992890361061405),(125,990876590350106652),(126,990895282450497564),(127,8117414153834274848796),(128,990895282047778844),(129,534852968530387177594783252633),(130,2292122757084390435037623693377561),(131,14611262511589399945264),(132,14832803868),(133,1072087509634516923689275301916),(134,1153060605781024812),(135,115464000900497403604779039),(136,8892321545959897243744),(138,117658147291287),(139,72845602740389230723006560),(141,15237582624165682880553),(146,141303955857534),(147,8782563164265702150683651215826985),(154,141304224751742),(156,999903579337523296),(158,141304224292990),(159,4612231016110344380461),(160,1139531666634555504),(161,141303418986622),(165,209472602497145),(167,132507191599230),(168,12953575550),(171,12349284438),(172,299615645203569800462490509353),(173,106115691405438),(174,16711688250),(176,12953395353),(178,1387155418031431685),(179,13422633001),(180,940931148534653146228396113949),(181,12819095678),(182,63145591211943497673721985128251047980),(183,12819226750),(184,572025879401398337),(185,76467251603519573124653077),(186,119861063262405),(187,1711436585461579821),(188,14093884494345543704638),(189,4612194957624430927908),(190,121510733455388),(192,38388006967718801656021012),(193,103367511445549188005748767),(195,106115691176062),(196,141300197212256),(199,122606217838688),(200,1153058408100274272),(201,124832954641551108868579372),(202,4021597397843682934788),(203,140753461821566),(205,42540184473066575240034587082780516448),(206,309521584181328965594513776681),(207,11342651478),(208,140752388079742),(212,130856783405182),(213,106113140727927),(217,106115221594156),(219,9482761497348355907681),(221,12885942392),(224,12953264168),(225,1860056470595788853),(226,9445872506201146138652),(227,106114751782956),(228,132503030710316),(229,8892294524360522408032),(230,2398355981899552628777),(232,106114751733804),(233,572025878662881325),(234,14966800539),(235,106114751537196),(236,9445818439365111013420),(237,1878069769794920493),(240,4686036011203483672663),(241,9445854468161928372268),(243,9445872506202085662748),(244,58336906358919251087499308),(245,117108256800796),(246,4464580486931759267865),(254,139101174472732),(255,12953493652),(257,50583239565331),(258,106115221340304),(261,2555893129225665273791358293090345),(263,4612231018860734382131),(277,4612231016108263841833),(279,1153054008711544985),(285,106115557187612),(286,139100906020892),(292,855787295844065308),(294,25233973313),(296,139100904849436),(297,9298010295745848385565),(300,13909408048606337261621),(302,103916398542876),(303,139100906020908),(304,9187446923790767620160),(306,7646946311677868737884954143711276),(309,139101174472748),(310,140750240071791),(313,140750441906345),(314,12550865022),(315,7969952814325564178460),(316,140753461796990),(322,1032480380770970396356957126700),(325,986407079945338908),(326,968391027940376672),(327,9445854494000854401177),(329,106115691405456),(330,1531274456545533971),(331,106114214273053),(332,12953575568),(334,140753461846142),(335,140752388104318),(338,141304224686133),(340,1153058408234557624),(341,1139531664890232952),(343,968391031161602144),(348,140754199715936),(357,121510329843740),(359,89464680084042320296747013),(362,1153060607123480604),(365,37783396506504936565465117),(366,8892285476476384387125),(369,1080930434579578900),(372,8892199942722040348768),(373,572025878663061589),(374,37783101295542764218720297),(375,6652907681513687586902391430627372),(376,68725584338964),(377,1153027620029792300),(378,106115556016156),(380,66524413337620),(386,13422764137),(387,12953518224),(389,2039920),(392,4828678995093834896424166884066110469239439381),(393,1878069769794920477),(394,230913347674237),(395,1531270608053706772),(399,11363433064927097757721),(401,126941195970631135958433804),(402,1153060608667246688),(404,118761551626388),(406,13423386765),(409,15385147569553151434781),(410,12819325054),(413,9445818454210397274208),(418,7464758664006427647793953608433680),(419,544982288115867677),(420,37783396483976490517962793),(421,1153027620096925849),(422,9445818454210262966368),(424,11275280489),(425,132505178546272),(426,114852565058364440001527812),(428,132505178087520),(429,14228119617),(431,14228652159),(433,1139516821214666878),(434,4612230986421449891865),(442,56494339996465087726966928866201993232),(446,4464440861049659695145),(448,28992020521),(450,36876591353233784514854962),(453,1387210943368503321),(454,974901),(466,1787958192144424978),(468,119311307448416),(469,131957435891899),(470,119311307055200),(474,136903761928288),(475,119310501748832),(476,136903761535072),(484,7969894260934345744537),(488,163281033789460),(491,869299194305052841),(493,689118918480658460),(499,1139547610493157429),(501,141304224292960),(509,121510733455456),(515,121510330736736),(516,139103053717600),(518,139103053652064),(519,141303955857504),(528,1693419988264558633),(530,32040113316027771239383056),(544,1153042465383120992),(545,9445732885817342951520),(546,1153043565163249760),(547,1004422578033639521),(548,1693419987928522793),(552,1153043565163184224),(554,999920078052524128),(561,1153058408100200544),(562,1711499808319971373),(563,72844901638010339242450988),(566,136902150922336),(567,72540161245731286275096605),(581,309516445471616162499169460265),(601,4132561623150479638572),(605,139104127393836),(607,169883070308456),(619,1153060608667197645),(622,544983387627495460),(627,4132570631999203262508),(637,106115422691372),(639,1085473625820504217),(645,9445854472559773687904),(647,1153060608667197536),(648,37783396443444093468778521),(652,12618104419007017951251),(653,1909593320133902386),(658,314474552489409757186122522646),(669,1085473625686220896),(676,106114751643692),(683,1139516821214666848),(684,8892199942722040496224),(695,7859218300091782865044),(696,7416419872881677336672),(697,7932969250889412313132),(700,1153058406758055980),(701,9445818454210061607008),(707,96717644530287048021655556),(711,1697925784700100653),(714,4612231018859190460461),(716,940872212109508202064521764882),(719,1878069769794723860),(722,563016481794433115),(724,4686017992406055182395),(725,990909026278735968),(727,1693419985244168233),(728,141303418986592),(729,563016479579480109),(731,9335174015814701875296),(737,106115557187628),(738,26642366468),(741,217706389553168),(742,27447672836),(743,13909408013969573388314),(745,3481897),(746,3514709),(748,132504104607788),(753,105560699969581),(754,116558433525781),(756,869299194304864300),(757,1153027620096901164),(758,224853215133712),(760,140754200232089),(764,3252503),(765,14228652184),(774,4612100396326310027289),(787,3547433),(788,37783433377478385121165360),(792,3547437),(796,4612231004563391750185),(797,111225344855152483302449200),(801,3383611),(805,1787958191875989522),(812,3547457),(825,3514697),(832,224307486343244),(833,3481969),(837,1697907642758242324),(838,3449173),(841,3383639),(846,1783634368037486621),(863,8892235963820397437068),(881,14093884494344469569567),(885,25233924183),(891,1387155418031472665),(897,572025877857476637),(900,89464679944432381115793433),(931,12549718044),(997,572024231006445630),(1021,1441214007528112173),(1022,16107118697),(1027,3416373),(1032,4612235524110300315752),(1034,208915598770235),(1035,3449141),(1039,3416405),(1040,16980353237),(1041,169328750534692),(1043,1697919186288230441),(1046,3383655),(1053,140754200207513),(1054,3416445),(1056,169328750534676),(1060,169882667630696),(1061,140754200232129),(1062,1387137825644060713),(1066,1693419988264230953),(1068,563000536660877337),(1069,3547445),(1077,3449209),(1082,3383679),(1088,1121523864859771033),(1093,3911115109377417396240),(1094,1153058408234655928),(1110,139101174431925),(1111,563017031751745628),(1112,106114751733918),(1120,208915598639163),(1133,106115422945430),(1144,1153058407294771353),(1153,563016479579480093),(1160,13577375657532561563721),(1166,4612235510914080219156),(1167,206716306792489),(1174,208915733127276),(1177,206716709838952),(1181,25233973369),(1185,106115490078874),(1186,1387155418031357977),(1187,1139531116543770772),(1191,14429913241),(1192,1387141124380270633),(1194,119859250946199),(1197,544992733073653780),(1205,1153058408234492057),(1206,118210252177561),(1208,217710416576588),(1212,1531277205727518740),(1218,37783433377477285340905520),(1220,4612235508165166907412),(1223,1720444884832100414),(1234,1711437685778554909),(1235,1711436584387567645),(1245,131949784834093),(1248,69827377963100),(1252,7674638261116592070796),(1253,12550865071),(1265,92362533871653),(1268,77380144830936419401334960),(1276,208915733127260),(1280,2361390423512235311120),(1283,66524010659860),(1289,1693423287000768553),(1290,12752068761),(1292,14429962393),(1300,2580789),(1301,563016481794523195),(1302,131949516365865),(1310,140754200363201),(1322,136903762042976),(1325,1720497661725851761),(1326,3023157),(1328,1720480069539733563),(1334,14093884494345543311407),(1341,3578875532376864342020),(1347,1441187618846269481),(1349,12953542840),(1351,13909394535608566325298),(1358,1153027620231151665),(1386,141295700803680),(1392,572025880273756245),(1398,35666780080896418228256788),(1400,140754468438109),(1401,1153058408100339905),(1402,1153060607526346940),(1410,12618104422856248696902),(1421,1252017190694215701),(1423,15237582629114894729310),(1426,141303955193920),(1429,208915598811243),(1430,3579060210200035606557),(1431,1121513418694000809),(1432,38387305887873854989656080),(1436,1788098380413829145),(1444,208915598630941),(1445,208915598680155),(1451,208915598762029),(1452,1121517267924459668),(1455,206716307161129),(1456,25233924137),(1464,14020912673430140526628),(1465,572025880273846376),(1466,4612231007312170688537),(1468,544992733073653796),(1472,37782326446705131743641620),(1484,12483272827),(1486,9335016377732713349272),(1491,14093884498194169970782),(1495,572019281593294921),(1498,563003285439946777),(1501,4612235505416387403796),(1509,12953542825),(1518,1788098380413829149),(1529,16711688379),(1540,4612231018859996028987),(1547,1153060608667033787),(1560,1387137825308483604),(1564,1153058407294967961),(1569,544992733476331540),(1571,12953551035),(1572,1711436585461456925),(1580,12953567401),(1588,136903493492905),(1591,940872212958121492494395097104),(1597,136903762026592),(1599,141303955308640),(1607,14429790361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076739 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x7439180e7134d 0x2bc13d80990a82 0x1cc3d480f301d6 0x1a422040e7815e) (w 0xedc0b3811680d3 0x253c03440f3875a 0xa6c15b835901e6 0xc3f4822f0532)) (q (w 0x16c40578099044a 0x1ea400e872301ce 0x7439181c100e6 0x1ea2034c0730f52) (w 0x6ca04cc07303fe 0x1ea4112883d02ee 0xfcc03487e700e6 0x1c8c04c809d0f8e))) (q (q (w 0x14aa04cc0eb003a 0x6ac04c86e900f2 0x1cc3d4801d0e46 0xe00187e900d2) (w 0x1ea400188ad0fd5 0x1cc3d4821100e6 0xc50387868007 0x1d6400a87b8803b)) (q (w 0xc3c381610776 0x5600d87e70562 0x54034c12d0e45 0x1fa44258a3d08ee) (w 0x10043e38093003a 0x9543cc81e50ac6 0x79c001878704d6 0x158a00ac565064a)))) (q (q (q (w 0x5600a829f079a 0x1ce00183470f0d 0x2cb43e9896b00d1 0x103403987e900f3) (w 0x305c3cc81e50ac6 0x1e1c00a830f038a 0x79403c40738006 0x1f1a03cc0030f0e)) (q (w 0x54187807309ae 0x1ce03c8798802b 0x38405d83cf1286 0x2bd43e387e90ace) (w 0x9ac00a84bb061e 0x14ac578868a80f3 0x4342f2807906a2 0x12ec1878af50f8e))) (q (q (w 0xc3c3838d04d6 0x6c1474099802a 0x12fc4a8409d8fd2 0xd2c161879902a2) (w 0x26410d80030f0e 0x2be3ac809d06a2 0x9543cc884912a1 0xe3404e8351015e)) (q (w 0xc3c380990eb2 0x1ee40828798813b 0x31ec1da8b9d0f8e 0x278c10e884b0b6e) (w 0x27439180030f0e 0x1fa400d87e7036a 0xca057c7590132 0x2fcc3e9879906ba))))) (q (q (q (q (w 0x1c2416787b90552 0x17542e9813712f2 0x2344a2863f0c7a 0x1f9c0da80030f0e) (w 0x28f423b821d0036 0x1c240b983d08067 0xcc3e383af0f72 0x1f9c0da80af1096)) (q (w 0x128415887e90036 0x1c8c04c89e3002a 0x1d640018787013a 0x1e6418f82d48067) (w 0x2de437981e510b6 0xd440f687c70a62 0x278c04e87230066 0x1e1c1c687590132))) (q (q (w 0x2660b080338006 0xa7c0a8818f010d 0xd740e18636810f 0x2be1ae8384813b) (w 0xc5c19c868d0645 0xde1f88037059a 0xdc34080b10a35 0x5242e680af085e)) (q (w 0x21c2a6809d03ea 0x1e640fe81e500ea 0x1f1c1ae8bcb0aae 0x1f4c0b982df08c6) (w 0xe3428585b70f72 0x128415880030f0e 0x1fa4118830b002a 0x1e404c87230066)))) (q (q (q (w 0x1bdc52e8910806f 0x1e6424981e50f72 0x1e1c5e58a3d06c6 0xc2c00a84a10006) (w 0x26439180330fd2 0x9540394075806e 0xdc3f4807503fa 0xa74026844680e7)) (q (w 0xebc3dc8baf053e 0x1f1c44687d31096 0x1e4074803700e6 0x1fa400d82310616) (w 0xca00ac033002a 0x21417140378aae 0x1e640f281610e46 0x12c01b81fd04aa))) (q (q (w 0x5401980030f0e 0x1ee43fe863a802b 0x7f413940378fce 0xcc00a82970066) (w 0xa640288a00802b 0xe3437185e90562 0x1b9c43a800b0f0e 0x1c8c0b087591426)) (q (w 0x1c8c27d87990006 0x169c3f383eb027a 0x7f400a85a30fd2 0x1360fe8c468067) (w 0x172c2e280350529 0xd9c05e8137028e 0x86453082c0806b 0xd4039c75903a2)))))) (q (q (q (q (q (w 0x7f42a9808d03e6 0x1ba440f86f310b6 0x2c1c686e303ca 0x169c3f3804d0f32) (w 0xcc49d86e710ea 0xc3c383eb027a 0xd600a85a30fd2 0x2c1c686e314f5)) (q (w 0x21d43f3804d0f32 0xfac09e893b0dce 0x542d187e90b4e 0x1e1c019808900f6) (w 0xc6448840758006 0x17b433180cb05a6 0x5542394079826e 0x132c08d82e109e2))) (q (q (w 0x17b433480790b52 0x1d40f98137028e 0x1bcc42d882d145a 0x1b8c0f286ef0d06) (w 0x1343cc800b071a 0x1b9c43a85a70fce 0xfac09e80331276 0x168c3f480030f0e)) (q (w 0x1e640398035002a 0x24ec3738875009a 0x1fa42d387e7027a 0xce0fe80150b46) (w 0x216c4a88a8b0f31 0x86c3ac8a130de6 0xc3f3878702c2 0x25446238798806b)))) (q (q (q (w 0x1bcc42d81fd0eb2 0x1e1c09e80331276 0x542d187e90006 0x22409b8060809b) (w 0x2f2c3cc81e505f2 0x190c43a885b009a 0x1c8c49d86e70de6 0x4f43c38033006a)) (q (w 0x168c3f485a707d6 0x172a019c003002a 0x1b8c005806b0262 0x21d442d84fb0f32) (w 0xe3450986e70de6 0x1f9c1f5813d0f0e 0x1fa401980030b4e 0x1c8c0e080150b46))) (q (q (w 0x541f58033025a 0x4b401a87228017 0xfac3f480330016 0x542d385a3027a) (w 0x1fa409a80ba8017 0x154c00587a900b2 0xf405d401584a2 0x154c00587a900b2)) (q (w 0xec4055403384a2 0x114187828b128e 0xcc00988210136 0x43918251002a) (w 0x2c3d480030f0e 0xce00f830e802b 0x1e1c000805d0e45 0x2c3d480358006))))) (q (q (q (q (w 0x4cc3d440458fd2 0x54022804d8016 0x97c1d5827880bb 0x1ea402c803d0096) (w 0x310a030c5530016 0x24c030879908f2 0xc02e80150f0e 0x111202ec04b0fce)) (q (w 0x143c25d830f003e 0x1743e38409075a 0x1e1c0008723007a 0x2c3d480590006) (w 0x2c3d481330aa6 0x1ac3434015802a 0x42c341812f068a 0x1bcc37784c310b6))) (q (q (w 0x1084516815904f2 0x16401e8787071a 0x12c3f381b90aa6 0x1ea40018045002a) (w 0x3343ac405d8016 0x1e1c000872300ba 0x2c3d480590006 0x1544445405d8aa6)) (q (w 0xd0402d84a501c6 0x13c427687b90672 0x65c10f84c30ae2 0x9f413f87590292) (w 0x1fec426882304f6 0x190c32c885b0d06 0x1b9c37986ef00ee 0x1c8c1c6852d1886)))) (q (q (q (w 0x1f9c0dc803d0002 0x79402280150096 0xc3c3805d0f32 0x154c00587a900b2) (w 0x12c3f3804508f2 0x8f402482aa807b 0x1ea40268059026a 0x154c3f4803d0016)) (q (w 0x9ec13684f0808b 0x6e409381cd0db2 0x1143cc81e50046 0x1f4c3dc8477067a) (w 0xe9c1dd83e70f8e 0x1c8c2f882230106 0x5400187870002 0x1f9c2a98059026a))) (q (q (w 0x1ea401e87e90036 0x4cc01e40238016 0x15ba022c00b0f52 0x1a0c4f18037043e) (w 0x1e6437784a109ba 0xb5404d86eb0ac6 0x6e402283db1042 0x1e1c000872309be)) (q (w 0x4c1b380150aa6 0x1ea4001803d0046 0x14643dc40498016 0x19641d881490b0e) (w 0xbe414584dd0d26 0x5043cc86e70de6 0x208416a809b0dd6 0x4391838d07b6))))))) (q (q (q (q (q (q (w 0x542a980590f0e 0xf4011801306ce 0x12400587a90006 0x2c3d4803d0266) (w 0x9ec11e82448093 0x1bac37986590ff6 0x154c000872307b6 0x1ea401e801306ce)) (q (w 0xa943f380150016 0x8c00187870092 0xdc25684248097 0x1b42b783870146) (w 0x17e42e2821f1636 0x41c13e89e30292 0x12c3cc84dd05f2 0x1a0c09d81290ff6))) (q (q (w 0x1bcc37786930cb2 0xf6c04d86eb0dce 0x43918553071a 0xf4011801306ce) (w 0x12415287e70372 0x1ea400a80030f0e 0x15e2005c0450016 0xae4391401585ea)) (q (w 0x8e00187870002 0xde19681d501f5 0x1fa400a80230f51 0x31fc20781ba8047) (w 0x292011c7e90046 0x71c015403d8576 0xf4022c2c503ae 0x2c3f580030f0e)))) (q (q (q (w 0xf63d482f305ea 0x112024c0ed01fd 0x1f1c16580490526 0x1ea417a8023007a) (w 0x8fc51481f0807b 0x12e08080dd00ee 0x7a43f383490eb1 0x1fac001878708ce)) (q (w 0x1663d4804d8016 0xb2c1d6809b014d 0x1dc240895a80b7 0xa643ac803b0202) (w 0x1e1c0f282f504e6 0x1643e382cb0006 0x8c3d4803d0f32 0x11141d4805e80bb))) (q (q (w 0x3f4080811908a2 0x1d64243895b00ee 0x17640e885490fce 0x1f1c165805d058a) (w 0xf43cc81e500b2 0xc3c387a905ea 0xd7c19a403d8046 0xfbc05f40598562)) (q (w 0xe3426f87fd115e 0x151c001878703ca 0x16ba02ec00b0fd6 0x1afc3ac87b904b2) (w 0x1f9c1ac81c91392 0x5bc027803b00ba 0x1643cc854702d6 0x8c00587eb04f6))))) (q (q (q (q (w 0xc3c380010e46 0x166158835f0f8e 0x1baa02ec25d0489 0xe343ac819f151e) (w 0xc3c380010e46 0x31435f849680bf 0x13c0e4830f0076 0x6840a7818f003e)) (q (w 0x1f9c0a98529032e 0x7942a3805f0692 0xd7c02c805d0f32 0x8c00087230562) (w 0xc3c3803d0f8e 0x16aa02cc00b0fd6 0x7ac02c405d8136 0x1e1c01e80010e46))) (q (q (w 0xaf4124403d8006 0x13405287990a92 0x2c3f580030f0e 0x1ea417a803d0046) (w 0xbd40248292809b 0xbfc0ea84548093 0x9dc02d80db01fa 0x16616583ad0136)) (q (w 0xa6401d804b01fd 0x9ec024879903ca 0x150417a80030f0e 0x1fac01e87a90312) (w 0x1343e382cb0016 0x16e17a82448097 0x162030c04b0f52 0x1f1c3d482f50436)))) (q (q (q (w 0x1f2a02cc061009a 0x2c3f587e70a82 0x224251808080db 0x256c5b9864300f6) (w 0x15042248a2d0dce 0x2c3f581e50fce 0xf5a039c0030f0e 0x1dc07e407583a2)) (q (w 0x28b4039895b01ba 0x1b414380750eb2 0x1e640f280590e46 0x1f1c165804b00c2) (w 0xbd40c485b1009a 0x8c00187870f52 0x2402f404b807a 0x8c3e3835f15aa))) (q (q (w 0x79402582b1007a 0x1e642a380030f0e 0x8e00587eb0e8e 0x8a01ec8270891) (w 0x12c000872303d6 0x1522011c0030f0e 0x8cc16482c3030e 0x1c8a025c12505ea)) (q (w 0xc3c3804b176a 0x2c3f580230f8e 0x1360ad805a8097 0x1fa40268c090f31) (w 0xc3c3838d0096 0x1ea4011800b0fd6 0x543d4404b8f8e 0x1441ba87b8802b)))))) (q (q (q (q (q (w 0xa64014807702f2 0x82406c80d504f6 0xe9c0878a6d016e 0x1f4c32188750d1a) (w 0x230417586f90dfe 0x8cc27d879903ca 0xf940018787071a 0x2c3f580230f8e)) (q (w 0x1f4a02cc01b0fce 0x236c2b980a90a4a 0xc3c38291043a 0xbd4011800b0fd6) (w 0x1e6402c87230f8e 0x1fa402c85e500de 0xf943d480030f0e 0x1fac011804b0f8e))) (q (q (w 0x2b843f540598016 0x1f1c02580590016 0x1343d4404b8046 0x37c10d82c2809b) (w 0x65202cc7a905ea 0x205411f82430332 0x3f4321883d01ba 0x1b9c374807700f6)) (q (w 0x14bc503801107aa 0x543f480d1115e 0xbd41c680590e46 0x1e642a381e50f52) (w 0x1fac0018787009a 0x99422440118016 0x1f9c0b08759145a 0x2c3f580030f0e)))) (q (q (q (w 0x1ba441e835480b3 0x22bc29785a507d2 0x164391807b0112 0xe3402687990a8e) (w 0xc3c3800b0fd6 0x1f9c09287e90046 0x16e3d480110286 0x17e3cc81e505c5)) (q (w 0xc3c3805b009a 0x440a181250fd2 0xbd402240118f52 0x42402440458f52) (w 0x11602587a9008a 0x1943f4822f00b1 0x12c3d482f50046 0x3740ca82428093))) (q (q (w 0x224078892d01fa 0x20f41ea807700f6 0x2704503864310ea 0x1fa449d86e70dd2) (w 0x7940248723002a 0x1e1c1c680450f32 0x15043d482f50006 0x5600587eb0022)) (q (w 0x116025817d061d 0xec08a821d0409 0x11408080fd16b2 0x1ea403282f5007e) (w 0x4dc445403f8096 0x1bfc0878a6d1656 0xfa41ec864310ea 0x21040378637102e))))) (q (q (q (q (w 0x2c94391803f00ee 0x1ea4011838d00ca 0x79400a80110096 0xc3c387470f32) (w 0x35a01fc00b0fd6 0xc4450340458016 0x24ec37386f30dd2 0xec14c80750eb2)) (q (w 0x1e1c0f282f50202 0x540db84df0006 0x1fa402283d907aa 0x443a38799007e) (w 0x2c3f580230f52 0x4403b8a068023 0x1e640f2803f0fd2 0x4600187870e8e))) (q (q (w 0x5600082230e45 0x1f1c3a380530f31 0x44011800b0fd6 0x4201fc0030f0e) (w 0x560018787002a 0xde407d83030659 0x35406d895501de 0xa2c3a380151102)) (q (w 0x1c8c01f809b0766 0xc3c380110002 0x128c09d8046802b 0x28b43748811107a) (w 0x87c3ac8421007a 0x1c8c011838d09be 0xc3c380110002 0x1e642a380150fd2)))) (q (q (q (w 0xfe00587eb0e8e 0x1c35f891f0f71 0x72402780510076 0x1fac13d816b02de) (w 0x87c3ac87e70016 0x8c3a38799007e 0x439180150fd2 0x1e00187870022)) (q (w 0x1ba450385a50621 0xe3437586e70de6 0x28643e9403b83ca 0x87c3ac80070076) (w 0x1fa400587eb007e 0x43918023002a 0x1e6400187870022 0x2a1c63740078e8e))) (q (q (w 0x20f41f4808b0276 0x16943218659001e 0x1b9c37986e9115e 0x151c0f2838d0dd6) (w 0x1fa400587eb02ae 0x43918023002a 0x1e6400187870022 0x12ca007c0070e8e)) (q (w 0x20543dc803f819e 0x1d6441e83e90ade 0xec37488af0b4a 0x1c8c04d838d0dd6) (w 0x1fac2a387870002 0x1e6400780070016 0xc01180130e8e 0x55c00880150fd2)))))))) (q (q (q (q (q (q (q (w 0x440008723000e 0x2cc2003c0030f0e 0x12a4251813b1696 0x28b43748171107a) (w 0x1fac1c68421007a 0x6400187870016 0x132c0f0400f89be 0x1c8c0078759033e)) (q (w 0x6400187870002 0xa12007c00b0fd6 0x78437488af0b4a 0x150400c838d0dd6) (w 0x27e45a584e68027 0x1ba443a883d174e 0x108c29681710dce 0x2dc1c887590902))) (q (q (w 0x4c3e9819f0736 0x1c00c835b001e 0x8c00587eb071a 0x1e1c00880010e46) (w 0x31a419440078006 0x11b43d4400f8766 0x56c11d82c28023 0x129c07240138312)) (q (w 0xe342978a2b095e 0x2c23287ea802b 0x1fa42c78b5e8047 0x2c3f5838d006a) (w 0xc3c38759000e 0xf663f883a8077 0x2b54222834d0065 0xf43f4819d0fce)))) (q (q (q (w 0xec3e382cb075a 0xe343d480010e46 0x2c3f580030f0e 0x212a019c759000e) (w 0x1c8c38487b9076a 0x254431e85d308da 0x1f9c00981b50f32 0x278c3ac801b043a)) (q (w 0x62400380030f0e 0x2cc39140138066 0x2424087e703da 0x1fac3e380130fd2) (w 0x1e1c4f187590016 0xcc0a880070006 0x8ec06189428013 0x15ec3dc837d0f32))) (q (q (w 0x6443f4822b0fce 0x6240a880090596 0xc3c387590066 0x26003800b0fd6) (w 0x1fec266811300a9 0x1a543688043160a 0x76c23b82df0ca6 0x23c40dc853d0f72)) (q (w 0x31fc18583b91376 0x1fac003838d0036 0xc3c380010016 0x4e004821f033e) (w 0x17ec00985950fd1 0xc3c3838d0f52 0x1f1c003800b0fd6 0x22c40c781a08027))))) (q (q (q (q (w 0x6240a88219058e 0x9c0b78a148067 0x4391809b075a 0x2401987a90026) (w 0xb0a004c0030f0e 0x82c3d4823b024a 0xcd400d82230fce 0x1c8c29787990fd2)) (q (w 0xf945da858f0072 0x2400587eb071a 0xc3c389e30eb2 0x111c0d44013800e) (w 0x32431480b50986 0x122c3cc851700e2 0x26ec145847702f6 0xecc11188810fce))) (q (q (w 0x2400587eb0036 0x1d6400381b113c6 0x1e1c00087230136 0x9e00987c70006) (w 0x9c3f480050701 0x1d64004800b0fd6 0x1c001878713c6 0x14e40da809e800b)) (q (w 0x1f9c4dd87230a6e 0x6c0328125043a 0x1d64004800b0fd6 0x1c001878713c6) (w 0x143d480130f8e 0x86c27f82c68027 0x8ac3f3814302a2 0x1e1c3ac80130fd2)))) (q (q (q (w 0x1c00587eb0006 0x15a002c0050f52 0x216c41e8b3916ae 0x14bc1f486f30dd2) (w 0x1fa400287230c72 0xe343ac89e30026 0x1e1c00587eb000e 0x32002c0090006)) (q (w 0x18c40b285c50bc2 0x80c382818310b6 0x178c2ae87fb0276 0xc2c3d4835d1376) (w 0x1fa40b0819f0036 0x194c34a86d10e46 0x163c0ed8bb50a5e 0x1fac003838d07ca))) (q (q (w 0x2400187870016 0x3c002400d800a 0x1ea400087230136 0x343e380030f0e) (w 0x19c0a480c6801f 0x22c42088230b9e 0x1e6406081e50a8e 0x15bc3dc82df04ea)) (q (w 0x1a4c42d883d16ae 0x1b9c37986e90c86 0x26c00787e90dd6 0x4391819f043e) (w 0x1fac003838d0f52 0x2400187870016 0x3e00687c7000a 0x69c3cc85471309)))))) (q (q (q (q (q (w 0x1fac13982c70476 0x11dc19e82190016 0x4944dd85370f72 0x1fac00d830b18d2) (w 0x8640a880070016 0xac0ee82c08027 0xd943cc89cb0476 0x86439180130fd2)) (q (w 0x1f1c007815102c2 0x1e1c0048005001a 0x1c00587eb0006 0x14b408586f2800b) (w 0x1ea400c8351071a 0x140018787000e 0x8ec1a540098eb2 0x6040bd85e50f32))) (q (q (w 0x6c20787e70322 0xc3c3800b0fd6 0xda006c005000e 0x26c13b84450476) (w 0x3cc11782cb0af6 0x8ac3f385b105ba 0x1fac00187870eb2 0x57a007c0070016)) (q (w 0x189c11d8291153a 0xdf401086f30f32 0x15ec24087b91266 0x1c8c2d987c70596) (w 0x8ac3f385b1001e 0x1fac004800d0fd2 0x278c3ac80050016 0x2600380030f0e)))) (q (q (q (w 0x1fac00381d30f51 0x3600480050016 0x6c3f3817b02b9 0x1e1c4f1800b0fd6) (w 0x3e00680070006 0x1ee44a780410fa5 0x3c3f4800d0436 0xc1a009c0050012)) (q (w 0x4c1d880db0052 0x1f1c006821b0136 0x1fa4002800915c2 0x3600587eb001e) (w 0x24ec37980310dd1 0x1fa400680138e46 0x2c3f58009001e 0x1400380030f0e))) (q (q (w 0x1f1c11d802e8013 0x1c8c0c8827310b6 0x8c0b0840f0e0a 0x1fa400c801b0f52) (w 0x140018787000e 0x174391400d8012 0x1ea41af80010596 0x3e00280030f0e)) (q (w 0x142a08025000d 0x86006800b0fd6 0x14ec11d80150f31 0x3400785b30042) (w 0xc3c3800b0fd6 0x1ee2006c009000e 0x1a0c3e38b2f1222 0x8c3918701176a))))) (q (q (q (q (w 0x8843d489bb02c2 0x1fa400c801b0616 0x1e1c00587eb000e 0x3400480050006) (w 0x2c0e987ea801f 0x560068005000e 0x543d481610025 0x14004800d001e)) (q (w 0xc3c3800b0fd6 0x9d43cc4005800e 0xccc37440078a8e 0xb7c17740098892) (w 0xb9415787d3019e 0x1a745a483130f8e 0x216c41e867300d6 0x14b437986e90de2))) (q (q (w 0x241c687b90902 0x1e1c00587eb000a 0x2dc146400d8006 0x7c0ba8102801f) (w 0x9e40d0814f031e 0x4e1a983b7066a 0x151c0458a870b95 0xb9c009879903ca)) (q (w 0x1ac18987c7001e 0x190c32c885b025e 0x1c8c37386f30dd2 0x2456a87e70002) (w 0x1e1c00587eb000a 0xd43f4800d0006 0xd43f4838d16be 0x2dc2006c0030f0e)))) (q (q (q (w 0x216c41e8c3101f2 0xe3429686f30dd2 0x1fa400689e30902 0x2c3f587a9006a) (w 0x1d6400280030f0e 0x3e1f98858801b 0x4e10e82b104c1 0x17ac2e1807d0f31)) (q (w 0x2c3f583f3043a 0x1400187870126 0x1f1c00987d306ba 0x5600681890322) (w 0x6c00a89e308dd 0x6443e3800b0fd6 0x1400187870312 0x86c2ac4015801a))) (q (q (w 0x216c0ec838a8043 0xe343dc88550de6 0x2c3f580090fce 0x8e00280030f0e) (w 0x7c18784070675 0x1f1c01183a90272 0x176401087230a22 0x340a881890902)) (q (w 0x543f480090fce 0x2c3f580050eb2 0x236a00fc0030f0e 0x8bc1748253016a) (w 0x212418f40218436 0x1f9c00f80210e46 0x543f480090902 0x1d64006818902a2))))))) (q (q (q (q (q (q (w 0x1e1c00587eb071a 0x2eea006c0050006 0x1fac2fd819f000e 0x1e1c3e380930016) (w 0xa7a003c0050006 0x1f4c16f8aed0846 0xfcc04980070026 0x118c28587c70f72)) (q (w 0x1fac1c6822118fe 0x1400187870016 0x2a40474007801a 0x31240b4827b0412) (w 0x54c00287e701a6 0x20f43798659043e 0x1c8c0cf852f0dd2 0x1e1c1c687b90002))) (q (q (w 0x1fa4001800b0fd6 0x9d45cc816c8027 0x20b410f830505be 0x4c26f8b490dce) (w 0x1ee429786e9107a 0x4391819f071a 0x2c3f58787000a 0x3400387e90006)) (q (w 0xbe407b85ce802b 0x5413a87990182 0x87c29786e9107a 0x141c680010e46) (w 0x2c3f580030f0e 0x5600387e9001a 0x1ea410c81d10171 0x7200fc00d002a)))) (q (q (q (w 0xe3406989bb041e 0x2c3f580030f0e 0x77c2ac401d8fd2 0x1c8c042801f003a) (w 0x1ea40b0821902a2 0x140018787002a 0x1f1a00ac007001a 0x1fac0028903005a)) (q (w 0x87c00387e90016 0xc3c380010e46 0x4fa00ec015001a 0xc3c380051206) (w 0x1f9a00fc00b0fd6 0xe0c00e801f0396 0x1e1c0008723033e 0x1c3f4800d0006))) (q (q (w 0x54462c4007802a 0x1e00680070f52 0xfec4fc814b13d1 0x142a006c35307aa) (w 0x6200ac40f0462 0x4400ec38d0122 0x14003875902ce 0x64a008c0030f0e)) (q (w 0x17642ac885b04f6 0x24cc3f386e70de6 0x1e6400887e90012 0x743d4821b09f6) (w 0x14003875902ce 0xc3c3800b0fd6 0x118c00787c6803f 0xc3c3821d081e))))) (q (q (q (q (w 0x3e002800b0fd6 0x16c43cc82910045 0x244ad87e703ca 0x1c8c042800f0fd2) (w 0x59c00e87a9003e 0x1fac00280070eb2 0x7e00187870016 0x94c1e4829105d1)) (q (w 0x1f9c2d8822f01e6 0x86c00887e90012 0x1d640b3801d0f52 0x2c3f58005000e) (w 0x4600f80030f0e 0x3c37489330fd1 0x44391831f100e 0x59c00e87a9003e))) (q (q (w 0x1400187870eb2 0x5c009400f800e 0x1e1c003800f0002 0x137c01f40118006) (w 0x25c41d28bdc8027 0x24b4008801316ae 0xfd41f0885b107a 0x270403f86f30dd2)) (q (w 0x64391819f049a 0xc3c380050002 0x1ee4003800b0fd6 0x1c2c52d4011801e) (w 0x1f4c2cf8a55071e 0x118c3e382e51776 0x1c2a0830b081e 0x21410c800b0fd6)))) (q (q (q (w 0x443d481610e46 0x140018787001e 0xa442e180748027 0x20f43cc81f70b32) (w 0x1bcc37481e510b6 0x1fc50383f507c2 0x4c3f489c11276 0x1ea40b08723010a)) (q (w 0x1e1c002800f0022 0x1c00587eb0006 0x1407a87a8801f 0x4600380030f0e) (w 0x17ac30685c30f31 0xfcc03180ad0e46 0x103c3f384630f8e 0x1e1c002801b043a))) (q (q (w 0x1c00587eb0006 0x442009c011001e 0x86c04a83b70336 0x1f9c1a980110b62) (w 0x1d6400987e90012 0x1e1c00587eb000a 0x2c7a00bc00f0006 0x28437383e109ce)) (q (w 0x1204211893316e6 0xe342ec800d0886 0xd4c00885b10a82 0x1f1c1d480090fce) (w 0x1fa400b87230e06 0x1400387590026 0xc3c3800b0fd6 0x1204499400d801e)))))) (q (q (q (q (w 0x3418f88070dd2 0x4c3f480170e46 0xc3c380050eb2 0x543d4400d800e) (w 0x3c00387e90032 0xb41af4011801a 0x4391821f000e 0x3400187870f52)) (q (w 0x15040124013801e 0x1c008800b0fd6 0x1c8c64781cb0026 0xc3c387a90002) (w 0x42000c00d001e 0x584391808500be 0xc3c3800d0002 0xc5404b4011800a))) (q (q (w 0x141c58011102e 0x1c00780030f0e 0x584391800b0fd6 0x45e5800d0002) (w 0x4cc0024001801a 0x10da003c7a90002 0x192c22b86a70246 0x2e0448e86b106c2)) (q (w 0x151c2cf82f11312 0x78c3e387990126 0xbb4003812500ca 0xc3c387b9067a) (w 0x2c3f5800507da 0x6c3f3875902ce 0x1400080690002 0x3e0928c38801b)))) (q (q (q (w 0x1c8c5da8af30f8d 0x1e1c092800d001e 0x400587eb0006 0xd4416d400d800e) (w 0x50c1c682f30f32 0x86c3ac80090fce 0x343f48b750e46 0x40018787000a)) (q (w 0x18e4003800b0fd6 0xc3c3800d0fd2 0x1fac002800107da 0x1f4a004c7590016) (w 0x263c175827b12da 0x1c11980650f8e 0x269437c88750a82 0x2c3f580010012))) (q (q (w 0x3600d87e7000a 0x1c8c042806f02b9 0x400383ed001a 0x2c3f580030f0e) (w 0x2d843f44003800a 0x269437f886b0006 0x1400087590012 0x1c0b0800b0fd6)) (w 0x2800100d2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h30 h44 h50 h58 h64 h81 h91 h105 h122 h123 h125
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u17 := (R u81 Z811 81)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u49 := (R u113 Z2488 113)
  have u114 := (R u121 (R u113 (R u81 Z2523 81) 113) 121)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have u3 := (R (R Z3927 u50 50) u114 114)
  have u33 := (R (R Z4091 u50 50) u114 114)
  have u39 := (R (R Z4120 u50 50) u114 114)
  have u103 := (R (R Z4121 u50 50) u114 114)
  have u51 := (R (R (R Z4153 u50 50) u114 114) u115 115)
  have good : Claims4 f s2076739 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z1339 u82 82) u89 89) u122 122),Z2361,Z3434⟩,⟨Z447,Z1557,(R u51 Z2656 51),Z3670⟩,⟨(R Z704 u80 80),Z1858,Z2901,Z3877⟩,⟨(R Z1102 u30 30),(R Z2169 u122 122),(R (R Z3258 u123 123) u125 125),Z4025⟩⟩,⟨⟨Z161,(R u91 Z1429 91),Z2381,Z3509⟩,⟨(R (R Z487 u66 66) u73 73),Z1589,Z2753,Z3745⟩,⟨(R u16 Z761 16),(R u37 Z1915 37),(R u57 Z3002 57),Z3953⟩,⟨(R u7 Z1149 7),Z2256,Z3302,Z4067⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R Z1471 u30 30),Z2418,Z3570⟩,⟨(R u16 Z551 16),(R Z1653 u80 80),(R (R Z2804 u114 114) u117 117),Z3791⟩,⟨(R u16 Z782 16),Z2030,(R u57 Z3106 57),Z3976⟩,⟨Z1202,Z2273,Z3319,Z4113⟩⟩,⟨⟨(R u71 Z366 71),Z1536,(R Z2484 u80 80),Z3639⟩,⟨Z605,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2860,Z3840⟩,⟨(R (R Z1017 u82 82) u83 83),(R u57 Z2074 57),Z3199,Z3998⟩,⟨Z1227,Z2339,Z3375,Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2367,Z3445⟩,⟨Z454,Z1569,Z2666,Z3696⟩,⟨(R u16 (R u7 Z714 7) 16),Z1869,Z2909,Z3881⟩,⟨(R Z1126 u85 85),(R Z2194 u44 44),(R (R Z3263 u123 123) u125 125),Z4030⟩⟩,⟨⟨Z185,Z1434,Z2388,Z3519⟩,⟨Z493,Z1594,Z2767,Z3754⟩,⟨(R u16 Z768 16),(R u101 Z1936 101),Z3052,Z3958⟩,⟨Z1184,Z2260,Z3306,(R (R Z4073 u50 50) u114 114)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1497 u85 85) u125 125),(R Z2432 u103 103),Z3608⟩,⟨Z576,(R Z1658 u80 80),Z2810,Z3816⟩,⟨Z881,(R Z2035 u39 39),(R u57 Z3116 57),Z3980⟩,⟨Z1212,(R u37 Z2291 37),Z3324,Z4136⟩⟩,⟨⟨(R u1 Z392 1),Z1540,(R u51 Z2600 51),Z3651⟩,⟨(R Z621 u5 5),Z1818,Z2872,Z3859⟩,⟨Z1025,Z2122,(R Z3208 u125 125),Z4005⟩,⟨(R u57 Z1254 57),Z2343,Z3386,(R (R Z4155 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u91 Z1421 91),Z2371,Z3470⟩,⟨Z458,(R u91 Z1580 91),Z2692,Z3715⟩,⟨(R u7 Z722 7),(R u37 Z1906 37),(R u57 Z2921 57),Z3885⟩,⟨(R u7 Z1132 7),(R (R Z2219 u105 105) u123 123),Z3294,Z4053⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),Z1438,Z2401,Z3534⟩,⟨(R (R Z514 u3 3) u27 27),Z1606,(R Z2774 u50 50),Z3759⟩,⟨(R u16 Z773 16),(R u101 Z1940 101),(R (R (R Z3076 u28 28) u44 44) u58 58),Z3962⟩,⟨Z1193,Z2264,Z3310,Z4078⟩⟩,⟨⟨Z334,Z1528,(R u16 Z2439 16),Z3614⟩,⟨(R Z593 u80 80),(R (R Z1735 u33 33) u50 50),(R u51 Z2817 51),Z3827⟩,⟨(R (R (R Z938 u3 3) u17 17) u27 27),Z2053,(R u57 Z3124 57),Z3987⟩,⟨Z1219,(R u101 Z2317 101),Z3333,Z4140⟩⟩,⟨⟨(R u1 Z401 1),Z1544,(R u51 (R Z2618 u49 49) 51),Z3656⟩,⟨(R (R Z651 u69 69) u73 73),(R Z1842 u44 44),(R Z2884 u64 64),Z3863⟩,⟨(R (R Z1049 u5 5) u17 17),(R (R Z2141 u44 44) u58 58),Z3231,(R (R Z4011 u50 50) u114 114)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z2347,Z3410,Z4163⟩⟩⟩,⟨⟨⟨Z155,(R u91 Z1425 91),Z2375,Z3491⟩,⟨Z478,(R u91 Z1584 91),(R u37 Z2703 37),Z3722⟩,⟨(R u71 Z746 71),(R u37 Z1911 37),(R u57 Z2928 57),Z3941⟩,⟨(R u7 Z1143 7),Z2252,Z3298,(R (R Z4059 u50 50) u114 114)⟩⟩,⟨⟨(R Z269 u5 5),Z1447,Z2409,Z3564⟩,⟨(R u91 Z538 91),Z1636,Z2795,Z3784⟩,⟨(R u16 Z777 16),Z2023,(R (R Z3101 u122 122) u123 123),Z3971⟩,⟨Z1197,Z2268,Z3314,(R (R Z4108 u50 50) u114 114)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z1532,Z2462,Z3619⟩,⟨(R Z597 u80 80),(R (R (R Z1762 u66 66) u97 97) u114 114),Z2841,Z3832⟩,⟨(R Z992 u28 28),Z2057,(R (R (R Z3181 u30 30) u58 58) u64 64),(R (R Z3993 u50 50) u114 114)⟩,⟨Z1223,Z2332,Z3352,Z4145⟩⟩,⟨⟨Z441,Z1551,(R u51 Z2652 51),Z3663⟩,⟨(R u16 Z665 16),Z1851,Z2892,Z3873⟩,⟨Z1083,(R Z2165 u105 105),(R Z3235 u64 64),Z4016⟩,⟨(R (R Z1335 u82 82) u89 89),Z2353,Z3425,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),(R u91 Z1373 91),Z2362,Z3437⟩,⟨Z450,Z1562,(R u51 Z2657 51),Z3674⟩,⟨(R u16 (R u7 Z707 7) 16),Z1860,Z2903,Z3878⟩,⟨Z1122,Z2170,(R (R Z3259 u123 123) u125 125),Z4026⟩⟩,⟨⟨(R Z162 u3 3),(R u91 Z1430 91),Z2382,Z3510⟩,⟨(R (R Z488 u66 66) u73 73),(R u91 Z1590 91),Z2755,Z3746⟩,⟨(R u16 Z762 16),Z1931,(R u57 (R u51 Z3010 51) 57),(R (R Z3954 u50 50) u114 114)⟩,⟨(R u71 Z1163 71),Z2257,Z3303,Z4070⟩⟩,⟨⟨(R u7 Z304 7),(R Z1472 u30 30),Z2420,Z3589⟩,⟨(R (R Z570 u28 28) u44 44),(R Z1655 u80 80),Z2806,Z3801⟩,⟨Z875,Z2031,(R u57 Z3110 57),Z3977⟩,⟨Z1205,(R u37 Z2278 37),Z3321,Z4132⟩⟩,⟨⟨(R u71 Z370 71),Z1537,(R Z2485 u80 80),Z3641⟩,⟨Z609,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2862,Z3841⟩,⟨(R (R Z1018 u82 82) u83 83),(R u57 Z2076 57),(R (R Z3205 u122 122) u125 125),Z3999⟩,⟨Z1228,Z2340,Z3382,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),Z2368,Z3446⟩,⟨Z455,(R Z1574 u27 27),Z2667,Z3708⟩,⟨(R u7 Z716 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2910,Z3882⟩,⟨(R (R Z1127 u82 82) u85 85),(R Z2195 u44 44),Z3291,Z4031⟩⟩,⟨⟨Z186,Z1435,Z2389,Z3524⟩,⟨Z494,Z1595,Z2768,Z3756⟩,⟨(R u16 Z770 16),(R u101 Z1937 101),(R (R (R Z3073 u44 44) u58 58) u64 64),Z3959⟩,⟨Z1187,Z2261,Z3307,Z4075⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1498 u85 85) u89 89) u125 125),(R Z2433 u103 103),Z3610⟩,⟨Z581,Z1712,(R u51 Z2811 51),Z3821⟩,⟨(R (R Z887 u17 17) u50 50),Z2048,(R u57 Z3117 57),Z3981⟩,⟨Z1213,Z2299,Z3325,Z4137⟩⟩,⟨⟨(R u1 Z395 1),Z1541,(R u51 Z2613 51),Z3652⟩,⟨Z628,Z1819,(R Z2880 u64 64),Z3860⟩,⟨Z1032,Z2124,(R (R Z3209 u122 122) u125 125),Z4008⟩,⟨(R (R Z1256 u17 17) u27 27),Z2344,Z3388,(R (R Z4156 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u91 Z1422 91),Z2372,Z3472⟩,⟨Z459,Z1581,Z2693,Z3716⟩,⟨(R u7 Z725 7),(R u37 Z1907 37),(R u57 Z2922 57),Z3886⟩,⟨(R u7 Z1135 7),(R (R Z2220 u105 105) u123 123),Z3295,Z4056⟩⟩,⟨⟨Z261,Z1439,(R Z2404 u39 39),Z3545⟩,⟨(R (R Z519 u3 3) u27 27),(R u16 Z1614 16),(R Z2776 u50 50),Z3760⟩,⟨(R u16 Z774 16),Z1957,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z3964⟩,⟨Z1194,Z2265,Z3311,Z4105⟩⟩,⟨⟨(R u7 Z335 7),Z1529,(R u16 Z2444 16),Z3615⟩,⟨(R Z594 u80 80),(R (R Z1737 u33 33) u50 50),Z2821,Z3828⟩,⟨Z970,Z2054,Z3158,Z3990⟩,⟨Z1220,(R (R Z2325 u105 105) u125 125),Z3335,(R (R Z4141 u50 50) u114 114)⟩⟩,⟨⟨(R u1 Z404 1),Z1545,(R u51 Z2619 51),Z3658⟩,⟨Z652,(R Z1843 u44 44),(R Z2885 u64 64),Z3864⟩,⟨Z1076,(R Z2142 u58 58),(R Z3232 u64 64),Z4013⟩,⟨(R (R Z1312 u28 28) u58 58),Z2348,Z3412,Z4164⟩⟩⟩,⟨⟨⟨Z157,(R u91 Z1426 91),Z2376,Z3495⟩,⟨Z479,(R u91 Z1585 91),(R u37 Z2710 37),Z3724⟩,⟨(R u71 Z748 71),(R u37 Z1912 37),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3942⟩,⟨(R u7 Z1145 7),Z2253,Z3299,Z4061⟩⟩,⟨⟨Z287,Z1462,Z2411,Z3566⟩,⟨(R (R Z541 u67 67) u73 73),Z1637,Z2799,Z3786⟩,⟨(R u16 Z778 16),Z2025,(R (R Z3102 u122 122) u123 123),Z3972⟩,⟨Z1199,Z2269,Z3315,Z4110⟩⟩,⟨⟨(R u71 Z361 71),Z1533,Z2464,Z3620⟩,⟨(R Z598 u80 80),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z2855 u103 103) u115 115) u117 117),Z3833⟩,⟨(R Z994 u28 28),(R Z2060 u103 103),(R (R Z3183 u30 30) u58 58),Z3995⟩,⟨Z1224,Z2333,Z3353,Z4146⟩⟩,⟨⟨Z443,Z1553,(R u51 Z2653 51),Z3665⟩,⟨(R Z700 u80 80),Z1853,Z2896,Z3874⟩,⟨(R Z1097 u30 30),(R (R Z2166 u105 105) u122 122),(R Z3236 u64 64),Z4018⟩,⟨(R (R (R Z1336 u82 82) u89 89) u122 122),Z2356,Z3427,(R (R (R Z1336 u82 82) u89 89) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u91 (R (R Z1388 u83 83) u89 89) 91),Z2365,Z3439⟩,⟨Z452,Z1563,Z2664,Z3689⟩,⟨(R u16 (R u7 Z710 7) 16),Z1866,Z2904,Z3879⟩,⟨(R (R Z1123 u82 82) u85 85),(R Z2191 u44 44),(R (R Z3260 u123 123) u125 125),Z4027⟩⟩,⟨⟨(R Z163 u3 3),Z1432,Z2383,Z3512⟩,⟨(R (R Z490 u66 66) u73 73),(R u91 Z1591 91),Z2757,Z3752⟩,⟨(R u16 Z764 16),(R u101 Z1932 101),(R u57 Z3011 57),Z3956⟩,⟨(R u71 Z1175 71),Z2258,Z3304,Z4071⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z1495 u85 85) u89 89) u125 125),Z2427,Z3591⟩,⟨Z574,(R Z1656 u80 80),(R u51 Z2807 51),Z3806⟩,⟨Z876,(R Z2033 u39 39),(R u57 Z3111 57),Z3978⟩,⟨Z1209,(R u37 Z2281 37),Z3322,Z4133⟩⟩,⟨⟨(R Z386 u80 80),Z1538,(R Z2486 u80 80),Z3644⟩,⟨Z618,(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),Z2863,Z3854⟩,⟨(R Z1021 u83 83),(R u57 Z2080 57),(R (R Z3206 u122 122) u125 125),Z4001⟩,⟨(R u57 Z1242 57),Z2341,Z3384,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R u91 (R Z1392 u83 83) 91) u123 123),Z2369,Z3449⟩,⟨Z456,(R Z1578 u27 27),Z2690,Z3710⟩,⟨(R u7 Z719 7),(R u101 Z1891 101),Z2911,Z3883⟩,⟨(R Z1128 u82 82),Z2203,Z3292,Z4032⟩⟩,⟨⟨Z187,Z1436,Z2392,Z3530⟩,⟨Z497,(R u91 Z1597 91),Z2769,Z3757⟩,⟨(R u16 Z771 16),(R u101 Z1938 101),(R (R (R Z3074 u28 28) u58 58) u64 64),Z3960⟩,⟨Z1189,Z2262,Z3308,Z4076⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z1499 u85 85) u89 89) u125 125),(R Z2434 u103 103),Z3611⟩,⟨Z582,Z1723,(R u51 Z2813 51),Z3823⟩,⟨(R (R Z889 u17 17) u50 50),Z2051,(R u57 Z3118 57),Z3983⟩,⟨Z1215,(R u101 Z2304 101),Z3327,Z4138⟩⟩,⟨⟨(R u1 Z396 1),Z1542,(R u51 (R Z2615 u49 49) 51),Z3653⟩,⟨Z635,Z1828,(R Z2881 u64 64),Z3861⟩,⟨(R (R Z1044 u5 5) u17 17),(R (R Z2138 u44 44) u58 58),Z3211,Z4009⟩,⟨Z1288,Z2345,Z3390,(R (R Z4157 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u91 Z1423 91),Z2373,Z3475⟩,⟨Z460,Z1582,(R (R Z2696 u114 114) u115 115),Z3718⟩,⟨(R u71 Z742 71),(R u37 Z1908 37),(R u57 Z2924 57),Z3939⟩,⟨(R u7 Z1137 7),(R (R Z2222 u105 105) u123 123),Z3296,Z4057⟩⟩,⟨⟨Z264,Z1440,(R Z2406 u39 39),Z3555⟩,⟨(R u91 Z525 91),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2793,Z3762⟩,⟨(R u16 Z775 16),Z2011,(R (R Z3099 u122 122) u123 123),Z3965⟩,⟨Z1195,Z2266,Z3312,Z4106⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z1530,(R u16 Z2450 16),Z3616⟩,⟨(R Z595 u80 80),Z1749,(R u51 Z2824 51),Z3829⟩,⟨Z971,Z2055,(R (R Z3179 u58 58) u64 64),Z3991⟩,⟨Z1221,Z2329,Z3337,Z4143⟩⟩,⟨⟨Z410,Z1546,(R u51 (R Z2620 u49 49) 51),Z3660⟩,⟨(R u16 Z653 16),(R Z1844 u44 44),Z2886,Z3866⟩,⟨Z1077,(R (R Z2143 u44 44) u58 58),(R Z3233 u64 64),Z4014⟩,⟨(R (R Z1313 u30 30) u58 58),Z2349,Z3415,Z4165⟩⟩⟩,⟨⟨⟨Z158,(R u91 Z1427 91),Z2378,Z3500⟩,⟨Z482,(R u91 Z1586 91),(R u37 Z2716 37),Z3733⟩,⟨(R u71 Z749 71),(R u37 Z1913 37),(R u57 Z3000 57),Z3944⟩,⟨(R u7 Z1146 7),Z2254,Z3300,Z4063⟩⟩,⟨⟨Z288,(R Z1469 u30 30),Z2412,Z3568⟩,⟨Z546,Z1641,(R (R Z2800 u114 114) u117 117),Z3787⟩,⟨(R u16 Z779 16),Z2028,(R Z3103 u123 123),Z3973⟩,⟨Z1200,Z2270,Z3317,Z4111⟩⟩,⟨⟨(R u71 Z363 71),Z1534,Z2482,Z3632⟩,⟨Z599,Z1765,(R (R (R Z2858 u103 103) u115 115) u117 117),Z3837⟩,⟨(R Z995 u28 28),(R u57 Z2067 57),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3996⟩,⟨Z1225,Z2335,Z3372,(R (R Z4147 u50 50) u114 114)⟩⟩,⟨⟨Z444,Z1555,(R u51 Z2654 51),Z3666⟩,⟨(R Z701 u80 80),Z1854,Z2897,Z3875⟩,⟨(R Z1098 u30 30),(R (R Z2167 u105 105) u122 122),Z3247,Z4019⟩,⟨(R (R Z1337 u89 89) u122 122),Z2358,Z3430,(R (R Z1337 u89 89) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),Z2366,Z3443⟩,⟨Z453,Z1568,Z2665,Z3691⟩,⟨(R u16 (R u7 Z713 7) 16),Z1868,Z2908,Z3880⟩,⟨(R (R Z1124 u82 82) u85 85),(R Z2193 u44 44),(R Z3262 u123 123),(R (R Z4028 u50 50) u114 114)⟩⟩,⟨⟨Z184,Z1433,Z2385,Z3515⟩,⟨(R (R Z491 u66 66) u73 73),(R u91 Z1592 91),Z2762,Z3753⟩,⟨(R u16 Z765 16),(R u101 Z1935 101),(R u57 (R u51 Z3013 51) 57),Z3957⟩,⟨Z1182,Z2259,Z3305,Z4072⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z1496 u89 89) u125 125),(R Z2430 u103 103),Z3596⟩,⟨Z575,(R Z1657 u80 80),Z2808,Z3811⟩,⟨Z878,(R Z2034 u39 39),(R u57 Z3112 57),Z3979⟩,⟨Z1210,(R u37 Z2285 37),Z3323,(R (R Z4134 u50 50) u114 114)⟩⟩,⟨⟨(R u1 Z389 1),Z1539,(R Z2487 u80 80),Z3647⟩,⟨(R Z620 u5 5),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),Z2866,Z3858⟩,⟨(R Z1022 u82 82),Z2117,(R (R Z3207 u122 122) u125 125),Z4002⟩,⟨(R u57 Z1245 57),Z2342,Z3385,(R (R Z4154 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),Z2370,Z3469⟩,⟨Z457,(R Z1579 u27 27),Z2691,Z3713⟩,⟨(R u7 Z720 7),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),(R u57 Z2919 57),Z3884⟩,⟨Z1129,(R (R Z2217 u105 105) u123 123),Z3293,Z4033⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),Z1437,Z2394,Z3531⟩,⟨Z500,(R u91 Z1598 91),Z2773,Z3758⟩,⟨(R u16 Z772 16),(R u101 Z1939 101),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3961⟩,⟨Z1191,Z2263,Z3309,Z4077⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1527,Z2435,Z3613⟩,⟨Z588,Z1727,Z2815,Z3826⟩,⟨(R u51 Z924 51),Z2052,(R u57 Z3123 57),Z3984⟩,⟨Z1217,(R u101 Z2311 101),Z3328,Z4139⟩⟩,⟨⟨(R u1 Z398 1),Z1543,(R u51 (R Z2616 u49 49) 51),Z3654⟩,⟨(R (R Z647 u69 69) u73 73),(R Z1839 u44 44),(R Z2883 u64 64),Z3862⟩,⟨(R (R Z1046 u5 5) u17 17),(R (R Z2140 u44 44) u58 58),Z3225,Z4010⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z2346,Z3408,Z4162⟩⟩⟩,⟨⟨⟨Z141,(R u91 Z1424 91),Z2374,Z3488⟩,⟨Z462,Z1583,(R (R Z2697 u114 114) u115 115),Z3719⟩,⟨(R u71 Z745 71),(R u37 Z1910 37),(R u57 Z2925 57),Z3940⟩,⟨(R u7 Z1139 7),Z2250,Z3297,Z4058⟩⟩,⟨⟨Z267,Z1446,(R Z2408 u39 39),Z3563⟩,⟨(R u91 Z529 91),Z1634,Z2794,Z3763⟩,⟨(R u16 Z776 16),Z2022,(R (R Z3100 u122 122) u123 123),Z3968⟩,⟨Z1196,Z2267,Z3313,Z4107⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z1531,(R (R Z2456 u44 44) u64 64),Z3617⟩,⟨Z596,(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z2830 u39 39),Z3830⟩,⟨(R Z991 u28 28),Z2056,(R (R (R Z3180 u30 30) u58 58) u64 64),Z3992⟩,⟨Z1222,Z2330,Z3339,Z4144⟩⟩,⟨⟨Z440,Z1550,Z2647,Z3661⟩,⟨Z659,Z1848,Z2889,Z3868⟩,⟨Z1080,(R (R Z2164 u105 105) u122 122),(R Z3234 u64 64),Z4015⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z2351,Z3424,Z4166⟩⟩⟩,⟨⟨⟨Z160,(R u91 Z1428 91),Z2380,Z3501⟩,⟨Z485,Z1588,(R Z2722 u49 49),Z3742⟩,⟨(R u71 Z751 71),(R u37 Z1914 37),(R u57 (R u51 Z3001 51) 57),Z3951⟩,⟨(R u7 Z1148 7),Z2255,Z3301,Z4064⟩⟩,⟨⟨Z293,(R Z1470 u30 30),Z2414,Z3569⟩,⟨(R u16 Z547 16),Z1650,(R (R Z2802 u114 114) u117 117),Z3789⟩,⟨(R u16 Z780 16),Z2029,(R Z3104 u122 122),(R (R Z3974 u50 50) u114 114)⟩,⟨Z1201,Z2271,Z3318,Z4112⟩⟩,⟨⟨(R u71 Z364 71),Z1535,(R Z2483 u80 80),Z3635⟩,⟨Z602,(R u51 Z1773 51),Z2859,Z3839⟩,⟨(R Z996 u28 28),(R u57 Z2070 57),Z3198,Z3997⟩,⟨Z1226,Z2336,Z3373,Z4149⟩⟩,⟨⟨Z446,Z1556,(R u51 Z2655 51),Z3668⟩,⟨(R Z702 u80 80),Z1857,Z2900,Z3876⟩,⟨(R Z1100 u30 30),(R (R Z2168 u105 105) u122 122),Z3257,Z4022⟩,⟨(R (R (R Z1338 u82 82) u89 89) u122 122),Z2359,Z3433,(R (R (R Z1338 u82 82) u89 89) u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
