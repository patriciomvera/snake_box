import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1856964 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116561118134336) (lf 57349) (lf 57349)) (lf 88858040197222780681601030) (lf 1958095) (lf 3375401)) (node (lf 1433745) (lf 26941189365801) (lf 16711884953) (lf 3195229)) (node (lf 47832446984211) (lf 12953395353) (lf 66527500755045) (lf 1105987)) (node (lf 35736342732825) (lf 869299194305052832) (lf 1810621) (lf 117659019165736))) (node (node (node (lf 1409359877) (lf 15302418532) (lf 1409359877) (lf 1409359877)) (lf 10920940892388331913224) (lf 12544200349672429731908) (lf 3260721)) (node (lf 7674638256168252833928) (lf 12953460905) (lf 14832804045) (lf 3391851)) (node (lf 18143619751945) (lf 35738222026805) (lf 15638241449) (lf 16644104312)) (node (lf 2617548835) (lf 15369674949) (lf 3227907) (lf 15033794604))) (node (node (node (lf 581639) (lf 15436734566) (lf 581639) (lf 581639)) (lf 1417261) (lf 47834326425623) (lf 3506491)) (node (lf 29139004497941) (lf 1387141674136125476) (lf 6913040483) (lf 3375481)) (node (lf 1286173) (lf 12684992669) (lf 15906676909) (lf 15033630744)) (node (lf 24741763391493) (lf 647245) (lf 3162383) (lf 126455917625396))) (node (node (node (lf 6198790635083801870468) (lf 15302656100) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8707709974640019669132) (lf 1549304248486510616) (lf 3293515)) (node (lf 117108257235077) (lf 12953510069) (lf 129757741613220) (lf 10201653272)) (node (lf 2214846487) (lf 69823216672815) (lf 1071986469257216176) (lf 117658213859356)) (node (lf 99517145063557) (lf 14027432133) (lf 3522841) (lf 12885426234)))) (node (node (node (node (lf 286739) (lf 126456722931776) (lf 286739) (lf 286739)) (lf 127004935774371) (lf 123709085556881) (lf 3522857)) (node (lf 1695903) (lf 26941055115281) (lf 6107586587) (lf 3318163)) (node (lf 84023517546408279781031942) (lf 864791196094234776) (lf 1621361843598295080) (lf 1695879)) (node (lf 123705863954589) (lf 680003) (lf 1720445434923434078) (lf 136350717116456))) (node (node (node (lf 4630814725) (lf 16644595832) (lf 4630814725) (lf 4630814725)) (lf 11879653541) (lf 12544200349672429617172) (lf 3473717)) (node (lf 1812127763) (lf 3691421747) (lf 1826911) (lf 3244399)) (node (lf 10330573015638421454856) (lf 33539064504349) (lf 16712016041) (lf 92369177608216)) (node (lf 6644129827) (lf 12027664488512300269574) (lf 3318163) (lf 11543756844))) (node (node (node (lf 1630343) (lf 1695870) (lf 1630343) (lf 1630343)) (lf 33538393350181) (lf 12617969311018801217558) (lf 3440961)) (node (lf 29139004465157) (lf 1387141674136010772) (lf 6913024035) (lf 3473785)) (node (lf 51129237069837) (lf 35738356244527) (lf 15906676941) (lf 10201579544)) (node (lf 55528088969221) (lf 745551) (lf 3293455) (lf 105565330604086))) (node (node (node (lf 42334217805837) (lf 126459138850916) (lf 42334217805837) (lf 42334217805837)) (lf 3288719399) (lf 136904298930391) (lf 3424597)) (node (lf 117110136283269) (lf 12953510057) (lf 61029808136231) (lf 11275395112)) (node (lf 4228112407) (lf 105565935485086) (lf 811091) (lf 136349911810076)) (node (lf 125906229502117) (lf 13758931085) (lf 3391773) (lf 1695802)))) (node (node (node (node (lf 1204359) (lf 1597519) (lf 1204359) (lf 1204359)) (lf 6715398561535624495238) (lf 5839167571) (lf 3309867)) (node (lf 3288473613) (lf 97318524526761) (lf 51132995575837) (lf 3424613)) (node (lf 118209782145171) (lf 34638710399003) (lf 1908967) (lf 14362402902)) (node (lf 123705863938201) (lf 1613893) (lf 1720444884026638398) (lf 11543199788))) (node (node (node (lf 11074117765) (lf 14228774996) (lf 11074117765) (lf 11074117765)) (lf 58827026571307) (lf 120960776315028) (lf 3408183)) (node (lf 1220629) (lf 3959873587) (lf 123710025162911) (lf 3342703)) (node (lf 1269787) (lf 35738221912093) (lf 13355938164705535475754) (lf 10201022488)) (node (lf 11476983971) (lf 14564335815) (lf 3449251) (lf 12080144436))) (node (node (node (lf 22541666164741) (lf 126458065109076) (lf 22541666164741) (lf 22541666164741)) (lf 90673421238057828838834188) (lf 122060287959190) (lf 3211591)) (node (lf 86321931657363) (lf 1499191) (lf 59930162274341) (lf 3416479)) (node (lf 85837127663781805736280076) (lf 69823350956087) (lf 69826438324271) (lf 100066027552796)) (node (lf 95119098552483) (lf 12175328519692063703106) (lf 3211543) (lf 13893025846))) (node (node (node (lf 253969) (lf 15436071014) (lf 253969) (lf 253969)) (lf 4228243495) (lf 15101272277) (lf 3359063)) (node (lf 7822230220957683957892) (lf 16711606441) (lf 13208364209916567142438) (lf 12080701492)) (node (lf 14966579355) (lf 11806492703664705601584) (lf 2039929) (lf 100066832859176)) (node (lf 8412490009117514285188) (lf 8707854109071898083468) (lf 3178785) (lf 15301640250)))) (node (node (node (node (lf 1597603) (lf 14362894422) (lf 1597603) (lf 1597603)) (lf 10920688686960707141640) (lf 1744981) (lf 3457325)) (node (lf 14026940557) (lf 106114751766697) (lf 15101305045) (lf 3457383)) (node (lf 13745439023113) (lf 11584834534455804051482) (lf 16712016101) (lf 15301927012)) (node (lf 123708011454617) (lf 11953940561512599404548) (lf 3162371) (lf 11543371820))) (node (node (node (lf 1105927) (lf 1835215) (lf 1105927) (lf 1105927)) (lf 10994736874783114616866) (lf 1761367) (lf 3522871)) (node (lf 29139004465171) (lf 3959840787) (lf 1013431976714764448) (lf 3424627)) (node (lf 10404224882845128286226) (lf 12953559197) (lf 1639370194860933196) (lf 10201194520)) (node (lf 55528088969251) (lf 1044949476048404616) (lf 3383707) (lf 116560312827956))) (node (node (node (lf 10268778629) (lf 125358687682646) (lf 10268778629) (lf 10268778629)) (lf 103915728511117) (lf 66526426882133) (lf 3162443)) (node (lf 117110136283283) (lf 1396149973036711958) (lf 13134568226422339960868) (lf 3441023)) (node (lf 8117414157133615939732) (lf 34638576148511) (lf 16040911023) (lf 13087506460)) (node (lf 125905692565667) (lf 1679437) (lf 3375385) (lf 125356540198966))) (node (node (lf 647215) (lf 16040452267) (lf 14564368537) (lf 3342681)) (node (lf 47830433718291) (lf 16711688373) (lf 1071984270166769830) (lf 1105978)) (node (lf 18144022470681) (lf 12953575613) (lf 1693423836756508760) (lf 13087604776)) (node (lf 30239321546787) (lf 909391) (lf 3211559) (lf 12885450816))))) (node (node (node (node (node (lf 155653) (lf 117660629778496) (lf 155653) (lf 155653)) (lf 88859811084653856798556166) (lf 15101206733) (lf 3408169)) (node (lf 1695889) (lf 35737416622125) (lf 6376104027) (lf 3277149)) (node (lf 47832447049751) (lf 16711688361) (lf 57731273498665) (lf 1597575)) (node (lf 35736342732817) (lf 1597507) (lf 15906611389) (lf 15033761832))) (node (node (node (lf 2483101701) (lf 15435874371) (lf 2483101701) (lf 2483101701)) (lf 11342766245) (lf 12544200349672429731860) (lf 3375413)) (node (lf 1204243) (lf 11879653521) (lf 14832803997) (lf 3178861)) (node (lf 10330320810210796666888) (lf 35738222026797) (lf 2040041) (lf 1032199)) (node (lf 2885984291) (lf 14295801989) (lf 3252619) (lf 125355869110316))) (node (node (node (lf 1122439) (lf 16643981391) (lf 1122439) (lf 1122439)) (lf 26941055131685) (lf 52232641372183) (lf 3350935)) (node (lf 46731190542357) (lf 1387141674136125460) (lf 7181475939) (lf 3408249)) (node (lf 18143888236565) (lf 864795044384964764) (lf 1941709) (lf 125354526933016)) (node (lf 55528357437477) (lf 630851) (lf 3211535) (lf 136351522422836))) (node (node (node (lf 1155085) (lf 15436873830) (lf 1155085) (lf 1155085)) (lf 8707709976289488437388) (lf 123709622509781) (lf 3342667)) (node (lf 117110136316053) (lf 12282405033) (lf 1892455) (lf 10469212167)) (node (lf 4228128799) (lf 69823216672799) (lf 130857723101360) (lf 15033663516)) (node (lf 125906229469349) (lf 14832771277) (lf 3195163) (lf 548922)))) (node (node (node (node (lf 9518817198302440767492) (lf 136352327729216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338443943) (lf 1843409) (lf 3162411)) (node (lf 1695919) (lf 35737416605713) (lf 12765570287955625000986) (lf 3342687)) (node (lf 118207768879251) (lf 1116998272919437480) (lf 15638257893) (lf 14227767303)) (node (lf 123705863954585) (lf 811075) (lf 1720445434923434046) (lf 11275321384))) (node (node (node (lf 9463472261) (lf 1032259) (lf 9463472261) (lf 9463472261)) (lf 8560081976655523119240) (lf 121510330671253) (lf 3506485)) (node (lf 82814444134824463330082835) (lf 3959857203) (lf 69825364451415) (lf 3260783)) (node (lf 10330573015638421438472) (lf 33539064438813) (lf 7449976939) (lf 94568200896536)) (node (lf 87650737709102135901454371) (lf 12027736546106338197510) (lf 3326211) (lf 100067638165556))) (node (node (node (lf 1122313) (lf 117661971955796) (lf 1122313) (lf 1122313)) (lf 59927477755949) (lf 122609976533143) (lf 3522881)) (node (lf 46731190509573) (lf 12685058213) (lf 1876069) (lf 3539321)) (node (lf 51131384569883) (lf 35738356244511) (lf 15906676909) (lf 92369446043676)) (node (lf 29140078338053) (lf 876623) (lf 3326223) (lf 12214362166))) (node (node (node (lf 918820095555379332) (lf 136354743648356) (lf 918820095555379332) (lf 918820095555379332)) (lf 4228259887) (lf 123709622509721) (lf 3473749)) (node (lf 6641530511650192507012) (lf 12953510041) (lf 13208364209916567371846) (lf 11543085063)) (node (lf 6375596055) (lf 1581121) (lf 811059) (lf 10470015004)) (node (lf 125905692565637) (lf 15906611405) (lf 3440925) (lf 14227767354)))) (node (node (node (node (lf 1335431) (lf 14227767363) (lf 1335431) (lf 1335431)) (lf 8486322024707295297670) (lf 6107603027) (lf 3375405)) (node (lf 2214731785) (lf 11879702701) (lf 1567303803656110156) (lf 3457381)) (node (lf 6715326495144419672198) (lf 33539064422427) (lf 15638257833) (lf 1835015)) (node (lf 123705863938193) (lf 55531042086981) (lf 70927023808577) (lf 105564659515436))) (node (node (node (lf 13221601413) (lf 14362001487) (lf 13221601413) (lf 13221601413)) (lf 32438613270563) (lf 118761551593620) (lf 3424567)) (node (lf 15944596496403) (lf 3691405347) (lf 123160269275294) (lf 3482023)) (node (lf 32437673631771) (lf 33538661785629) (lf 1941613) (lf 105563317338136)) (node (lf 1351717) (lf 15638143175) (lf 3482023) (lf 13087703092))) (node (node (node (lf 22541666230281) (lf 136353669906516) (lf 22541666230281) (lf 22541666230281)) (lf 90673421238059478307602444) (lf 118761685827734) (lf 3227975)) (node (lf 99516071190675) (lf 30239992635415) (lf 13134568226422340206628) (lf 3359103)) (node (lf 85837127663780156267462668) (lf 69823350956079) (lf 69826438291503) (lf 10469457948)) (node (lf 99517145063587) (lf 1695949) (lf 3227927) (lf 116560447045686))) (node (node (node (lf 385041) (lf 16644030584) (lf 385041) (lf 385041)) (lf 7449468967) (lf 136904298930389) (lf 3490135)) (node (lf 1237015) (lf 16711606425) (lf 131407143297191) (lf 12214255623)) (node (lf 14966579351) (lf 11806492703664705601568) (lf 206716776947816) (lf 11274764328)) (node (lf 8412526037914533249156) (lf 1695823) (lf 3277089) (lf 15435874362)))) (node (node (node (node (lf 873787397950718084) (lf 1835075) (lf 873787397950718084) (lf 873787397950718084)) (lf 10920940892388331929636) (lf 48933972369477) (lf 3522861)) (node (lf 10805715081) (lf 11879686313) (lf 123709890928797) (lf 3539303)) (node (lf 48929945346069) (lf 11584825526706189451290) (lf 1908965) (lf 15435874311)) (node (lf 123708011454609) (lf 14295867589) (lf 3187075) (lf 13892943916))) (node (node (node (lf 73735) (lf 15301640271) (lf 73735) (lf 73735)) (lf 10994736881380318601250) (lf 48934106587159) (lf 3359035)) (node (lf 46731190509587) (lf 1482805) (lf 1013431976714698912) (lf 3473779)) (node (lf 10404368998033204142098) (lf 103915996946589) (lf 1639370194860736556) (lf 13892780056)) (node (lf 29140078338083) (lf 1044953874094915720) (lf 3178761) (lf 117659824472116))) (node (node (node (lf 10268844169) (lf 126458199326806) (lf 10268844169) (lf 10268844169)) (lf 8707709976289488486564) (lf 48934106603545) (lf 3195211)) (node (lf 99516339658901) (lf 1396146124410372118) (lf 129757943210180) (lf 3539327)) (node (lf 8117414157133615939724) (lf 69823216705591) (lf 131407076245678) (lf 10469629980)) (node (lf 125906229436579) (lf 6241755205) (lf 3408153) (lf 126456051843126))) (node (node (lf 9961593105864873607174) (lf 16040452263) (lf 16711950553) (lf 3359067)) (node (lf 30238650343447) (lf 12148088985) (lf 127558852591782) (lf 12885426183)) (node (lf 35736342749213) (lf 12953559217) (lf 16712007896) (lf 11274936360)) (node (lf 56627600613411) (lf 1712335) (lf 3227943) (lf 13087801408))))) (node (node (node (node (node (lf 286725) (lf 15033958464) (lf 286725) (lf 286725)) (lf 88859811120685952352403462) (lf 1712333) (lf 3424553)) (node (lf 1302663) (lf 35737416622121) (lf 6241869851) (lf 3342685)) (node (lf 84022336846697872777953286) (lf 16711688345) (lf 66527500754985) (lf 1695751)) (node (lf 35736342700049) (lf 565315) (lf 15839494332) (lf 125355600674856))) (node (node (node (lf 4630585349) (lf 15436636262) (lf 4630585349) (lf 4630585349)) (lf 11879653543) (lf 12544182333624451366932) (lf 3391797)) (node (lf 1543675923) (lf 12953460881) (lf 14832738461) (lf 3309933)) (node (lf 10330573015638421454868) (lf 35738222026781) (lf 16712016041) (lf 1106046)) (node (lf 2886000675) (lf 8412670172895966150788) (lf 3285391) (lf 126455380754476))) (node (node (node (lf 1237127) (lf 16644694136) (lf 1237127) (lf 1237127)) (lf 59926672416811) (lf 12617996333166656897094) (lf 3375425)) (node (lf 46730922074117) (lf 1387137825643986964) (lf 6778806307) (lf 3424633)) (node (lf 18143888236557) (lf 1564735) (lf 1941677) (lf 126454038577176)) (node (lf 29139809902597) (lf 745549) (lf 3244303) (lf 12080627764))) (node (node (node (lf 24740957921293) (lf 16644833400) (lf 24740957921293) (lf 24740957921293)) (lf 1433647) (lf 14564384981) (lf 3195219)) (node (lf 99516339626117) (lf 12282405017) (lf 61029942616103) (lf 10470088732)) (node (lf 6375612447) (lf 106115691372719) (lf 130857454665904) (lf 125354795368476)) (node (lf 125905424130181) (lf 14832738501) (lf 3244315) (lf 1597498)))) (node (node (node (node (lf 1106053) (lf 12885934144) (lf 1106053) (lf 1106053)) (lf 127005875314855) (lf 1712273) (lf 3195179)) (node (lf 927837191354318982) (lf 35737416572945) (lf 1810525) (lf 3514795)) (node (lf 118208171548823) (lf 1116998272919339160) (lf 15638257893) (lf 14228185172)) (node (lf 123708011454623) (lf 1614019) (lf 1720445434923302974) (lf 98967589650476))) (node (node (node (lf 13221568645) (lf 1597566) (lf 13221568645) (lf 13221568645)) (lf 1400875) (lf 120960776315076) (lf 3522869)) (node (lf 10134659219) (lf 3557187619) (lf 69825364418591) (lf 3285391)) (node (lf 10805780629) (lf 35738221977645) (lf 7315742763) (lf 98966247473176)) (node (lf 11208532131) (lf 15503909063) (lf 3350935) (lf 12080070708))) (node (node (node (lf 13745036271621) (lf 15034122324) (lf 13745036271621) (lf 13745036271621)) (lf 90671650296583557193433100) (lf 122060287959238) (lf 3547567)) (node (lf 46732801187861) (lf 12685058197) (lf 57731139264581) (lf 3187075)) (node (lf 85835946946058649289785356) (lf 69823350956091) (lf 15906480301) (lf 94568469331996)) (node (lf 55528894341157) (lf 745539) (lf 3490067) (lf 13087719478))) (node (node (node (lf 918828891648401540) (lf 15301853284) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449485359) (lf 16711885015) (lf 3490133)) (node (lf 7822122132367603810436) (lf 16711688375) (lf 13208364209916567371814) (lf 11543830572)) (node (lf 6375858207) (lf 70922862583841) (lf 679987) (lf 94569274638376)) (node (lf 125906229436549) (lf 14832738445) (lf 3490077) (lf 14362001466)))) (node (node (node (node (lf 1335443) (lf 14228676692) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 5704933395) (lf 3391789)) (node (lf 3288473609) (lf 11879702697) (lf 1567303803656044572) (lf 3539301)) (node (lf 1253401) (lf 34638576050203) (lf 16712016103) (lf 1835143)) (node (lf 123708011454621) (lf 46734412128261) (lf 211114890608704) (lf 11543273516))) (node (node (node (lf 13221666949) (lf 14362992726) (lf 13221666949) (lf 13221666949)) (lf 58827831877675) (lf 120960574849172) (lf 3473719)) (node (lf 29138736029715) (lf 3691405331) (lf 122609909481630) (lf 3359091)) (node (lf 32437539397651) (lf 12953559221) (lf 59930565189677) (lf 10201096216)) (node (lf 24741763391523) (lf 1044953874766020804) (lf 3514795) (lf 12080242740))) (node (node (node (lf 9739988966106397196292) (lf 14228111444) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 130303739125925) (lf 122060220711062) (lf 3260743)) (node (lf 117108257235091) (lf 34638307581975) (lf 13134550210374361710628) (lf 3383707)) (node (lf 85837127663781805736230924) (lf 69823350956063) (lf 13503516619794991923246) (lf 105563585773596)) (node (lf 125905424130211) (lf 1679555) (lf 3277079) (lf 117659958689846))) (node (node (lf 647185) (lf 7449600047) (lf 123709622493337) (lf 3539287)) (node (lf 17044108140563) (lf 12953493673) (lf 130857454854342) (lf 12214919222)) (node (lf 8191210140627843104918) (lf 11806492703664705503264) (lf 206716776947800) (lf 105564391079976)) (node (lf 8412526040113556504708) (lf 647239) (lf 3359011) (lf 16643981370)))) (node (node (node (node (lf 1089541) (lf 1835203) (lf 1089541) (lf 1089541)) (lf 10920940888539839889416) (lf 46734814781461) (lf 3178801)) (node (lf 11879456905) (lf 12953460909) (lf 15101305037) (lf 3178857)) (node (lf 18143619768329) (lf 11584834533905444192282) (lf 15638241449) (lf 15436144742)) (node (lf 7084274890716363292816) (lf 15369609413) (lf 3195139) (lf 116559775957036))) (node (node (node (lf 188423) (lf 15302516836) (lf 188423) (lf 188423)) (lf 96218878664867) (lf 52232775720983) (lf 3391803)) (node (lf 46732801122323) (lf 33538661720085) (lf 1013431976446263456) (lf 3539315)) (node (lf 10404369013426501148690) (lf 12685058221) (lf 1941733) (lf 116558433779736)) (node (lf 55528894275619) (lf 1044953874766020744) (lf 3211529) (lf 15033860148))) (node (node (node (lf 11342585993) (lf 136353804124246) (lf 11342585993) (lf 11342585993)) (lf 8707655931444491223180) (lf 66526426882073) (lf 3244363)) (node (lf 117108525703317) (lf 1396149973036613654) (lf 129757943210148) (lf 3178881)) (node (lf 8117414157133615890572) (lf 69823216705583) (lf 130857723298000) (lf 13892812828)) (node (lf 99517413531813) (lf 7315497029) (lf 3424537) (lf 136351656640566))) (node (node (lf 1187975) (lf 8781505959783715651750) (lf 15101272217) (lf 3490139)) (node (lf 47830836387863) (lf 16711590057) (lf 130857387475110) (lf 12886007872)) (node (lf 35736342749209) (lf 12953559201) (lf 1941725) (lf 13892911144)) (node (lf 30239724216359) (lf 1695943) (lf 3260711) (lf 12885549120))))) (node (node (node (node (node (lf 548869) (lf 125357211287616) (lf 548869) (lf 548869)) (lf 96218610196643) (lf 15101206733) (lf 3457321)) (node (lf 1433735) (lf 35737416605737) (lf 6376087579) (lf 3277151)) (node (lf 84023517438318590189256710) (lf 16711491737) (lf 66527500738601) (lf 1105999)) (node (lf 10625473221738958618640) (lf 581699) (lf 69826438225983) (lf 126455112319016))) (node (node (node (lf 2483200005) (lf 16643981379) (lf 2483200005) (lf 2483200005)) (lf 15637749927) (lf 12544200348022960848916) (lf 3424565)) (node (lf 1812111379) (lf 7084346957107568115856) (lf 1008927826794610844) (lf 3211631)) (node (lf 10330573011789929414664) (lf 33539064504365) (lf 1908905) (lf 85772107743256)) (node (lf 3422871587) (lf 1630279) (lf 3293443) (lf 136350985551916))) (node (node (node (lf 1368199) (lf 1032271) (lf 1368199) (lf 1368199)) (lf 59926403964941) (lf 12617996333166656897046) (lf 3408193)) (node (lf 46732801155093) (lf 11363464594523139899412) (lf 7181492323) (lf 3449251)) (node (lf 51129505521691) (lf 35738356244535) (lf 15906480301) (lf 136349643374616)) (node (lf 55528894308389) (lf 876621) (lf 3260687) (lf 12214288438))) (node (node (node (lf 24740957888517) (lf 1835134) (lf 24740957888517) (lf 24740957888517)) (lf 3288719403) (lf 15101272279) (lf 3391829)) (node (lf 117110136348821) (lf 16711606453) (lf 56631493189671) (lf 11274616839)) (node (lf 2080595991) (lf 106115691372703) (lf 129757943038128) (lf 126454307012636)) (node (lf 99517413499013) (lf 15906480325) (lf 3277083) (lf 647226)))) (node (node (node (node (lf 1597573) (lf 1695811) (lf 1597573) (lf 1597573)) (lf 127005875298467) (lf 15101206673) (lf 3260715)) (node (lf 1187857) (lf 11215841098488869093392) (lf 51133398294557) (lf 3391845)) (node (lf 118209782161559) (lf 1116998272785121432) (lf 16712016103) (lf 14362001415)) (node (lf 106113677893785) (lf 1630403) (lf 14093889002892771967038) (lf 100067101294636))) (node (node (node (lf 10000375941) (lf 14227767375) (lf 10000375941) (lf 10000375941)) (lf 32438747504683) (lf 990910679573102740) (lf 3359031)) (node (lf 84672462880915) (lf 3557187603) (lf 12913148743045081579550) (lf 3309935)) (node (lf 7969714099905612644488) (lf 35738221977629) (lf 7449960491) (lf 100065759117336)) (node (lf 11476967587) (lf 8486466157489704943750) (lf 3416479) (lf 105565196386356))) (node (node (node (lf 22541129293829) (lf 125358553464916) (lf 22541129293829) (lf 22541129293829)) (lf 90673421238059478307651620) (lf 999917878962077846) (lf 3178821)) (node (lf 46732801122309) (lf 103366241058964) (lf 59930430971973) (lf 3219847)) (node (lf 85837127663781805736280084) (lf 35738356211759) (lf 1957999) (lf 98966515908636)) (node (lf 55528894275589) (lf 876635) (lf 3162391) (lf 12214460470))) (node (node (node (lf 918828892453707908) (lf 136354877866086) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449468971) (lf 14564384921) (lf 3539285)) (node (lf 7822230218758660702340) (lf 12282306713) (lf 13208337187768711561254) (lf 12080021511)) (node (lf 14966595743) (lf 11806208975238779502624) (lf 203416228479026) (lf 98967321215016)) (node (lf 6641602578041397330052) (lf 15906480269) (lf 3522845) (lf 1835066)))) (node (node (node (node (lf 1597587) (lf 14362001475) (lf 1597587) (lf 1597587)) (lf 26940786663433) (lf 102157552558725185994768402) (lf 3440941)) (node (lf 3288604689) (lf 12953460911) (lf 123709890928845) (lf 3359079)) (node (lf 18143619768341) (lf 11584834534455804051498) (lf 15638257833) (lf 15301640199)) (node (lf 123705863905425) (lf 55531042021381) (lf 211114890559552) (lf 13087637548))) (node (node (node (lf 13221798021) (lf 1835087) (lf 13221798021) (lf 13221798021)) (lf 10994520702001000833058) (lf 990910679573102740) (lf 3506487)) (node (lf 46730922074131) (lf 3959840803) (lf 1013431976714764496) (lf 3391859)) (node (lf 50031738724379) (lf 12953559213) (lf 59930162339885) (lf 13087473688)) (node (lf 29139809902627) (lf 972891882010476680) (lf 3547567) (lf 13893009460))) (node (node (node (lf 9740061023700435124228) (lf 15034138710) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 103915728511141) (lf 1777753) (lf 3342663)) (node (lf 99516339626131) (lf 1396149973036711974) (lf 13134568224772871192612) (lf 3408255)) (node (lf 8117288054694580748428) (lf 34638576148527) (lf 13503584176538449985582) (lf 10469531676)) (node (lf 99517413499043) (lf 13826097346) (lf 3326231) (lf 15033876534))) (node (node (lf 647199) (lf 16040468655) (lf 16711885013) (lf 3227993)) (node (lf 30238247673875) (lf 12953493657) (lf 130857454854310) (lf 475143)) (node (lf 1318945) (lf 11806492703664571285536) (lf 206716307046488) (lf 11274838056)) (node (lf 1368103) (lf 778319) (lf 3457315) (lf 1032250)))) (node (node (node (node (lf 872488965) (lf 15301640259) (lf 872488965) (lf 872488965)) (lf 10920940892388331929608) (lf 51133264076869) (lf 3244337)) (node (lf 11879587985) (lf 11879686289) (lf 15101304989) (lf 3359083)) (node (lf 48929945346057) (lf 1548349) (lf 16712016101) (lf 16643981319)) (node (lf 1335331) (lf 13758931077) (lf 3219847) (lf 117659287601196))) (node (node (node (lf 319495) (lf 15435874383) (lf 319495) (lf 319495)) (lf 11678343330) (lf 52232641470487) (lf 3440955)) (node (lf 15944596496389) (lf 11363464594523139899412) (lf 1013430876934635680) (lf 3252619)) (node (lf 10604470418) (lf 12685058205) (lf 15906676941) (lf 117657945423896)) (node (lf 29140078370853) (lf 1044953874766004360) (lf 3227913) (lf 125356405981236))) (node (node (node (lf 11342651529) (lf 14362329174) (lf 11342651529) (lf 11342651529)) (lf 8707709976289488486540) (lf 66526426865689) (lf 3260747)) (node (lf 99516071190661) (lf 104465886920854) (lf 127558718357668) (lf 10200743943)) (node (lf 2214846491) (lf 69823216705567) (lf 130857723297968) (lf 116558702215196)) (node (lf 125905692598437) (lf 7315628109) (lf 3490073) (lf 12214845494))) (node (node (lf 1302673) (lf 1450033) (lf 136904298930329) (lf 3178845)) (node (lf 47832447000599) (lf 16711590041) (lf 1908841) (lf 1597447)) (node (lf 18143888220177) (lf 106115557105825) (lf 1941693) (lf 116559507521576)) (node (lf 56628540153895) (lf 1827023) (lf 3326247) (lf 13893107776))))))
set_option maxRecDepth 524288 in
private def p1856964 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb4c16a81f7012a024c0118021009608dc395866b0e66239447bc72d03ba149c369466b809a01cc02788e300460084012800500020bd439682c50c5216cc34984d509ae14b411c83030c1a1d1c2cf85010bf2080a11bc073009e0f141898071009a080416982d503ee04c407980950126008c010804b003a08dc33588e505f61ecc378878d0f72149c14d822b03a2006c477c0d5015d19ae039804f11c6008c0108025000a000424982c50c5216cc34984d509ae14b411c860d0b3e17e410185010cc9182e14d82a10f2508de039804f078a0c4c4718071009a080416980230042009400280010c160b14249814b09aa135c29682390c1a167c2fc82030a02183a0a5c3c500e201cc026804f04020b5404a809300420094002800300021a3c34985af0b66191c335836f064a052c11b84270c1a10442cf85d1020d182e039804f11c601c40268023004200940028003000218a431585b30b6a1a4c33684d70a5a08e4305860d0b36167c35185d1020e104421384910a75238e00280010982130c101823911c617e2273c5af0d8615da189c3c500e201cc026804f04020b4c16a80950126008c010801f09ce2394477876d0f0a1dd416286270b6217ac189848d0a9623d619b858486270554189877291df00840118093012a01c4039804d009e080416a82d309ce23941e281f7009623bc39587430e660a64479c1df0a4208aa472c32f11ca0afc478c87b0c8d23be27383c500e201cc026804f04020b4c16a80950126008c01082c50c4a16bc323881511cb0cbc1b7481591ca20540ef88eb86021e4a472c8150a420c04455879291c71b3c30648158602201a273c3c5045a013c047801d09ce1db43c288150edd229e1928772902b07a40a0833d0a960984035839d09c1139e1e2804d03ee012c273872b0e8614840ef86d28dbb222436144e789ce0bec3df878d0a421b4e14d822a8d3b05541b785a9914e17a2273c2fb0f7e077c3c6449385f6105a1e2c04d078a0ccc198832b0e62013c27343cf80e6001430683cf11c9105e18087ae878b01c4039804d009e080416a82d30002000c20b8107078a025404980750046008400f8007000a16a41b786450c8e16e42d786b50bd218540aa8253090a14b447283d10b3e19642fc859b040619fc35184928d2f205400d469188160ef2307c30705f61f0a2d4c07100e60134027820105aa0b4c0008003082e041c1e28095012601d40118021003e001c002860f057e238c31186270cb2196c33085b90b62166c2cf85a90d6a17ac30b867f0d4617e4308815504a6080c1e7852d092714e4260856f0822124a332c3070602202a32ac70d10620232309c40b097d183e027804d0aad165e12984d70c2e1b1c34843c78fca1be400d43c5812a024c027804d00e601c40118021003e001400183c5078e165c195813d0bfb08ec2f386ad0c1d165e2e785af0c8e0dbc2ab82bf0c4e16c42f586170b2d173e2f486150b2f05541ef8252882f01c4039804d009e08041698095012601d40118021003e001c00280030002173c2e885d30baa166c2cf85a30b4a178c306865b0cca1aa42fe86550406238c1e7813d11ca08d4195807100e60134027820105aa02540498021003e105c0aa85e90b5e191c1b785568b2b1044213455791d6139e22084e68a131dd40cc878289cf1ebc180876e88830bdc17d8774882f1b740388073009a013c10082d305aa025404980750046009400f8007000612341ef849104a6184c30a86170b7216bc2d886970d6a1b4c32386c30d220dbc22085970ad2105c26b843f087614242c8858d09ca139a284c5090aae13aa284c6dd0a1216542ba45098d3a14222cbc56f0982165a476c2ff05f61e222cbc59711d71ccc39488e985ea1cb22cbc8e905f6165c3bf48e98b2e1ee2473c2a10ac9165e23c8431085a038c1d087be89cf15dc2cb444180e201cc026804f04020b4c03a80070002139c1d484410add0f3e1e781370475239632d85e300ea01c40038003027a08d41e848e386660afc31385b10bd6185c0aa825307be121429683d0840300140018001020a08042ea86ad0bf923861a3889e91bf226c30048dd86b6163246dc2d9024a176631786d50bb1236603d83d10b861b3c32d48d78a1e15ea46ac49b0861234e28c857a91a311cc467c499086118e62db8638919b1b5436948cb8a3a1372464c6c70d89231e45086c0918b0a1c0c0837691871b64319c6c70c6523060ff84ec917f16dc31645db8c4a1b442ed48bd8cde18aa45dc0d5086122e60cb808c916f1ad42b748b5836613722ddc07b00ae170436685ba9167039c16745cb89da15ac16d45ad80f616b42e548b1837e0b02109c1b1042522be2db86ca915b15040f484dc9157150426e48a9838e0b02337c5b50cd908fe2db866e835f098c12f81af047d229e3688646914b103c25d48a391361b02450c6d50d2d227e14381ff06de0b5c44ec64511371b5431748998d8a1b1c3244897801601ec2ce86cf0b85225600585a18b461682449c62911231acc349488f85520b0a446c5b70c95222e25083d691131b443334887893a0f5a442c3931107002c1e885a10d7e1972440c5b10c4d21fe36886c290fb1b0c43dc6d10c49187603d828f0b821b3430e41938326062404641e183a6078400d4879894a0f5a43bc4470ada0b6243ac3a10859) (ReplayFast.packedGroup 6 0x1caa109c1dd053608ac10988fe833b12dc25f816f033923f60ba88ef8b261d22474c04d0446001c39585410e8118be111862e90ff11dc2bd462f809a1d042e7c47b0af50f3e2a5872a8447149c0a58223065e024c01083cf00460b2404a86250b5e191c1bb8593000e1ea42d4c8670a830a6c48444f388ae11f4237884d11ee215a215c8e902090f3e01080230126088c0a58095060e0bbc3ee82a911ca0c4e1a88872853316a41bb42238a4e088a14ac5b30d91088e11182fb0de109f61a3836e8447088c12088fc84bb0eb4229425591320dda109c541081615841df83bd04f613cc1ce821300d60972111c60f029603cc04a8093011e008c012801f00960bec3c687b70662088c3df87bd08160a5423e83bf011a09f412a4295852a0a642d7864704160dda14cc6150d1e094c48a85330f8215642b0427d831610ac097425584460bec3db87b3011e012c00e87bd08160efc1d283e707ca159c43f84be8447183c17d87b30f1a052c00e82230f7211e41d083c503aa006c06ac0d50865088e0ba820b8b261f120bac331012a024c02680710046008400f800300020ddc32386490b5e16c430a85cf049a0f3c36786c50ba215d422c81068297149c02681750e6623bc14c80250042008c047814b06261cec370830305d21d1c39782a9122e188c31485b90b6618bc34982d7068a082c0ef82230e8624543a289050ab2157c12a827c841701340ba873306061d1c174872f0296012c01280210046023c18982a9122e188c2dc862f05ae0d1431485b30d2623bc14c873b0dc208ac4808743122a1d141058905811a0cdc1c0818d0e81240602681750e6623bc335874091df01340ba8313000e1caa18ac47b0e8105d60118021004a0c0433282ef09261f2448b86290b661a4c0ba85170a42202448a880682eb007402580250042008c0798131062a0c0433282ef0f92124c48b86290b661a4c37e87fb048205d440088ef003607444828209101224541e28806902b07441488207045505d601280210046023c0798131060219940a582ef0f92124c15489170c4616e431782d7068a18ac2da866d0dfa1ffc4028815011a062c0ba84b11206200a40ac31505220c0400e804b100a11f420c82411202205248cc8bf0589245e15482c4922b130428084d491d7006c1c6838f0775238e44984d4915723a4083487f8316186614a808c8bdf16cc314455787f60ff41de45098b6e17ba26fc6b30c310c5618a88ea882f21fc34743c58742137a18ac2fb000e105a169c6d10d1d001e0a580950126013403a80710046008400f80070006000419982c90c46189c2dc85b10c5e17ac30b815504a6093424283df0a5a0f441e7865f0b3e16942e885e7020a04f4158831505ad080629e84dc82970254049804f009a01cc03880230042009400f820105aa0b4c0a583c50a1223943b788e30eda155c3c288ab09fe14443c384c109aa1a3c2d78647114e0dba455c04f0042008c049809500e201cc026820105aa0b4c472876f0e521df43bc80f3011e012c00e88ab08f21e0c2058911877e242e1cd83d691571ba43be87790f0611f420583bf074a0f9c1f283e9115604bc0c5808d0526158413c825f05960972455c12d097d155e0f4851b11551426027804d0e5201c4039820105a603cc04a80230042009400f804b003a155c3b684410ede242c3c282c50c5216cc349850909fe135426085110f0d14263ba87830a1211f409789110efe244e20583bf085710ac25f49118ef210642a3c29d08160efc2b385470749243e44585849217146c485490d833204ba485c04f0eea19ac3c1490388b223de20884248cd7150414e88ae8aaf19ac220876e878b052c0388073009a013c10082d305aa07dc04a80930046008400f804b078a155c472890311ee1caa369c1dd0da5240e0108023012602540388073009a013c10082d505a6239447ec52705f61e3414d89090f7922be20585668c97192c45785728aaf012c00f80250042008c026804f012602540fb807100e6080416a82d302960f142ab88fd0e561ccc14c88f30e860b1431485b30d26240c3a089098816241e2a28566920713fc28b84d509821d1247ec04b003e00940108023009a013c04980f3026207dc03880730402007404a82d505a6052c1e2855711fa0b1431485b30d260c0448184ff0a2e1354260880892070c043c986fd0ff6240c40088ef00360744482c60b0455240e20c88050c1611f4480c7fb099623fe20583bf074a0f9c2b348fd803e0084011804d009e024c03880730402025416a82d302960f1440a48fb83be22aa474c5d10d9e178a1e2c66b078a238e198836f049a191c34ec6d10c2919ae19982bf049a08dc31343c589260c4e4748732846f1b1c30b414b80e201cc026804f04020b4c16a80950126008c010801f078a0c4c11b87290cd623943b7814b08f2038c453869d0bf31234218414b878a0c4c11b866b009e013439486e90efa1de403988e3099601c4011802500960074002800300021dfc0a584d509ae13fc29682390c1a167c2e885f9020e080c21c84e30a020ebc3c4848111f30ef41dd8405074919ae027804d0e5201cc471807104020b4c0118021004a0014000877508821dbc16286290b661a4c26a84d70a5a08e4306859f0bf2080c28083050f1108de039804f078a0c4c038804d0402)) (q (ReplayFast.packedGroup 6 0x191c2d786670c2a19142dc863b05c61cbc0398071000a000c0008903020e1d042e8859f0c1a04e4395823b05620d1c18c41398e6e1b8419f873b03ba0b3c06b801b102a064c09c4441809a03440108023004a08fc3a388ef0bd216bc3238093012a0dda189c313065a1cac2448740862723bc480423f85fa08fa148c5b50bd908fe396890f0a5219ac396852908820b22068c2fb01a1082e12a857481a3082c06884930626008c0108025052211e423782ef06021f244008803047e245a2f5c7c7064e1e3a11fc62d047e240a279c2ab0fdd0a46180891f1009093629e8806847b0d6c40640d18626082c00e804b004a0084011808f0126025407988ad05de08f427983210df2034211ec47d0bd50346190831f10fe03443f740dd81ba081e251843081a30bbc3e389170c5616d433686290b661a4c3f487e50322127c126812f0fd60344481801b0fda081c04684b10971081e0e8823d040e0a4440a825b11e613fc29984d90fe113ce17782c90c4a18ac2d785b50c8e19b41b784f30bfa0d1c48f87ee8bfb247c3eb45eb89e619b42da862b122e1f5a279c47909e5082e1898007012a024c0118021003e082c2f583010ea917ae00f80210046024c04a80070626082c18084930fc20c4615583290531082e105874f062210ae1908752862310ac480420b8622082c19287ac8bc713fc2b9420b8622082c0824311865e0c42189c2fb0042008c04980950cca0c1c3e182ef0fba0aa42f182bf0c4a16bc323831306dd178e19687a710ca1226293854086270c1c17783130fb90c460a685eb0b62189c1644299829a0afc44085ea820b0a640a64007809e013400381050ef21df43a587290f0611f40c88138849b11e406e812e84770934129852d0475084e291857a83c312040f081910f0507863be87790f0604e624f84bf08060f5a082c04d0426241417e874705ea1ccc477804d120a03cc0988213000e1c9c17e874705ea1ccc3708737020a1cf407380af03c20cfc1674105800e0254049804d00e2000c00084890bfa199c08285af0ba2191c2cf837706ea178c1888138920b0bec109442b8b261daa11bc253046e19a2109c42b009a084c39689210e66001c3938131120a18ac2da866d09121cf43a0873b0e6e248a492c403097d248e24d8195067216140ad83ef07ad248602680950126008c01088ef1202243e19087308857084c2158493000e03cc02589050c5616d4336848906021d54400847901ba04bc0c88804920b001c0268071004600840018001122e0b1408282ab0ba604e42d185e48857084c177842b000e22b43a745fd800e0254049804d00e2122433385af0c8e1b0c2fe48ad8f7a22ae24f81910c2f102c23e84be8bfb000c00083750aea0d1c22c88ab027110ae456842b0c5616d433684890c4e16c430b86250b5e191c00380f30096243c2c985fd120a213448fc40b0322127c25f490f885618ac2da866d091218942d78647000e03cc04a8093009a01c401180210096000c000890106ea0c8409c85e30b3e174408283510fd61dac482c0dd025e22f60c888668913001c02680710042009400180011206041c2e8859f0bc604ec2448485084d17f604a809300e601c4011801f000a000c3b187510a4e102c474874d065a0dbc1268253068e14b42fe8138915b11e40108025085618ac2da866d09e521fe19683210f21084e02682130cca1ccc18187468c1f22f42124213809a084c39687470a520134307866b90fe1cf2307c04d0042009421584418c5616d4336857b08ae11b421284110e7d10ae003804d00e2008c010800300020b241628321055210ac09c4213812a024c0118021060e0bbc30787dd05520b1431285af0c8e0c4c1b783210fe9052e4788376800f013c026814b0e52084c220800709fe013c0a58023004a19ac28d85110f0a1e1c48a868f0b5e1b0c02789090ae519ae29187888427001c027804d02961ca40118021004a1dbc10987750a461e2428d85110f0a1e1c48a86930b6618a448b82eb0ee117e643e85728427001c027814b00460084012832f04261e2416486290b66146c28886930f0a24543c34213865e001c27f804f0296008c01080250a2a147c3c38785098205d626a86930b6618a41644007809e01340a5872902ea1104027814b02ea1dd43be87790ede084c003876d0a8f151419b890e8427052c027876f02ea1dd402687290ef2012c00e878308fa001c3b6866b0a8d05d6027804d02961ca404a8093004600841098909120a05d4027814b0ef2007437480f30262013439480e3015e006c23c80950126008400f891d0eda0cc41bb86470b5e17a42fc815482eb007402580210046013c0498095029601343948213120a1de43bf81750f061db423e840b067a22b42a283bf0b0a0f941d249058296013c010802301260254026872904261dbc4848904923b0cf448dc1d7059d24262c9878a920f1b442f44905865e24061bb822391e20b22109c78911da0bcc3b78771055223941a8878a8297149c02682230296023c109874106d60504238840b0932067247fc33d11fb15142c2462f8a661582109c04d044618bc3a3814b0042009439e87410426115c233873f0822109433385af0d8623bc2ba48e98536241a109c223009a052c31787470e7a1d04474872d0dc21cdc0a0808f00960074171821311fa) (q (ReplayFast.packedGroup 6 0xf5c202854303120cfc2c0876b0ace09fc43385b504fa1a3a2dac177030216d43a447e584aa15e22d4c5270b5109c6095812500a609c2391c4110aee1b7421146d38a921ad61ce851b09b5181636386048d2707a416746658a161372273c4e70cc91a3e17187de8ce314cc2c2466d864a19b232ec65d07a119b60c083728c1b20b442483d70a861832333c48d0b091996333868f0b71180e16986028cb30624416884907ae0cd42a185fc8c4b043c22945b989aa15a42124189831221cc43385af88f6084a266c47b11a508ee0bb81810e92219c23f84be831320b442485b910f206244068339105a212409c4189905a21242dc887907ae062422b845f10ce1d242018191097d0626416884907ae150c41688490b7221e43e284cd10be0f5c32c86250b5e1b0c0c484ff0aed0626424872510ce101423389250aba159c0c4823a8cb31fdc190882d109221e415581930cca06cc45881cd0cb21e2a335c4c110d919a606384248ccb1ea4316c3410b0916e63e285b90c5a21c232fc50b09b518b6266885f0a220eb4416884907ae13ec27a827b0a8610142b3862d076a119c433462d90921c941f2886708ce249415284b68b731f143fb876b0652033415582c30c4a16bc361882d10920f5c2dc874908be15dc27f850110da150c32f45b9905a21241eb85b90f16219c189c82d1092221c39284030b6a062c2a18527062516e63e2876b0fee0ca406682ab058618a42d986930c4a16bc36186230b721ad4416884907ae1c94282857710ce221c201862d0b6a18542a1813906860a4c2b3851b10da071c2608915083615ba32fc39d09b5166e2cd8574899b20b442483d7099a0334063876b0e9221e445e85b510cd1966465886c831f0ce40c785850bd30fbc0ae44cd905a21241eb85430fee0aac416884907ae17a4266462d910e06642dac47d1249133620884590586188c312862b0b7216bc2da86b50d8619b42b785771206133427f839109b621b22f4c849105a0c7c19483270ed61ea443c85df8a9a16122d2c59b0af1168e0e082208b3f0c8c1b8442f87a2169432f4271856203dc07d800b0b3a167c2e1807b048f07f41ab82d6834f0e6c232842c82a31a342ef40b38a0e15dc36485b30c0e1b142d886490d8616bc34785e90d8216e431d818110561c8c423831f0c5a08841b7821b00a601441388867067a1fdc3d4827d069601ec2e185c50b3e168c2ce865b0bf6196429b8535085e0f4409b8151029e091c059831b034e002a32cc4d302e21314102442f891a0cf43d48849105620b442385370a6a0f441eb848f10aa0b34238839b085d18b6143833d0f51189e19382ab116118560c588b88c1b212441685fd90ce17b644385848bc707fc16b459b90fa0b0a2a3c03d007e0b6a29fc50303fe086a294c13907ca0f5a249c87d0581122606382c888831b5433842a582de027c04642298b2615d2082c2a504521d8c2ba84ff0eba1d643b585930eaa04143b2853d09b60e741eb410588161d643ae84ff0a0e1d2c15081050acd08a63b184ff0eba1d6422b822908821d841d6840b076a0ef41eb839b073a1d7c3b2845f0a0e1c9c02f874a888311643af84ff0eba1d6422087650a0e1d2c3ac875d08b21d7c3b1840b08ae1174393805f1221112e0bb837288830e8426d853f07ad08a63b385010eca14143a584ff04510c4e0cb86190acd08a629e84dd0ec6102c114856686230eb410684fa81c3038421942a58eba1d642b9857708ae1dac2c987550ec60a94393845f0ebe1264485842c854b102c22b875d0eb2066444384be806700bc019812f08960eda14cc39b085908fe1528297011908ee04f8277011907862cd865907a106c6087825c83270aac19082c082e3130426941398b0a04162a183d681a30254049837480e705c4259404f8ada1092026c893058100963e181c710d5007e3638668800f0d6c16c4001809e0004026872901a201cc027804d00021ca417b801f0042013c04980070002009404a87750e96229c484810480e70004027876f009a1ca400380930046008400f80730e960346455878280e70c443b94025809e01340008729000e024c0118021003e1e2401288ed0edd009601283050ee900961798771055200940f0874a804b0cbc14c40038742136a000c04d01a2000439982f5009a034400f80210046024c0008733000e1cb400183390e620c443934003809a034400e804b004a0084011800100e61d1c39687330272149c39b873b0e620c9c39580030a8e1cf2001c41905560c9c39582c50c5218ac2d985b50d2619b4481873f11f6000c22b8429091a23f209cc0d1009a0084011800700021ccc396873105560b1c31185b90c760ba4397874906b60c62039c3030e650006293804d01a2007402580210046024c04a8025047e1d1c189872d00020c7c03981390e560c8c39841398e6e1b840ee82cf01ae006c0ee86d3044a06c42a2825a80e71c9c19287308003013406880210046009411f874711de0002002c65b07a1000e39b874311f224541d687448003034402680210126008c04a8025047e1d1c1bb86490b621b1410584570bc603440268021003e001c0498441029a1c9c0118095004a08fc3a383130e5a000439e80e7040d000604a8093009a034400e804b003e00840118007004a08fc3a383130e5a11040a6872706ee) (ReplayFast.packedGroup 6 0xc5a410c8190e8d20760fc82d690331cac398828710230ac41a383710c8a226c2f187cd91ae1d123d9c7eb0f721cf43bf88530fa61d7c3ce87b30f9a1fee1958181050e17b4425846910991ece3ce875f0efe1cf43d987cd85f220023d9c32b05620d1c0c0889f11ae21423cbc2b1045e0c5a3bcc8610a0e1e0a3bbc77b0eee225a3acc81b106e1c4c44b47378d761174355470d90ae11743a0470985521b44161870390f618c2050c05b081a0282201c39b0806125c1f846ff855a0abc44a46e5898a1a9a36ac74b038e1d92368c2a905b11b3e15482d68d9b005c34b46c7871a10d235fc0170d6500ae237802a8d7b0ac4470401b8e2a006a35dc6e10d791ae639086ba8d6f1bd435c46b38dfa1ada356c6f10d651a5e38686968d571c4435646a18e3a1aaa34fc6e50d411a6638c869e8d1b1c9434c46898dd21a32340c6ed0d110f5e38483d68c871c1c34043af8072190a1c7c049071d0e0e380838287570ff41d7438787ea0e1a1d4c3f507510e1e1c383aa87530e1c1d443d78e060f5a00cc01907ad003e00783d6802f005c1eb401b903a006a35ec73700351aee414801a8d731f3400d46b78ff6006a359c7b300351ab640c801a8d57209400d46a18eb2006a34fc82100351a66416801a8d1b1de400d46898f2e006a340c8110035190e37f801a871f0e3c00d43838706006a1eac3d500350e361c6801a8b57190c2d545ff8c8617fa1e8c68907a101ee344807a80171a24005467d8d5a1aaa33bc6bf0ced17ee35f85fa8ba71afc2e946538d7e194a002c6cf00091676367859c8c9b1b3c34045c18d9a1702304c64d0c11186e326861a8bef1b1c2fb45f58da217d22e6c6d10b9918f6368863c8b931a342e440ab8d1a02aa339c68d0ce5171635985c48cf71acc34c45318daa14c2245c6d5091506ae36a81aa8adf1aec2b746618d7a15ba2fbc6b90add17d635b856e8a631a7c29845cd8d4214c2245c67b0915172633e848a87a319841e841ab8bea06aa2e2c5f7035502ae2e680aa80f7172403d45c18b8201ea2d3c5c500f5002e2d3800a8b5716ac00545e18fbe20aa019c03d0bc100ae01580328cb70fe432d44c78716131a391c4590e4514a61c6852891c30c8c47045bb807616ea47cc45b11f104e624b8138831f12940c7490f8332185a485c46d04b905c62808170800f0ac40034205807e0812101c03f04050e661c283988aab0fe42aa44af87ee12ba02bc03b00ad015601d8054875701041d543a980820ea2084c03d0211041e01e8106854b0ffc152406180860182089c0450225084602382109213221c42644b387fe12ca25ac3ff09690ebe1c783ae8ab710042ad407387fe01ca482c4c109d923e620880ff088d171e2e3807a8baf175c32186b08b3b1674005463b8daa18ea45bc4d30ad60b12353c6d5116d0a7e25f84bb08d612d2149c29f052602322d0c13b001616842f2465b87a2155432d86cf0d4d188646686c08be7188435685f291e7116422f873e84bf0fac1f6825e8d8b1fa436248ef8e52071c3a143e387c60fac2b148d1895a12ac46c45f180f6170436685f09197153c2af410d821a12c422748bd87fe0fec25e45c78d5a171a221c44309dd22e622f8740915b06cc11548a7838e1e8a452c2a90bc5221e22c8856905720ac44343a5871a0e9244ec2a90a0e071c11d46638822116433185748b6f0b142db821a912709fc2b1441d8ad2107426a488b8822108a443c56707d60f5a1f2c54f0b150d9e1f283e307690d961b38365011921e60e681bf0f09217e15488b090570e341c783b4902b1104360468f8d1e135a3efc40107f6159236ec41108911b1637c808c8d1f0e441df45998d9a166400545bf8d7e16fa331c6dd0841196633183d08c1b1304281853f0c06134a303c2ab06420b0a2fec2a905b5081e23282068bdf0ca416144c7898e132444145ed868e0ac41b7889d0b69178607d80f7112d17760e389168b870b142b684228b6f17bc30345b581fe0b622d8c6c70bb916a62db85e0859b0b3446845818b8601ea249c5db025509f61f085668477124c2bb4189909220b4059885511160624216847110cd0626424882d0166242c42a4139897e0f8421640b3905a212413e80b30ed621e409c40b38fee19644068189016621cc13e85a90476217a13ec0b310e609f43c58659101a0624416884907ae1fdc18f833f0b020cf43b587a910ce16d423d857b05ce14542f687de816709f432c880d031220b442483d70fee183419f857f0b020cf43b58867080616d443387a9063e1e2c40688490bfa146c288886d10e2070c2d887df05ca02ca14ac2950c0d02ce3a4845f016517f62ae856704ee0a9c03f809f114a12fc23384b4847711b411d88668b6716cc303423b8cb220343fb832504fa1e2c0c4882d10920f5c4438403047616142bd82e70a9a14543ef87a90bdb21c42d8c2b111c116a617382ff0fbe1d24158834701fe0604061845b11b509f60c4827d05fa21ca13ec18904fa117c17d8748862710142b3427d8cb220340c4882d10920f5c3fb827d09fe150c20285a90f520c8c3628867110e17b42b3833f04fe0a8c3b585b506de19242d885dd06261d240ce80c308ce049442f80ff0d1d09f6416884907ae150c13e85fc8d8b0d1c347427d8a4e15dc36285b10c92196440687f70b521ea4191882d1092)))) (q (q (ReplayFast.packedGroup 6 0x1e740df802f0c621b5c2da858d109612a44268469097100be3cb879d064e20c415d887b0c7a0afc01780c10ebd1e5e418833700db01b4493467d856220844588623113618ec46685b50bc616342c58797090f1b3c0fe800701f60ac42f185b5064e0c5c18c82350aaa19f42438687095d23d63cd8543113d22c606385150c4e0b1418f879b038e16143d18549113f003c49e48218a8a23d2406c0170d310c2615d82d106111afe20a8422869f0d3c2ccc35b03110d3e1a782f90f7a166430945a18032005c00786ac869f203440282b10b4216d42f18803069e20222d0c6330db21634254859909710fbe00c8017001e1aca118c5850a9a1ffc03680190d7d056e461858a82b31ccc17c815906b61d220acc72d04621cac19382b11162188c44d85e30e8a1d0423d88d6805f0ce42c28319026205640ad802f07de005c07742318e760cdc118401d803a0b441b5830c803b168400e481986a21fda3fdc8f90fd9093e3f4824e8f2f1e7c3d2834f0f411816190872b0b3e191c43d88b08b430b441b582bb0611145606382c2869f11a446b43158a2a0b56236857a8063162c18e826f0a5e01ec3578554803b00740ae8030849f01b449d423180da25020aec34111f900c600e82d100621fa40ae87ac8063007416880310e5a1cec0aec33d00da248a044c52f0017002c308823880630d1c158801d05a200c422b8089124601b419e874f126219b2044c3ff07f620c43ae84bb126500c600e836b05a200c4491806d067a0c22036c5850a9a003a018c8bd10710076036801d011200c43d64089922202243c68031867e03940ae8031059d02261a3859f0c8a233431d889b0f2e062200ec81d003a1d4c3c887eb0e6224941a78230803b2074036801d01120c5440c4089868e0ac4044874d0cda24b416a408983120d1c2cf8645119a18ec44d82b1103a001c2a3858b01ee03ec1fc8089049e24843fd424f868e0ac42cf86451136178c3248605050e20742bd85151042208c44f40898eae1682036c24f126e0f4c04180890f6e01b419f815d02b6035c09f4937926e1eb419f85850a8624e249bc93712231cac39687350dbe0cfc1a3859f0c8a233431d889b06460ac40a08585031214cc3d98007122202a40b381c10b4124de1a382b1042624dc19f878d0b3e24c6322889b0b6a25223cbc34706461e5c15885e3000e162c2c680f701f624c249bc3470b0a062449b889b0c8a167c2a1893d802e00643404937868e0ac42da85e3000e0b5c07b80fb03fa24dc3cf84690f4124de2cf86450c7623342c5858d1263050419187b3062e121c11a813b0bce19f42aa4911850e0c8c3d983710262191c0ad869d00c7018c12947b3850e0c8c1b883190c7a191a2cfc2870b3d093e16887b31222093c39d89210f3524be1ad82b11262001a491c92f126e1d1c3fa876905620d1c3368645113616d449149379286251449b893c92670d1c15881810cda1914324889b0b6224ca49bc937068e0ac40c0866d0c8a192444d85b1128d252623687ba928f115c23d8932928b1ee419e8926925f24bc4a1c72d067a25062c2854d127f006400b86ba925f24bc49ec7ad067a24ee2c2854d1273006400b83c6925f24bc49bc74f067a16142a689358032005c34f492f868e0ac43368645113616d44974933818604ac092805100a6206c41b8931905a0b5a497c36b06120cf42c281890a9a001c00c801701e61aac1c78452924f16142a686cd80321b32488c911124e1dbc3b987710e961e2449782f90ee924be39482b1068e19b4322889b0b6a1e042348782924f244449387a7125b11ec3d049279222249c3ee892b88f61f5a493c911124e0c543a349298b16153c27e49278f6624942cc880b0f860cd4493482d83fa20b2493c5850a8623822ccc47b0b31249640e828712421fd43b481810bda248e42e846710c9248640e845708f611b43b18287018606041bb86490b62247e09280ff10ad168615883170632163411984870b4124461098865124a238600c80170d71227e02980510562226c31d82d70f2e20b60fc8032904313fc10f81ff104120ae09385d9000d20463f082f90f5916663de82f91009093e3d9824f04261f72127c81d049e16641a782130f110d3e40887a70f220d3c3954811850e20ac39888110e8d20ae143818106ee1924302882b0fea15ec46985150fe21fcc0e1853e90570a1c0c083770c92181432288cd11360d1c35e882b10ca12e4254858d10e520ae4158007016520ae08f857b104313fc28a851f0442070c434481d90521d341918752849f093c2ccc74d0ea61da43a5828705620d1c1b886451136178c46b8766849f093c3098782849f208412787a70f220d3e15883470cda0b56322889b0bc6235c3d2424f8302030c14383770c9216c409280f301fe08c43fa885d0d7a097443742318186060414383770c9216c4092812b00a601443028231068e0d3c16a87e30fce00cc0da857b09fe086a118c0c303020a1c1bb86490b620494095805300a200ec32388890d3a207411882b3105508c63f387e301ee0a1c0618033112a1664327882b0ada108c2128491091e0e6432e81c3046214d4127482b8302227c46b87f2903b0604061828706ee19242d8812b00a6014409286450c76226c15886bd0f2e20742bd8515107e208c0194829864a0cc43c848258466) (q (ReplayFast.packedGroup 6 0x141cc8581026a0d7401842058b0a14f435485330a8a081447a46a9907a150c00c800f1019081622f85750d86222424186cb0b5223f436088cd015609f41698609038605c42698569098a130c10f85890b1a0d6c1ae85550d521ac42fd85ad040a0a2410d48a78a7a1efa3d9c40b09751e5e19c83410f5e167c3c645e98abe17a43a8473f85561452372c36306c2160236ac5330a961fc40e388b68d9b06e42694689855a0abc0e2889511611a0e0298185025519fe39d893e885f0aac1908318843f0f3c21183db085d008e10d8023043d19863d081e910c1196e2d5864f0b3f0d342cf465984da162a264c4c909dd04a601e803b0251193e19a833f0ea916ae19e833f0e990e6632c81e10b56193c15b86e507310f6e21183db084910be2178683092917061e785c10b8e19fc34384af0822240c21183db092917ae29a80048917104c09b848f079e122a241c389070a1092234c17d06960dca20ec28506920dc2055c163015604921f4c17d02d604921e7c4130906108a189c0c70c0d02ae0b580aa82c7058c0b2858c84fb0fe41fb858880db0adc0dc84c5083a1a9a00ac01500da1e22118c74b067e07662c28543027f1df409f41578a9e13da0a5c32108d104fe0078019002e1a22036c5230af611ec3c14015802a1fd403688730f860aac3a38853018e052c13f84b9063e0b0c43d8647027e202c1a682870cda1e9c1a08768827f031c155831f0586188c466884506721da4432813f10d614f418e84070976158c254854f0b11052e3e182ab0e8e214c06384b9063e0b0c43d86470296202c1a6837082971d1c42980c705560c7c161884506721da4432813f10d614f435a831c827f18ac3378623119a22fc15580c7104e102c25d84bf0952115c233885d082219a421186610b1a16241ed848f0982130c1ae865a81eb03cc09240ab86be1632036c7f5108a1d1c25c831f066a0cf419f880b0f4e1da4143818106ee19144668189063a0d34202858d095212ec432401d873a197a00ac01d01561f4c173801505da200200ac7eb0f720aac39e8321002a213c03681c711e20b02036c06d0f3a03d42cf4131801e1b32036c83100da0d043af818901df0d34336401586d61fac3dc82ab1062146429e85850312137426d834d006e04fc3ce834303de1ecc00a8019026203bc1f48156827f00dc418825703b2159c34b83e1002d03d61a68188815700741e787970296148c11880c7057622d407a81bf0912188c31586290c7619bc26f8891027e1b5417687cb0de61f3c3e387d90e7e0ce43a8827d062614cc12985eb09a6136426184c5072619741cb82ab112a02ac09a831a8bd7140c3ed892b11ad0c4e176873f114e0dec189427d8826123c21187d708ae184a09fc13f05da1cfc29e84db114e0dec13e413f8a7a16141a184dd09b6229c01b83e907c207bc2ae8567002a09dc15380ef00fe04fc0ab42318a4608c207ac8b5064e17ac17687e08157031c1558233045e08d432e8659112a16b420a813501ea02aa45ac79305da1e3a453c55f05da0fbe3ff83ee846308c419b86d58af611ec40242318b0a08c42a682ed0abd052e291814a88d3181c1a68920829711a413f8287029624b42bd414b8296229c36a88b50fd215142b384050b3122d619780c70c0e21ec323890106e51b562a28585063e0d040c486d50ea60d344908488914f06042a28585068218143ae8567080e173e007893488d3248c2e787ee83d706fc453414b829609fc14384690a96161418f84dd09b606cc244887b0c8e07ac3f4827d0b3111a63cd853d0ace136c1f0889e83d7152c2c28341031213741a681eb03b20dcc336869f0c0a1d7400b84070acd052e063814b0302248c3f787530a7a22d42bd887f0f22115c23484db037e1fb41c88489082218ac33786689247031c303832110f6191c1b88901869a02ca47ec03d0076049a45ac341049d052e0a588fd049e152c18f88b51201052e3038321029524864788372922319ec31448fd90fe1e440df890091630d4c1aa85a68f2f00743cb8523116215ea470c4c10a06134a458c47b0f791e5e17387969023151447a47fb8a8616623cbc92b04251cfe2c286b78a86157a2d0c7b70b4119f60e184d28c0b06043b1455f8fa2006400780170d6d0f3e398872f0f2e19f439f83cf0e8623bc3fd84110556064c311887b119a191c2af874509821a9a2afc3210556143c408860506e2151413f855f07ca0622408c34d0e910f3e39f84110556146429e857b0b0a115c17681890e660f3c26d834d03260e44302862b068219bc39380cd08490f3e0d981bf079e13723fdc2ed0e6519f633e82128f2f1cbc173872c8cfb11a43a0435781fe0ac4311862b113611040a885b505b61124093835906ae07fc02986118b4e194c1c3402f83fe140c26084ee803b007401787e10fea1fac398848710221e4415480c7037e0b1431184410fd21fbc2cc8407097612fc25484690ff516660078938890f0cdc127402f803a00bc243835b10e5121e40588730e8e20843d384b9066a1f0c3138623113618ec466858d090e162a25cc8450b0a0d3e2a1831d801e238211cc7030589056603d85c70c22179c11c813b063900be00e8159069e166401741ab846613240d5430980a20872017c309005e0622129c28900ca094a15fc8d710c500be158867d0f2e) (ReplayFast.packedGroup 6 0x1fd427f85010fe618bc39887ef12721fd4201809b0fda11742ba409b881611c43f483ad01360ed2317c9390fea141c3b984ff0c522244317805f0c46226c17787c7055220643f78479122518be23c896512721fd4283877300be14043f984ff0fd21be415187ef081623d430a83910ab218bc26b481988f2017c17787c7025e03cc40c82d892cb062c3f7443784b20cbc49c87f505820b2415480b101821f1c39884370a0e0bbc3b944378fde24e43fa84030ae61b0c16984d5072210da4b1c49902eb10c421680b1072205d221bc475093210da4b0c9390fea024643d86c312b215ca038c071030602440a68155090a04f24afc32f0ae61b0436588a1111a22fc1b9817b030625742d388950dfe02e24aec26d04d213b24adc2ef10321f1a2fcc2a905de1f1a027c04f0b35100e49c89210fe9096626087f30a221fbc20587e90b321fdc2b5836b02820aec49c87f50a8612742b385850686096447484030ee6141c3f580cd0bf125662c987f6817302e41614957837a22524aac2290311254e3f485989197149c46549518a0a15ca4a7c5e303fe15ac276494d82e2252e20b85768ce70aa4160409d83fa07e444b409b87361662030c47b08160ed41de802d00c2026c04e85e10ce525262b6844882e705cc2594947824e251605b80c50b39250e45b82da82b713ec27a81f70a9e056c3674941839a1e4249fc0c10302124e24982c888ef11dc109493d8b02169c2ce86ff016a0b0a49dc1b3059d24e62d787ee8227114c2268173015a044a222c4110889113e079844e81c30e8c07049378ace157413b855a926b148c16a48e1838e238233fc56d0cfd22a615488a8926711dc46b424f849e1e42498c0c70e1124be3f487fa925b1fa4493492b8d4e188a493c49d0b31240612787e9120124960f18200924714f429484da9243164c0c4490189421662100c51d040123f60e782c48c6f16d431b88f88c33033447e42a38546186247ec32f06a21c2247bc2a906a20b6247ac40b077d17e619785930bf20b0a05fc051017e04aa2f7c0c10bdd188629a8620918b03f407c8896916f0acc15a859c84f7070c306421184f60842339c40b08f612fa31bc6730c6d22d6088825c914f116c47b40d78676035c167488b88b6222a44cc0b112051b3641b86cc905b0eb442b4621898619f21a5c6210b19057e1a5815f06e5039607280d70d2d131615b84c50be90ae615c84150be9057e0af8318848f0ac41234359856203ec1ac480d8cba131444a47e5850a0d4c1b8479785a622241cb81c90b711e2e1e886a48d9b1c4c40d88d88d6b0a340c283768a8f001c3d4442187120e1421042318a8e1bca0ecc4c50d99005600a80310ee61dfc394845f03b21dbc06382ab04621dd4410876d064e166a118c2ab018e117c190859a83b3117c0ec87750f1608c411446a991320dc2118c6cb111a22fc118877510421db40ec876f064e1cfa0ecc33503b108c6189876f0f1603bc11845a380a2168a0dac1b503f2086a33fc2d7105a0b6230dc1850b4d0d661ac82d88063005401887eb0c36141c282884f10a214f400e81308c371cf430d831f0cfe1b2c44688bf0d521ee4155862705861e7406083410ebd1aa618f8335067a0cfc400879d118a1d7a33fc57908ae184c426465b8952163230dc5850bd3150c098c831026100c600a80310bd2141c28287430e8a09342a1801c8bd31cc43a4857f063e15cc365888d117e17a439682ab0c4e0b0c39580cd06821c9a2f4c335067a1ccc2d2c59f0e5515fe2c28543049b1cec007867e8063005422f80310fd216642ba86cb0d8622fc444831b0afe093428386b50fe1093618f845f049a1eb406385a5091215b40d981c70cd21fc41c884e08637150c2c2424d863e0cd419e833f0fc21e443a9828703021f92018c45f016615d4365888d117e00c4283850506360c7c39f824d114e1efc3e0801d0b41093632d833501de201c404824d003a0fba18dc585023314f4354403188be15d436182d30d96182444686c10062031c06181190cb61e5c3a74119818a030c06388cd04fa226c2c2811904a3150c2d041198b0a14cc0588545059e14f447a81b30d52167c26c838501560b842f48007125e0464102c289044102ae2a183ee8063117c2ba86cb117e22340558205063e1cfc3cb874f01de1ebc19b878d006205263df88a70d6a1682055c45f0aea1b0c44484830d9616a447e86c1119a02ac13e8609111a081418f8335067a196c24580ef0f2620340bf8031100e22dc45a858107de0f6400281490a56162440284a9080e12ea0a4c45f0aea1b2c2d488fd0d82233413e80ab02fe182445a8581111a03bc40386c31112122c18f84830c3618ec002823504a2240421284290ada052418d490187220b2c27048b7836617ae28d84dc8063117c2ba86cb0b5205fc36086c31112122c24188fd119a02ac13e82d30c12186c0e185b9116a0e4c1cb85810bd600c20bfc05302fe04aa45ac35d0502162c139821a8063070c466827d0c7605c426982530061203622f85750d96223407786c10d86222424584830b5223f446680ab04fa0b4c30d863b0a6609340e1880c840b117c2ba86c31112120c36585a911fa1b0446680ab04fa0b4c30d863b0b0a14cc29e86a9040a122c2a288f503860cac406c5b902e2134c1298393072e00c62b585690986))) (q (ReplayFast.packedGroup 6 0xffc1e9840101061f4441c856304fe0a743cd893f06fe121c424848d093220c413d85770d821b2c361889b0b52182444481b501160e2439d846b106a1c8c06682f70f6d0e260da880f0e0a0fcc2d180c311a205fc21182718b3a1b941c4408b86fe1264418827b07a60ffc1fd893f090e203c38283f3097a022c0bb873b017e030c13887e884f7115c22f827a844b0ac448c40838ffe020c39d82250a2620e21fec2c9091a0c7c2c2422587fa0ffc22b845d0449144e1fd804d0802158c14e879b01061cec27f83ff07a615dc36586c3117e222449f848706fe123424c883101860b843db81bf0b850dfe1fd83ff0b0a0dfc25d408389fe20e404584570aee1b2c45f83fb009a10042b1829d0f360f4c17087b70c4e254a026c53d0a26020c02685450f36211441e88390a66155c39d83fb07fe11f42be84b68aaf13fc306883108be20642ab460d87f60ffc24c8471096d155e28888408a27020c422804d0a7a144c41e85070a660fec200856504fe0a743cd81c30c1a21040b882d30d8615dc2ab88388c1b20f4283867f03ee20e407a855787f60ffc22b8557093212da289c04d0a8a08544ac427b8e76022e0cc88bc8107046402685330a8a1e6c041850f01160b9c42085710f6e238434a88bf0c4e1fd2045c50f10821e6c3e887e90562022c3db83271281022e3cd808b050e0be43ff408b8fa209ec3cd40838f36070c10a85330116020c1fd84010aca09fc15382ed0fa2144c30688408a270ff420084f4844f071c10e404d8a8a0132112c44d106901363be804d044e08943ef443f85520d4416b404d8f36144c4208119009a23143e887ff0fd20d1c15883230a66212421f87b705fa256c422443f89820ff41ff81cd0ce6188c314889b119a1a9c44886cf05b2134c27280f30b22115421f8834918b1fa402687ff0646144c420853312be0b8c3db82ab05e20b0442288c50c51257e0e682e30f6d256e28087e90ffe0c8c15883471092164c2b986c10d961b0c31d888d05a60c5c1b8824302e1239e0c085ec809b144c420853307f6100447384ff0fd2130417a87b705560734193804d09a52566045808307f6100415385648a27144c33f494b856a03dc16d455788ae155a4a0c1c7009a238249fc195093e12ea497c8df0a7d24b62ed81248ad715ac16b49278a9a006248cc35b05ad032606486fe922702441624911818e108a480c0c50f2d234605b86be918b22440b841cb83961bfa44fc9190d9501861828060838b22242e141098b8e175408441b7838a06dc44a48198982252c33e45f18be2061a2ecc5d905b113be28184c103fe177448884ee82af07dc0ab421f8906087a33fc3fd080213e21ccc385073117061fb85c0843f0fdc10f409d807e02721c4c3890cfd203601e88c48eef0fdc46846e7865e24fa018c215006117be3738776836311bc0d840618a4601822e7c2ab0bdd06ae15b81aa8aaf173c2ab465f8a7a197a072c0e701c91fee3cd889e863b211418e43ab80920eaa3fac9390fe91f8e19a892284730aa4063823905b51d761a383728df314f400146f78a42136a36ac339094a161227bc20909ed199e08884548c5f1cf423987408c2710c421680d9071917e63a0884d08b6215a2e7c3d307f60ff401683b48a5314f429484e08b7b118c467402d805a0e922ccc0cd01821cf2243c75d0b9d0d2e114835106950d3e422834e886f0cac18c40eb802e003c0754403855208ea14ac0cd0e45026e2388612812315ac048857680af015c3f740718986203202bc29500ae1f8415080570fc20a5421b87f3098201c4180873080e3015c3f0807112721fd4201857708ae117c3f584990136121c4a08962886f24bc3f485130ace101c2cc440380ae1f8414a87e9080501c614a80570fc21fa4038840389fe0a843fd88ae80e3015c3f086cb117e24e43fa80710e620304201845f0fd6126404d848712820b2220bc475119d100e0608403039a1e44496805710421f82201c6c305a6222436588bf05920b1418f809b0ad615b43f584d3084614cc333429592721fd43b98507038e01c439880c1052a15dc36586c3117e222416982c9058a0c7c199809b0ada1e443f586d50cce108a14ac9390fea1dcc28381c700e21cc43f781410576115c22f845d0fd61fb424c809b12c610c421684c107461fcc07580ad04b903d610d82950aed01c603887ee81370c7c19989010f21024620b84d280e3015c3f087e9124e243a02bc9390fea256449c87f500e21fac04887f30a02033419786f70fc615cc365888d117e16a416482c3038e06f40e782a9055e1dcc3e3859d0b7a026c1778731030204ac1bb809500ad026e49c87f508be0bbc398409180e21fac066832f12721fd404d87730a0e071c04882c8813701c43f580cd065e24e43fa809b0e62060422f84030b3609642ba82a906e61b2c3e383450b52083407a82de8137017c28b80710fd6033419787ef08fa100c2fc89390fea166c22c87ed075a1a42038c7ef0136071c3b980710fe607343c885170a81096632488c90ae901c604d81c70ee6073c0de8259065e24e43fa86f70fc61f9c28084030ae61b0436588a1111a22fc2d48509086e256c39880c103020b0c1bb82af0dfe25742ce85e50b7a01c402b893d02d2048a21bc5730d962234197895f06e1026e21b8961086e21ec36182591272) (q (ReplayFast.packedGroup 6 0x1b0444d83510e2620dc08a82a90da210fc40785750d9622341b883730b3609a404b8161019a17c2081c0cf072e183c06788fc81af0fe41fb858e81730d4436086cb1136223445f843f06e219cc0fb827f1159016602c80b90f7a038c0ab8433086102e617987d700b220143c1835102ae02e446b8863114a18c431a887b0b66035c3d088c50ec60cbc45488d310c1035e14381bf0a7e218429e800281730164402878305e61f5c1a888650172164c43b88bd10c5016602c81570425016608a883710361c4c17987d70f062014432884d0046218c0ab830b0f7a152c43087790d26215c484805901b6035c3b1405982ae0bcc3eb8783100a219442b82110f420cf4208881b0e260ad40fe81f900b2035e2e884ad0ad501663d0891d100a164c3c182f30fae15cc3658609111a1b0431d889b0d860d44389883702ae1d8c3f782b1000e0d2c2fa80f30206040425584c302b20a340688375044205dc0d9812f01ae016400d42118b2615cc36182d30d96182444686c10882226c1a8871310360a1c0e186210aa60dd410883df04421d8c0bb81fd0096034406d812f0eee1202349c80510ca164c2b986c1119a226c1a8850c8a97213443288050f06132c0d68857121208a436586c3111a222445187a10cc20cf42a584e10d260e4444c430b85e60aec18548a3900a21942c988408047164c1a8850512a21b04365816b0c12008a43bc95111462292286c25d075a143235fc411082a041a2e5c0bd0d7d113e0ff850509e2172c1d3844e909307fc482479783fe08923c5c1c912c11436079850c83db076c0f686a08a1b0b740fb8928835b0eb428681ad0bd5198e3c5853a8bab14642e145d1900a0d4443285930aea1b2c44685d10aa61e8441b881b0e2620f43de833d0d82226c36185d50f2e258c15887ee8bab0d442c985750d9622342e880b1019602ec04e82b48ba30a340c183748ad7164c1a54553850e0cc41b8452b819a223a01fc03d007e0b7227ac31f109216aa240c0f310ed055e2408156888723143d042b5927608420abc2f30fae11bc42b82b502ad0f7e1c9866307be1362108c5930aea1b044668351042216320abc7d70f0620141a888650b26115c2ba86c102d6218c466889b0fde08940ab858a8423164c2ba86c305a61b2c30486c1119a226c1a882d70ad6086c04884d5051a0a142c5852b07261dda0d6c4fb09ea06b410842b58f0620141a888650b26115c2ba86c102d61444431416b9142226c0ff850512be022c2b584428047228444d835103fe178c4af808b129e0acc15a816b0aa6041c2e885d5004616724b1c2d705b2040404e4961872e13524afc8cd0b19256e19e869292b30d441a687c68047171c146802285e70bcc4334941839a0b22179c2ef05e524fe495880692330e8429083ba881b149c206441d85562462179c2f30839103620683bc883b0b9420e48bd8b2615cc3728778883b21943de88050b26107405c8573110f13fc37c8778883b2194402841d10c6213445e82290362221a45ec7bd0173201443285930f061c4c40d8837022a1b04365863b111a22fc05c88bc907b223445f80b8906b1b2c2b9441d900a21943c18713103620dc08a87ef083a0b943de441d8b26254436086cb0c76223445f841d01730cbc41e8835055e02e241ec7e510720dcc41e8376912f0c9444b4931850e1e42495c3a10a360ed2001c51b0005249e1988844896712cc1fd492386e60dc404b82830be1205640a8574848b091426949199256064a462c3410a8a1614252c4a50f6d22f620e87ee8127024c2f8441d85560c841fd841d02be17c41a6809706e1016e021805a8bd714f42f5489789421eb243fc32d10930a1c1b84845850e0dda420c59f0fdd20f614688b0907305ec0c185a6906b06dc0644831869a1fba407c3210fdd1ffe008800d003518461fa86108193032416047df90fe1eb4191878c8ccf1f7c35644b391e2064a088c53d0cc902be19782c880e7044405780730ccd11460888451015d0a7e14f84b28fd3003c00b80190d31083e10784fa80b7016c04647e38c760c5a250c4a1065e10aa3efc321078d12863f083290ea910ce25087b681d703ac21947d1801e005c00c86aa8f6f005c007801900351e6e00781ee8efb0f5c39dc01700320e32382c0170032003c35046e58742197a34ac467093221d233fc0450092114a338c84d093e1d7a30ac80505da1f5a306c87903d61db224dc49b08c9013602687e28c0701344934529809a14a2075c04d01d5170e026892285470134151400f809a003a00bc04d002d0066026801886cb01341b2429f809a0a7a149c04d052508fe026823e8b7f013430a408d809a0232228c07308a1168e2b883fe806b10b401a84308afb0c7c33845138932144c216446588ca21d22abc49d0639144e1cd831c8803128c250848687f70d341fd43ff86421fd21fdc32106e50fce32983a887a703fc49843898342225a064c0c905910dfe301821c84f7049c2ed85dc810705dc00a404d810601341fd84010a4615720dac9450b01020e041804d07f610042ae4083908a020c41c83fb009a10042b1827f09fe0f4c42485930ae61b2c446895307f60ffc1e9834d06ea0dc40bb83250976127c243405580aa16fc2d3408b83fe0b72041c04d07f610043ff80830efa0a842b140838ffe13fc422804d07f6) (ReplayFast.packedGroup 6 0x54e41e883480d3124403481528053032401482c285ab22dc16c420b8302030c09241bd8d821b2c44d888d117e23dc1b9888f037a19ca0c2c1850415024e22f8574807700ec04940a382fa028a15fc2a90a290ad624f8082856711fc109428584ee0a9a13cc5af006109a618f881d04c3121c12fc49d0bbd088e45287031151087e19e85450b0a086624e824c8407127c316416582ca17c20efc17d0c35074644681d0834b0c5c0d28202805300a437f41d1917e1ad428a8689091106f60b080dc836f0d542f841af8aae12e20cfc53d0816146c49b412188fa017c05b41098aae12da05bc5270d2101ce2088459084500c61b5841900620dac20c813b0f7a01cc17e878280e70dac20c813b0f7a02e44188073063e0cf43d08287016e219445c85930d5215d205bc36b01721d0420c813b0f7a20c4039833d0f420a1c18f833f12721d8c302836f0c8a226c17387d7000e239c35e80f3016e215a051c1850b0101ce1b58073083200c2039c0730212070c051410986d6106409d87bd00e606cc17387d7106202e43a087a1118a15143b18605033e161449c84a705620c941f6836f04c2191411687e280e70dac20c8072807b00f40844051818a0142039c0b9036e06f40188073056a0bf43c180c303020b9c3eb81210f420cc4143836f0c9216c449a85f9123d04863c1818102820cf40cf85d510c21fbc19282b10242038415f419f84fe15142c2811d894e034612f83ed07c609e40d74073806206f415a82fd0f0606f43b1833f0062206c41b81b7033e0a1c17387d70baa1fbc430832305620384431850f11ae115c090818502fa01cc068811d000e18c416a863d1112215c18b84110c6e08d410f40d188ae20ac07f80d0824317b4068c46d10ad02de4858862814717544304073818a02dc0908117013a0b7446f8218806306f40db80b910ca164c45c82290d962234018833f00e61d8a018c865036e02e445c82290d9622342c9803100e703bc3f7403190ca06dc05c88b904521b0c44486c1119a226c2c98713037a00c403987d706a2028c0c2817d01a2162c2c685c104e6154416b856d043d034606280b7022e0b6416e82b30b1609cc3ac40a38fae0d4411486cb111a164c1b983230fdd01ce1718865017222e411486cb111a228c3c1403190ca06dc05c88b904521b0c44486cb0b52223436088cd1136164c38981bd0f4200c43eb83510fde0d6400382250b161634139830d03ba01cc0c281170b8101ce43288b90e260b3c058812b01a21702018c7ef069a06f43f782e30f061d8c43281b7017222e411486cb111a164c039837502ee1294018407390ca22e411486c1119a164c2c5854f0b1a0b8c3c186c311121b2c2d4871304fe0a34142807301620fa42e040738f421514171878310ca22e4167891d12b619840f3877900362404051807310ae104425684c50eb101ce039845107660ec42b041cb8cb218720dec13b0f7906de05c874083530d34398413b827620120abc1bd11090146028812a8277213405fc15701721d04134831f027623143b186050fde0c4c1a682ab0c46220431d8649062e0c641b78133026a077c1338741062618ac0a880c70e26206c41b828d0b4e06dc29182d50bf2215c09280bf082220340d4841c82770aec3d0813b0685071614381bf04460dba09dc31f0e82031c0a081cb0fde1464189834d0556188c31588810c7605443378649062e0c6411781d10e2620dc17888d30f06115c143868306de05f42d685c70d0a179c09d81c5084504ee2098415027509a605c874102ae203c13487a1118a151430285850fde1edc189834d0556188c440863b0c920c5c1b7822d04fe097a134c5d50e82072c3028269056b0d3449c4269901e031c43081cd05922204324836f050e077e0ef8782839705043f7834d05561d0440780c710c2073416486230c760c6418b822f03be1e0c0e589350bf1077e29282f103a31f5c1e982d510ad072e40780c7039a0b2444086490c5619bc0a88713106e0a1c341836f02fa148c2d682d50d0a215c208888b038b0f6c2428494833f110c3b1415f8a2a072c244415990f607120abc8650172164c3a0884d117215d436588bf06261fba06ec0270da2029406e40b98172219a070c92f0bc503761b883730d9e025c1348388817301640ac8059060e0bcc3eb880502ae0164432859308f2017c3f783210a4e02e42b9815f10c2140443180dd0ec603840cf829b03a2006c21988ba83a30744104822a81c311e407040dd88f203720cfc86105760d443898837042a1e840e686730c46220444d8649087e0dc41b981f704fe09a4145817b0456169c0fa85fb033e080a0afc05f08f20e8448c815f0cbe218a0afc4e3075610cc232415b8a861eda0abc059060e01640ac884d10ca201417987d70b26055c1a880590552017c3f783210a4e02e42b982291212056c3b180cd0c320b0c07986231136233421f858b09ca0ad20adc865109a201417987d700b2164c3f7832100be149c05c822908b215cc1a8815f10c21404431882d02b5057e40287ef10ca1f5c0af87a103be17aa0afc5930642050415483510e2620dc08a815f0ce60c2e0d985ea856b0974431421186e60584491415782ae0c1c02c415f8c46220431d864902be248a0abc86500b2055c0acc2fb0f79055e4028593109a115c17987d70aea))))) (q (q (q (ReplayFast.packedGroup 6 0xd4400f886b0302030c02887c3004a0aa41ff867311ca188c13f88a1033a1e9c2a285670ac6149c288854f0f120bcc4374051803e06040aa803108160d440d7831f067a1fd43d382b100a203e41a780fd06de191446685910a9e157429385110f121af4437405188ae119c1d880ff10b900f60aa8853003e0dac038814d00a21f0c05f83ff0816009424488810c9200f43b4849f02ba12fc3d380cb82ee04241b7403d803e055442980510f860dac05f83ff0816009424488810c9218a4448862b0522054431188a1018e053403882d110d6210c0c0836f04fe032c42e81c110de130408086e7024606743d385450ace13fc293895d09aa1e2420f828d007a053a0cec40b02130d3c07e4101898209fc02581010f4e15142b3856309fe149c2a784ed042e1e22080c1c501fa1e2429985270d1d032e00f845b019501460aa885300a21da419f81af006101460aa886502aa214c00f814100e204541b5840b00a2116c0804051803e05544298071029a102c0a0886b022a0dac028810190ba07042ab84bf033a020404f834f0ab6158a07cc40b01f103f613f82870ace149c3c440f989520422038c15510a621ac421871f003e115c432840b08ce2174208814d00a21f0c01280c707fe1224311862b110218ec22081510cde1924488866907b612341cb80cb0ed205743d380fd02ee1ecc254844701f21fd4155841d0632121403840fd892604941b780fd0201032e208801f091218ac3378669072e244406383db02a20554421871f0416123c07c80710195040604a81c5050616ea028c155035e0c7c19e833f0fea1e9c3b4805105c61e22028c01f01860604208815510861c7c413828706de19143238649111213142d8842507b6122c105868300a203e4406839900e208bc29a85510b9900963e1886b004a0734080878883bb077418641c1875a22d4288820f076a0ef435c839f0059069601a842d07361df20aac4770b5e055202ec40b00ba06720cfc2b7104905d60ad858482ab09e44264147867a097c098414581d2036400d411181fe226c2208110825b03043844111929216d2080c7a70177149c474407b8a420f1200fc07b0e8e007c1b580b9093211d4467812d01350196285866509b6083c01bc0370719007e080830b00f60404429801f0f860dac3a380b90a7a06bc1ff872110861c7c05d86230c562334148866f08fa146c20585eb09b6159c2ae839104ee095c2a785bf0f4e185c25e848d093e12a43b480cd084e10a420885890b2211841b6835506a619e40aa80650b59040603d810110de0dac3a380b908fa102c2888111069e1572088c7210ab216fc2ab84be820301ec435801f0f860dac3a380b909c6130408081110fba0ffc0a2805f0a4e102c47a88e907221e9c0e686730c52224426b8533126d05161b5847d017104ce2a28202822301ec3a3886b05de040603d8747003e1f0c1b580b910a61e240e3850309820ffc05d86230c5218ec44888e109aa0e4c455807b0ed2007c3e1836b0e8e02e44218827035e040412087f5069a0aac18c8317026e14b4331410186d60d0a065c41d0fe902ee0c987f4813b23c4339407b86d601ec15980b880f7007c04e872900f614942bd409d8e5a01ec3a0857b09fe234c13c873d0932168c3e68743042a23bc260817480f709e4317401f86d60aec00f809d10a61d1c07182fb00f6233c05c409d85fe1cf43a082ff08e612641668585049a0f9c216407b88ea0162034c0e901b21aea033c3911205007e0a6803104f21f0c3a381af063e0cfc19e87690fea067c43788ed05ca0b2c3ee8111056209e43d3828710de210c413871f10d6019c31f86410c7618f4319801f0522191436b8007044a091c1b7817b030620e42e3807b0ba61a1c35786bf0bee130c2aa8591013a04d405d810100d20c1c24784ae813b1afc04e810701960e5c21e842480cf09e43d3886b03860ac41438843104e1c7c0188317063208bc1198235026a04cc09b81a50ad2019c0c188390286051c0a288d9112a0e5429b8237084d019e3d381c3050e085442188270e3e0dac1b786450c8e226c483869d044a14442058067011e094c2998567050a1572033c09d00ce23620d2c2b1063204cc13c886b03860a1c42188270e3e00c40e0836f030606920e0c2b10e8e191444d86a7000e1044079885d08d609720cfc2790e8e00c447682e50fba06bc3fa82b109c60cf43d3833f0ed20c7c42188270e3e0a1c2f186bd0c6218d431e85b3062e0c641178233026a20e444a81c10a7e067c43541a5862e0c641178233046a04d409b81450b02167446c83950a6e165a0afc2b1113618ec4668225062e162c139852f034a15542ff86b0829b0d343fa403d82ce02a401e413d86aa0cbc05e80c30302057c2f288b100ca05340aa848f02790ece171895887631764105438b919a162a1c4c05b076d0e1617d87aa86b312843a7434b864a0b6439882fb0ee5069615881a50449019e033849101960552183c17b107219dc18388d908261722183c34b0b5a1a2c18388d8869712ac23083ce860f12bc1c9859482cb0dcc1b8809702c9037615e80dc85b30dac16c4029870a00a20e2c32d03890bf6281881880e30e2c03842f38a062122178c0410c21017602e840c85b3050444b406186060182086c46b02190b0e24c8432817b02f4157c2af0585) (q (ReplayFast.packedGroup 6 0x164c1b5853d081622ac28d85c30aba159c3ad86e3020a17ac12b82770d821b2c3a682a7119a2234422808f02aa1f940db404f8076009401e804f01fa148445588fb0e99013e01e803b003e033c01d803d00a202bc027405186a2013e03888ab05de1d2a014c0cd0052013a01dc0250da60932012c0230e7a0094028875e804b008c39e8025007a00ec1a5877f00b61e7402e84ff0a810176417870b003e164c2b986c10d96233444680bc80b7213c3bf801f10261c2c417859300b61ee40e6805d0d9615cc27f82ef021a02743e9405d911a22fc1b8837301920a0c41c405b85f61dfa01dc01f0046213c409870b105e009401e85930a0e02fc2b987b90d9622342a981470f39008e01d80230eca1d0c028c8ab0079008e01d80bb0fb2009401e80230f46016c02887bf065e03e202dc83b103e1c5c3a180510f7e0cbc00f8593107a1b6c29588810c920552028c33d04be1fa2011c03b01761f6441d881f0e2e1d0c00f8025007a164c19880230f7e06f42958573110213fc324810c804700ec3a1802305f61e12011c03b01761f6441d881f0e2e007c01285930046154c43486450c92226c46688c90aea115c22c850d10b100ee05d8025007a014401d805b00ba0c7c06580fd05f604041908109093e093a084c05d007a016c05d802500a200ec06580fd05f610ac080c74f02661e32065c24106461dcc17d87de80bb016c01280bb0076014400f803d00ba033c00f85930d821b2c466888d019503f63b681330e95017602d805d004a02ec028801f007a02bc067c8ab020902be00f85930d82226c466803f01ae007c2c986c10d962334446810880b7009405d803b0696017401280bb0076014400f803d0b2602bc06785730aea13fc280845708b2016c205805f11d20ef43d283ad0f3d016e3c3805b0f01033e36086cb1136233444680ce815f009405d803b00a2007c01e859301fa040423e840b0a4e017c1de82fb021a191c324887b119215d422c814d039a02ba0a6c7c1075a1eea086c40b08fa0432091c4590fd9040600f85930a0215cc365888d06e20dcc13f817708fa102c293810081fb007c2c9847d081603f427f85010f0e016c3c084590aea1b2c446810d86e20dcc13f81770203178430b405b881611f41d6810d077a04fc02d85430ab2157207ec01f0b2615cc36086cb119a22341b98177030d03e6066888f0c46220444d88cd0c92033e00f859301ae00fc05ec37106e6060c0bd81ca80bb009405d803b00a200f43b8805d00e322ac3a8405d80e20e1201dc01f0b26141c2b986c1119a162c00f85930a0e15cc36088cd0b1a12a42a7803d0d96223430480bd00a2033c02e801f0b26035c28381c3050e086c1ba822103fa058c01d40cf803e164c28385730d9622343a8849f02ba1e3c2cf87c6817b00f4028801f0b26141c2b986c1119a162c2a7801f0b26141c2b986c10d9622342a988cd0b1a12a402ec47d081612f40bb837504fe048a028c01f007a164c36f87390e5e02f40288727093e0574395805d0e5a0cb40e686730c46220444d864904221b4202ec33f0afd014601e8729003e164c1b5814100ba1b2c06780510e59033e1b5801f0b261ca40a0805d0d860b4c365888d0d8218ec10f873110521cac158815f062e130428083710486091202ec5730aea140422b88f300ba1d1205ec01f007a164c28385730d962234080872d043e169439840bb807a03e405d8025017a0bbc3c240bd803e164c06786cb111a02f43b282e5093e1efc0ae887f0f45033e2ba895108b221a40d88858817b20ec40f8717003e164c41e82e50f7d02ee07c801f004a00f42c980fd0d821b2c466888d117e053c0ce81a9017a0cb420588ab0e9602ec3a640bd829a007c2c9837106e6025c05e81cd05060b2416080cf055a058c17785ee83530cbc05781cd029906761b5819d115612820cec01f0b2621fc0a640af819a02ba0a7c14f05ca0bbc3b741878cb612f20a7c6cb111a007c2c9814f05ca1d3c24f815d0f1a167c3d64155803e164c1b882870299054e3a6859f0ea5053e365888d0d82233400f85930aa60b9416c814d881611f400f859306e20dcc13f8177097a12a42c7854f024720442b140fd8ae615d4280850708b20bbc3c381b10f0103e600f8025007a164c36f87390e8603e439680fd0d821b2c466888d00a21c9c24f815d0e560cb4084c92302c60dca028c03d0b320142080c88d0e721cd436f801f0b2620f443f872702661caa07ec5730aea13fc280850711e61d14188872881f3007c2c9821f0e621cac07e85730d9622342cf80f881fb141c07cc2e30e51032e2c5837106e609b404b8163051e17cc0c340bf803e164c2838152816f004400686ba804b00944ac4071803e164c066847d00e21b2c2b985750a02141c22c87db0ee21f5402f83ad016d01c6205832f0f961bcc3e7801f0b2622fc41e82c90ee2073429388e90f1d00961a6803d035200943f887ad00ae22ac3a9405d875a086402e4051803e164c197840b0e721cd436f88bf107a0b2439481cd0a4e23a4395403d86d602e4018873c804b0b94398401f82aa21940aa801f08e2144a00fc155003e1b4c18e401f82aa214c00f803d0fba0d44018840b00a21da424f815d0f4e01c43e1802507fe0f4c339885d1102119c32480cb097d01c619f81ae80a305543ee80310816) (ReplayFast.packedGroup 6 0x52c258823f0a3606ba0a5c0bf1012218c04d81990273102c25e41018272214404d810110c504e605f8809013601cc090c30510dd01ce01187c108720eac0908787036a02fc404809b10c618ac3378073091a243a090c8630242026a073c1b10f4902fe3f9887100461f04190809b022a218c00f8593009e11d424c8705086204e405881770295026e01181a101ce214404d8809017e0c3a04dc17b01360df40c0409b90c6039c04d885082f7218c073849910a1039e073874500461f040bd8183035105ee0bd80e70e8a005440481a110de117c01187c1018e21a441087a5039a245c24487db063e0ba42c287870a66141c48941579112056421480710b96073c0ab417b90c61d1407380230f82127c3b385cf0fe5039e0d0886f0e8a117c43d86c30aee13fc43180151012039c43485070f0e0a84205817a81cf218c073837b035d06de28385770d961b0c45f815912261224246857c836b189c3f941b190c60cdc12f8704817f06c436588bf017e1fca0d8c1a110de06242c981a110de06c42ba40bf80461f043a288630b9e064c3b381b30266080405f41b188ae218c38e849902da10b20d7c53d115d05ee0bd856683531cfc3f941a18b5e218a0c1c18310c5061e0c7870482bf0d6c0af417d866e14a205fc7a5039a21a2011c187101205f40c388090fe6218c05f8851002a0684011887083431fcc43180bf10e2061c4048851002a013c0c1c31f01cd040624c847510e902fe0c38809017e1f6c24c834705620684071874503061b0444d85b50202216a0c1c499030e20240c48183045106860c38809017e1f6c1a382b10b7a216c20b87450b6a117444d86c112a906762058471125505e61c382f10ca207f44a1412581f605e40924187866a061a073c53d01ce16120c3c86301ce06062c2817b8a861c12073c49d0e09036e48082210436014c0fc8270817f0b844048863017e068400a885101b200544288471119d02fe40480bf10a200540d040bf85c62024173886f01ce038c3a280db0ece0604438859310c61e1c0c380bf033a192446481a902f615e20d4c4ff078902fe0c088710b2621a428385730d96223449380bf0f49061e4388593030e07b43d28869124e141c32540e781ce0686172874481cf0b9c437880910e2164c43185bd10b611740d086cb111a06743b380e705c61e943c3859f0fe50686173886f045220220cec2e710de164c07787f281cf0cec0c382ce81b7039c06d8851002a1d120c3c1e703ae1a82080c1010e3a05b20c1c71d08ba216c0b6810082fb007c43840bf907e208c38d849902661d9c47f87c1017e06220bdc45d10c61a5442d4173892e03aa05ac0b5055d00fe22c803e82170aac35340a78216114a052c703111d002e0868027062e0c642c5852f0346029c0054089821a009c1ad8007044a0c5c2c580a5034202220b6c3a307361cea096c0ff0259058e1eb8019001e005c1c6842c82ab009c15e893c829f0c7c16082ab0fc1053607f84110d82110422488f90d9616a444d82db0b6a07e40ff81fd02da0bc41c38053128e19420a3c51b0b8504f628385768277238c163403b8e8200ec126412b88ae033c1d6825d02e6113201dc03b08e20a6424c803a82530aac0e683270581045e09d8188821b0d7418b826f0b15042630185848203118c21640fd893210b207cc8070f26070c3ba40d78d42140434c40cf8e1a2192065c1c70441032615883470b6902f6496888e8177073c4ab40a3918e15da04ec2a905561f1a04bc4c709da14bc2e24015802a02ca041c1dd059d01c62098422805320cc014405d818e0afc22d80ff125900fe40a84448053205c38788d8802b017400f859308be15d436188890d9622fc44686c1119a18ec0188015007e00a4041834d062611a406b837106e6162c37787b10202025c1368071033e06d2041c7530f5a04cc24487910366073410087f0805300fc00a8215003e164c22f85750d962234077802901061eb201fc015003e164c22f85750d82226c1d9809d007e0b8c379409d80ba007c2c9845f0aea1b2c4468015013a0ecc1b880310d82233410a8373012e05f405d828301ae1b0c444863b1136028c3268071022e02f41e183cd092a108205ec0c5128a0b540cf82e30f8d02ee06b85ab015e1bac0e540af8266098204ec01500ba007c2c9845f0aea1b2c446818107660dca041c01f0b26117c2ba86c31112030c24186cb0b520604094805d111a0dcc28488bf0d82233413e813c8053017400f859308be15d436188890d9616a445f888d0302030c1b98377025204ac1aa8353012a0a3c30e861f00521ed2038c5c10b19005602e801f0b26117c2ba86cb117e22340188419002a0904038808302020c4c09987528107017400f859308be15d436188890d9616a44468181018603bc1b9812909061eb43f381d10ee5005600f8593022a0274041874b0ee6127c1a6844b0029020e00f859301060d342cf8373056a1d32041c7530f22127c0418844813b007c2c9818101de0ddc498877280e3007c2c98115067a01c41a680ef06e605dc00a849f093a121a02ec03100ba023e192831f105201c612f895280bb00c4134803100b7127c18f85850a8620441918952809f013c012803d02820dac29e840b0a36159c2e184dd04ae0b2c1a14051869a1d4a027c04f042a00ec00f8025007a))) (q (ReplayFast.packedGroup 6 0x31c430871310361854181815505521e0c311889b088224d442b85f9082203fc2da8103047209ec36e836303fe014c0bc4181909a058440283050e82031c43083030f0618540aa89350c5619bc3a0884d0e2620dc42b85f908220d5c445848d049d05ee05880cd0ec605b60c787b682c31edc2a4839d0a3e136a0aac80505f20c0c30a87bd0bba1e0a02ac1ff05520b6c45281690a7e089c135809500a9052e0ff84c10552031c11c891709de16dc07f80fb0c4618a41d488a10b66195c4ae822700a616b2006c00d02d900de006803680cb00340324139801a184a097c00d054504ae006838c8243003447540fd801a0a4a072c00d047d023600682a4810b0034046406f88be15da030c3a90991016e193805b0516061202dc2ab064e15d436588bf058206ec446859b08d205541a4828306e10126006802b0d760dac1ea80b900b6012434b8667009d0126006836b00561aec05c83d5071a016c34b8025009e132c08c831f09c216140f4849f103900ae00683d5022a012418e80110d1a00ac11440498ae204aa015c00d06d6005434b802b0b261b2c024800d111a00541ea80e50d3e03bc4a9405b88ea0b0c0b1402b8d5a045400886b3002a1a5c0158667078e0aac02d859a80930b0c363402b801a02c406084010d8d006e03e80850089004e1ad82b1071e226c4668225000e178c2da81f701e601bc35584550a9e12a42c84011801a1aec1c6845708be006c07e8696801b0044006801300360484024806100260044006802b0d6604ae00f868c824300ac39040238256008a032c0650045041e27b8022820306b401140f18dca008a073c20f00450376271893681af199401140c99266008a05fc65f004502de4168022803b007401140a1862a008a04dc8d70045024e12e8022811f08240114089875a008a043c55900450216106802280fb145c01140738a22008a037c4fd0045011e27c8022808b13ec011404389c60eaa01cc50b004500ae009800d002200ac00d849d07ad00ae0068011002601bc34f802b00e61c942c986fd0e2a208437680450de200e41998047111e21ec361807d0aee13fc02186f90e3101f601587250b261bf438a8013001a004422b867f121e1cda023c00d0022004c037869f10421bb43788333007201cc34b804701e2223c45f86cb0aee116422f8711011e1b82022c3350089011e4108049008e004c006801109fe0214026807c810b13fc009800d00861c6429e81af09ba0a840f7404389fe011c0218013001a132c28381f501ce1ba203ec4fb01ad01be009800d0022006c24f806f008b01142c2406f80260034008802b06721acc02dc5930d1901162a183d6807302c4043808500fa010c02280cd018219543708475121900ae03980bf00b61bc42ba86cb117e004c0068011078e01bc34b80390dfa00ac34f83290a5500e6009800d00220f1c03980bf00b61bc42ba86cb117e2234360889b0e021c1c01c8667068e064c30380dd0da205841b9402b80b61bc4015809300260044006806f0d2e0f1c03980bf00b61bc42ba86cb117e1b04466863b11360aa43808039057e166c16086e106021ba431380890d19024e009800d00220f1c19381330d0101be009800d00220f1c03980bf00b61bc42ba86cb117e01bc34f8093013602c4447831f064e02843404093801a00440098073017e15d4360889b005611d423180b701261c4204dc02b001a004400983c700de235434f409381fe001c346406f80e602fc02d86f10aea1b2c45f888d055200ac0218013001a011400885cf06521b842cd8475016204bc0bb81990eba1aca02dc02b017e01cc043808500fa010c009800d008a004402d865500de15d4365888d01261b8423a80e3025e05dc0c8869f078e0d1c1928372812701cc05f806f0aea1b0444d80930e2201f4043808501921b12037c0930e2201cc009800d00221bf403786c111360bdc05b80ff02020622049c07d010e021402d86550056118c33f405b80b61c4403786c1119a026c0398013001a00441e388dd095201240228454811f010c022846b1219016e20c802b0026003400880930d6602cc027808f00b61a7a049c09305ee1b82049c07300260034008809301fe1b0444d80b30203001c1e340f581ea025410e40e7854208aa05fc06f03121b04466889b08ae01cc009800d002219fc38883c711ba10f4003406f80260034008806f0035028625185850a9a0f5a04dc01300220034346407380260034008801b0dea021c0428047008a0b7c1eb836906f2127418d404f802a013a037c049008615cc2ba84ff08ae1a42015c0130ffd008e05f880901ce008c3e0802b00de214406687670162026c05f8187101100ae04d80bf10120484015885b00de01cc428406f8136218c05f88090332126430b402b8136218c23580230f82040443481cd017e20240cc802b027221c4431809b017e20240cc80230f821c7425484b1047e0e04175831f05921f6c3f9862306b623342c8854f0c2e102c2c18562805721c404d886308d610e412080bf1012066438e814b095212c411f8107081e12fc24e849f014200ac0374107868a008c3e0810110d2073405f88090136045438e8365011a1f6c04e87f304ca245c19386230e1218ec4668319062e16440548167046a15542eb81068203040442d8863013602fc404846b0e3a) (q (ReplayFast.packedGroup 6 0x11419487e6808b000c05e805d01e6024c4194035800601f4011884308ae00341808044801b115c39c845f08ba20bc4198499011216f42298035001a02b40738642808b1ff4423811501e20092018c0890089008e00180310e72008c3fe8015019220ba011c2ed0f9e00c439c80230ef6000c1fb83f5019220bc06380a11066116c22280010cea133445f85dd1075016623d8000806315c4182800a804715c4181800b8ffa007c42340038006210c1fb83f9108e007c3fe82ed0fce1f3c1ad85910db618e445283030ef5000e01184c1107614f4005877b0a0a00c43fe87e700b215dc00080030e7201bc22e882f0d2a20ca02cc6cb117e189c3cc8001066e05f405781b3022d002e01184c1001620ea011c0591076140401188a10d8215cc03d80390ff901ee02c883b0a02008c45086c10d3622fc2bb800100f61e640ab8133105e1d6c22f80cd0e720c04175877b0bba1f3a03dc05910761404011869b117e04a43f3405980b21dec005c00100f61ce428e847d0016211c05383010ff9029e417804f065e22ac3ad407b8002045415d80a700f60e8423884970859029e28e882f002a1ff415081ae80f70e840ce84710086126c07540598576141401188a10d8215dc22b80590e7201bc22e8001105e20cc1d08465093605ca02cc53d000714142bb80310ffa0164001882e80e30d6c3f3405988ae116400088330332102c28d88af097a12c40724031806200e62c98846806325441fc86c107ee23342c4884680470fd41fc84ea801b0224089400b8742017c03d81d503ca0354090400180160004402801f10cd0006005886500020be43de400b81521294054800d100a008c00087bd00621e8400582e10fad00c619a8545053a0472005c00b0f06219c01c850503fe00c42bb80590d8100e6433800b0ec602a42468023109a00043de800d100a00e43bc807110ae1c8c06182f70e8100e601c804c80e310e43c182d10ec612344268713103620dc08080a710c21de422b846f038615dc3a086c10d961b0c061889b0b52182444482d30846139c0bf812511a201c431080db07260a0436640a9801a201400087bd066a05d2018c00d100a008c42680311171029e05b80730305016644d81808063000417b87bc804700043de800d100a0cd43db82c306350036018802300b20b0c006843480b300043de87a1067a051416181088063213400a8030807b02240534031807a02ca011c00b0f060dac2b8802310c2219c2c98059006221343f7859f0c9223241618465019e221c2bc40478a7a035a011c00b0f06141c43385930ae61b2c4468840801700043de82fb0e8200043de82e30fae008c42b8571019e002c402886701fe164c1a882290d82226c088838b05ba0e9c2a781f709d201f4023402380021ef417187d70e82002c4028215021e1d8c011831f0fde2494081408384b219b2011c741021e1d8c00588050c0a00043de8015109a02a40a282e30fae15c4167808303c61e844308331031215c42c9835106e6192446482290ae61404011410f80021ef400588050e82005442680a9028a081a054c00b100a1d0400a884d00021ef40e980a9067e22ca054c0010f7a1d0417187d70fde1d8c00087bd124a21840058805042a0c94054410390c202a6433859301de1914324815f119214042b9400b80020bd43de40018206043c00581610f42000405488050fae1d040c482c30f6e1fbc2a186d5064e0d6c3b1812d034e215a054c7a1100a02a417487828153219410a817b10f61b0c0aa80a881e30b0c0d2400180162014175800081531e0c2bb850501e21de2000c1610f42002c0bc87830fae05ec00581790f06056c08188650c46226c00588050fde091c0b087a1064e18a426f85b30c760aa40df8713103620dc4338225000e0d6c0fc8317063208d405481670f6e0f6436a8763026e220c0f088d90d46094c00082890a72141c1104181844a1fba0bdc6270fdd05e6180880482c3002c402810f02af0b0c410411785560ca416040b988ae08ea005c80f0206043c05c886710ca055411486cb117e1b04466863b0b260904389881b0fde0aac0c9834d0016181a05cc86502aa1e841b58713103620dc43380b90e82164c08b41558586115c0d2411780b61fba087c11702ae040c4328155021d056636588bf0d860ff40ac41558f062134063815502c21b2c45f817882c3213403781610ef1055e0818865021e21340ab82e90fad055e0ad82a1018e117c0ab806f09fe159c20287b682af0a84389881b106e1b0436586c3117e222448b888f03660c7c2948861039a1e844108545091a096c0ab8429045a130c26888cb0a61043e3a0810f06021e0a0b6c3331281043e081886502aa08543a0884d0e2620dc433816110c21de40bd857708ae242408782eb0fae1fbc0c0816d02f1043e10a874102c21de40bd85771212213422c845702aa21844338713106e1d8c06681790c4618a444887ef03021f5c0878453016e2454260841b02150606311889b000e0604079809283070d9c25341818c5222442d98623113624541cb805482f71d040aa884d0d9622fc0bd817989e60b120b6c0b102d9058636987b682ab06cc0e381bf10c205f43d0410388ee040c1b58116820711dc433880502c221840aa833702061e820aac16110c20604081c1cd109a058440283050e82) (ReplayFast.packedGroup 6 0x3d61f981128137141411d400b815a002a045c0ad09b205c41c8800b80e6002a041c337004d01de07787b88073092c124817080670cac21b819f00ed00be02e88010672020a013c811004e0c7c045402780ba1e7404d802f004e1e4c22f872b01aa115c056811101e100be01c878f013600bc3c68027022e22743b6860b102200a2017c05d01ea009c3c980370f4600e43c7879d005e03dc07f803281ef009c3c98335006e1e8c04d808b01ee1db4283806f0d82226c09283eb0ff504960138793066a00e43c78547049d03de01382f50f2500be0138793005e0bd43b6408b806a1fea017c09b00721e3c282806f0d96182436088a10882226c361845f0f2a1bac48082f3005e03fc47c808b0b0e1ea207ac0270f260bdc3954033805a1e7a017c50703fe0bcc017894b0752194407b859d116e09d40dc82db01ea00ca06bc2c301ae02c2088c0a10ff5009e0478134802b005401240218042009c10e40a38a0a028c087c505118100e601b809b026a00e4170878d05d61cac06382e90eda043c3d181eb036d043e09a8039021e026a01cc79300720aec3ef805d02221e7201cc039026900c603e803080731e3417280388223013c3d440bb81760492087c45f05d61caa04dc7a7013604443d382ed0f1e043c08bc0370f45043e3d3811106061db417c878d038e045c375810f026b01743ce41178e561e9c18281118f26007c3d4410d8f120434174880a81bf149c06f410d803e21ca075c64b06e5037e02f80b702c1036e155834d003e164c36086cb0c762334446858d021a051a059c6cb117e2234360863b0b260fec05981430c0d034e02b87f081670d34217405780ae1d4a042c0eb01b60212047c015083204440594031811e00c2058c01d009302b40784007808e1c9c07f81050d82226c0038752808f02c43a7804705f61d2a023c1170eaa0414365888d0d820d442c980b10e9e05ac02384f501a6054c08a891b03d2079c0128049004604d2069c35109ea0b3a023c11501be038c069869f004a076c023411781620bdc3a740b181621d2c08a8301020a1b2c44686c1119a18ec15482bb0dc61d542c9835106b21d4c086814711b902c60588419022a045c0b28037004a1d520b2c1050d9622fc01b88210eca1d340948752822f028424340b18ebe00dc08286cb117e1d942ee80b10046045a07dc3350fc1018612a8104806703fc07d81130066194c03040f7916e0b5416b80f703f216720a5c1c90611024e0568093016e03c209bc527015a0efa09ac2c3117502d619082ab0d821b2c31d888d117e0c5c1b883730326181c05a82670346052c013889482630734201405b80b62002077c05b10020cd4041c5e902c9016e02d836b01ce062202dc05b10a901de09a813702a9016e00f8037004a213c2c9870b10261fac09885e90b0a020c3af8341067e1e743dc81cd00b612cc22b80a700ed020e00f85930fd60d3401b8025026203bc041864508ae029c466865b01e5059601a813082c302b41de415f814204c204dc0590135056e15080298a4e00a2088c0370049039e050804481af02b402a402d815a01cc05e808900aa002c07883bd06ce00b202ac0e701ae044201bc189006e1b4c022400380060152087c003021d016e001805a8013000c00441558006220a0a5c00303bd051e0018164828b000c46c413380060f42002c003000904b60018580824b000c32e41138006169a019c003006500de01b8146815f031c44f806e809b01fc057829f020500de2f5804d006e085419b86d3007d040605380f0817f0b041648075855601d201bc6d3006d02361bd8566806f14f42f58017003204fc01b86f6809b146c026407986fa03c203bc17701e101d63f580cd0ea501c606d84b501e5019625a8102808b0fbc00b8019001e012201fc0190f3500e639580150f25003604680f28017022405e83b4800700fc01c87fd0016000c3da88ff0f32211c02e800c807f028402240398016000c089403581421612014c0ad0acd0036417804f06461f9a005c3cb07920f0403c807700ea00343fe800b007202fc3da803500e2106400a803f0e7200a4044803d108e009426581010232019205fc84700e200343fe800b00720f2c1e483c100f201dc03a8419002a009401f87390bd602fc01481db007a00da08ec3bd07760f84007403f87ee0fd401f4117858610c2005c00b001b0034089c7b5066a0114050831a8223021407280870ac9025e05b80d501e100260048096821f140c0a5403d88de00f2084c2c30ce1000625e8000820712ec00040f3896e0002078c4bf000103ae0cb800081cf066c00040db8316000206bc18d000103560cc8000819f118c00040c988d6000205ec467000102de23e8000815f102400040ad88160002054c4b10001029e20380008143127400040938322000203dc49f0001008e23a8000803b11c4000400d80e6000c0118843000201c401a877b008a12742a186d5003a2084487875b1076183439c800d019a141c0ac806e80e320bc02ec00108e203c201ac003006a011400ec5490039011600c8017001e190a01ac0010046210c4238035008a1ff42c982290d82233413e4045908e0fdc180873905d21f3c02282a908ce11c4419882f00e218da022c3010e7200d4001807d0f9e011420582a10bc212fa022c177032a1d6c06080f1105e)))) (q (q (ReplayFast.packedGroup 6 0x2044299801b027e070c170809104a200ac11d404f8a86003c00c80170046004408c88110a66253417e81cd027e0bd42d040238a860064007801702560e3c08c88110a66008c2f4804f08ae11643e88625001602b406f83b70d6e130409f804b0cfa070c0ff837e809f150c02782f70b41013e2a18019001e005c095838f0232204429981cd129a02b403980b70769008e161802302c500ae057802a8087123409a815f00860c7414a85a0808702843e8403d82221f0a00fc01f101500c6018803980ba1dfa018c419063e00c4027818880630cd43ba4003839a132c0c48419002a00e40668333007a115c22c80ad1006010c3ba80030a4e017c01882a9077e140426083910275010e2658419002a00f422c8803019a02b422b8141039a141c0b686230c5216cc448808b0a66010c48a84c10836042c02b404380e602242b383bd04fe031201ec0cd007a04f443e816c807b132c20c8015019a1dd402f816d0c5621ec33786c30aee140401880b7026e019c401403188de017c2938089023a00c201cc00700f6024a015c32d0666009e01780078ea600dc3b281110ed2041436588bf000e0dac0134007800e05dc021810901621d7a003c75502221da43b58593000e01843aa80a30055001e3aa80370eca1dac01581110ed2164c01e86c305a6001c280803900a203aa01ec111020a1da2015c811008600ac2d581090b0900ae3a781110ed21d5408287570dc61d4c01e8188800f1dac08887690eaa001c3a781050eae1b8c2c9802b0ea500f62c9802b81660d3405a40078eaa04443b481050d822334003802b0e960b8c03e87510ed60d442c983e5020d00ae0348012800f004c3aa8007007a1d2a003c2e30ea2010c3af802b00861d7c0888769080210c43b58007019e1d82034c755007b1d4c051803d069a1daa01ec28702221da408286cb111a24841b8402b81c60364074802b00d100c603e805f006200f4090406d8a6e0552021c043011e1d52021c0370ea61d941b581110ed2041436588bf004f04d405281290e9e193c2c28543090d002626086c305a61e2c44486c111421b24262806d03b20adc0fd81b9082616e41ee81ab001214ec09986a48027054c0c480e700260bdc01d4013808600dc0b080ef0312054c08880e7004e0c744a987e90032003c00b845f0a0e15dc360801305c2157a021c81100f20584077808f0312054c07c8775008a010c06840f9804e032e17a813e818b012c0654095812a20442b340bb872e03142dc40278176009a068c0d1004d03d60ab8026807f090401f40f1848203e2072c15d004d029641080268147090440e409581fa009a03bc8e9004d01c612081f080a70904153404784c6009a021c29b004d01060298204804b173c43e806e80071f2417787748003000400180250082047c1a887e08083164c3f040258fee000e00082b10042178c31a867b021e0004010811f0982000c260804280430d1c11e40038b260082000c00105ee03c2000c001004a0bcc34d863900050096000814880071f143cb87ac8003009400189210001000e15480f1022a141416882f30d3618e4118800280030004010c037100d000602180f101aa00840648041015a0002020c50503fe01c431a867b09e2010431986d901e2035401084a901521644072834506c20d8c023838080e303c406a82a9004203240ff82d104620b6c2f18169068a0d84023838101ca0a5c0548124808f008421c81ff0a0a0c7c19b8027037e217c3118629114216cc278821b043a025407a402581e200840648505023600942b986c11142233422784a90b12010e01b886c800707fc17981c70d3622fc31c860900061772012c505022e0bca010c189004200940ff8593023610fa012c0f1004a200c04b82c300f6212c3b080cd0fda1e5c19480a4804b02b407880b70552010c0ff8505004a011c31a86c90bfa15dc21d84590ade2004260893e808f19ec01b82f3100d009605680f1016e141406a809700021234161807b0952011c14a87eb0f2e0d6c0894021831207fc01284c105e6028c34d8639044a03c4010812300ed00960788037022a1efc010802505ee201a010c0ad016e0b0c03880b080070084001411f823614144a781179142045a08dc5051136045a078c037007607fc28281430c021b04037811f08ba052c179869b0c72017407788130f7203c42fe811b09dd052e02e884e8287228417981ff1136043c33582250fe1047e282857681e3052c4a580410752194445b859d05b606e408f821c8177153419b829d01a2208203cc33d004d01662b4841b082a104c05d813a80771d2401d873302ca05ac07880ad00b201e2078c74900761ccc0b281670e5a05ac39882ab063e20840138747006e1d0c0e681430e52141c313823b0c4618a422b8891015a03c402a84c1122a042c20d805d0e790156056807300a9050e3a4803b0e6605940b3872d1042009c01b8743039a1d1c39881290c4618a4466889100761ccc15080ad0a4e00a42b285330a9e05c402a82e90206050c397416b82ca15fa0b3c3350afd0596050824c81b7150c02240b3803e02cc19080da82c30b0c0a9c8ff004d04960568124828f02843f4412781fe116c093414389520d6c2c84097815a025a09ac0a100f6121a092c0850001045e36085728227230c2c8411180b2084a07bc29d004d) (q (ReplayFast.packedGroup 5 0x17400840198312002c00a800f0f5d00460c4800b0982044400f805b002a1f843d787750556003c0e38017013602fc31186291122004200bc07b01c9003e00181cd005a00ea005c807002a213a002c11100160d3c00284ff015a159c18e837b0069002e01b800b000a003c05081470a0e04fa007c00509fe003c08c8585015a0232007c00b000a13fc28380ad027e150c04680348017001400e800b000a13fc06b400b800a13fc011815b0a8604642f48019001e005c095838f1022002c00d80ad01be1f4435b83b90076012c01282f50d5900960e682a9018e0b142ed81268047001400ec5010232056a004c06f0d860b4c44484c105fa02ec00482b900d90046085841b09a900160888011069e0c7405080970222028401b886b006a0cd401e87f5055602940e686d5000e0c7c1ec871f104e062401d80c1058e188c31586290c7605443378891003a017442980230176122c019800506b60d741af87dd025a05fc086402381420294088803710d6073415582c70c52224400e862307b21c7c413845700b2040408584c100a90076261853509a500460c48011004608540128027005200dc2c2833506720dec1be85a10f7e1d3c3d886ef0f5a0f6405381010056070c081856308ae00ec254854f0aee1b0436586c3119a182444482d30b220104310835d06be0514017801d0f7100be061848a8053009c03d80a10586006400780170b420cd401b82f700e203b41674027814a028400985a0804b008c10a801102220aec01280a5006e03d404180f700f6028402180390fd200640078017038e07cc1d2838f005a011c01d806b01320324040807f071100960088025063e0ccc09a8584804b008c0df8011004a00a40168027007500b622f806f018e0562014c36b005e00dc069402785d600a406a80490142254a012c023037e0aec10a82ab0476115c012803b01aa00b402480a1007e17ac3f440258556008c0df836b015e0094013402d89960aec011818902220354175804901420b0c021855f06b6088c016404988ae0122012c011004a00e42c2837d009100e6161815e8057028404b4029813a08ea011c01100460cd401a80ca80470044011815b0edd008e01180a1006e004436a8007006a0c7c052815b0ee621e415580b90142040406a803b004a00e2011c13f054200a4008c5431022046400c800f002e008c01d8011009e014435b8057027e0bd412881cd055200aa02bc0230076150c0078019002e004402780510d6e04642bb83af0706204429e85330386024401585a100ae17a40a6802d0fa1015e00c800f0586007409c402b805604c2028c543001e006400b838f0232) (ReplayFast.packedGroup 3 0x404079803b02de000c03980948013001401b8189002a1ebc0738585063e01140538111003e002c00080090eea01f403b8567001e0734001827f025e00ec063814f0c5618a433784df0022229c4018089017a02a422640118722133c03183f08013001401b8189002a1ebc0738585063e002c088801f0a0e04f40e3801902b208ec00b8074800300dc02e8011002602b40c48111000a007c00580ef002a1fe437d80ab01ce03742c2852701f6193c01880f1001200ec17287c900020084158854f11260382004c50108be01bc4a686c10d8614d4444802f001100460568189000a011407385430b0a037418f84ff0a4e))) (q (ReplayFast.packedGroup 2 0x1c06180050fc2004c053800100e615742b38087001202f4005805300fe027c032400b800a200c0c48111003e117c053800b020612a417187c900420ac431b400b82ee0b8c3e480ff00420ac446d4009814e00340804003800a016c0028189008a029c073803700160004088801f002a1ebc004845708be) (q (ReplayFast.packedGroup 1 0x402280a7000601cc2b340038312001401b804501ce000c0778015000e00ec00980a700020bec004808700e61572004c085009a014a003c585067e) (ReplayFast.packedGroup 0 0x189000a036c02e8189000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1856964 : (runProg 6 (evenMask 217) (s1856964,get4 s1856964 0) p1856964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h48 h58 h59 h92 h100 h120 h122 h125 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1856964 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4070,(R u1 Z3 1),(R u1 Z3 1)⟩,Z938,(R u101 (R u71 Z2000 71) 101),Z3508⟩,⟨(R u71 Z321 71),Z1183,(R u100 Z2269 100),Z3743⟩,⟨Z509,(R u92 Z1437 92),Z2649,Z3913⟩,⟨Z770,(R Z1656 u128 128),(R u126 (R u125 Z3194 125) 126),Z3991⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4092,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z996 u28 28),(R Z2138 u58 58),Z3548⟩,⟨Z386,(R u120 Z1226 120),(R u126 Z2372 126),Z3803⟩,⟨Z557,Z1501,(R u100 Z2689 100),Z3934⟩,⟨(R u1 Z814 1),(R u100 Z1752 100),Z3321,(R Z4010 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4123,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1076,Z2185,Z3595⟩,⟨Z452,(R (R Z1310 u28 28) u58 58),(R u57 Z2490 57),Z3858⟩,⟨Z652,(R u126 Z1546 126),(R u120 Z2792 120),(R Z3953 u48 48)⟩,⟨Z876,(R u37 Z1873 37),Z3382,Z4029⟩⟩,⟨⟨⟨Z188,(R Z4147 u48 48),Z188,Z188⟩,Z1127,(R (R Z2248 u36 36) u48 48),Z3668⟩,⟨Z481,(R u92 Z1421 92),(R (R Z2592 u113 113) u122 122),Z3896⟩,⟨(R u7 Z710 7),Z1571,(R u120 Z2908 120),Z3972⟩,⟨Z904,(R u101 Z1932 101),Z3439,(R Z4050 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4074,(R u1 Z15 1),(R u1 Z15 1)⟩,Z947,Z2052,Z3515⟩,⟨(R u71 Z331 71),Z1194,(R u37 Z2294 37),Z3756⟩,⟨Z519,(R u92 Z1441 92),(R (R Z2673 u36 36) u56 56),Z3920⟩,⟨Z788,(R u37 (R u1 Z1677 1) 37),(R (R Z3232 u59 59) u61 61),Z3996⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4098,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u92 Z1007 92),(R Z2143 u58 58),Z3568⟩,⟨(R u1 Z398 1),(R u57 Z1239 57),Z2382,Z3821⟩,⟨(R Z571 u28 28),Z1506,(R u100 Z2693 100),Z3940⟩,⟨(R u1 Z830 1),(R Z1787 u36 36),Z3326,(R Z4016 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4131 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1087,(R Z2194 u59 59),Z3616⟩,⟨Z457,(R (R Z1314 u28 28) u58 58),(R u57 Z2503 57),Z3862⟩,⟨Z661,Z1555,(R u126 Z2796 126),(R Z3959 u127 127)⟩,⟨Z880,(R u37 Z1879 37),Z3388,Z4035⟩⟩,⟨⟨⟨Z267,Z4153,Z267,Z267⟩,(R u7 Z1135 7),Z2255,Z3710⟩,⟨Z486,(R u92 Z1425 92),Z2613,Z3900⟩,⟨(R u7 Z722 7),(R (R Z1603 u93 93) u127 127),(R u57 Z2926 57),Z3977⟩,⟨Z908,(R u101 Z1938 101),Z3452,(R Z4055 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4083,(R u65 Z25 65),(R u65 Z25 65)⟩,Z964,(R u57 Z2067 57),Z3524⟩,⟨(R u7 Z337 7),Z1209,Z2347,Z3778⟩,⟨Z535,Z1450,(R u120 (R u100 Z2679 100) 120),Z3924⟩,⟨Z797,Z1712,(R (R Z3237 u59 59) u61 61),(R Z4001 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4115,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1027,(R (R Z2166 u105 105) u122 122),Z3574⟩,⟨Z440,(R u57 Z1248 57),Z2415,Z3825⟩,⟨Z599,Z1514,(R Z2722 u61 61),(R Z3944 u93 93)⟩,⟨(R u65 Z849 65),(R u100 Z1849 100),Z3333,Z4020⟩⟩,⟨⟨⟨Z155,Z4135,Z155,Z155⟩,Z1101,(R (R Z2219 u105 105) u123 123),Z3644⟩,⟨Z467,Z1341,Z2560,Z3875⟩,⟨Z676,Z1560,Z2821,Z3963⟩,⟨Z891,(R u37 (R Z1888 u5 5) 37),Z3424,Z4040⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4161 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1146 7),(R u100 Z2260 100),Z3716⟩,⟨Z491,(R u92 Z1429 92),(R Z2619 u59 59),Z3904⟩,⟨(R u71 Z746 71),(R Z1628 u28 28),Z3052,Z3982⟩,⟨Z913,Z1957,Z3469,(R Z4059 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4088,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z991 u28 28),Z2117,Z3531⟩,⟨(R u71 Z364 71),Z1219,(R u126 Z2367 126),Z3789⟩,⟨Z548,(R Z1470 u61 61),(R u120 Z2684 120),Z3928⟩,⟨Z803,(R Z1735 u36 36),Z3317,Z4006⟩⟩,⟨⟨⟨Z88,(R Z4119 u48 48),Z88,Z88⟩,(R Z1046 u5 5),Z2170,Z3579⟩,⟨Z446,(R u57 Z1254 57),(R Z2484 u128 128),Z3837⟩,⟨(R Z620 u5 5),(R u126 Z1542 126),(R (R Z2774 u56 56) u62 62),Z3949⟩,⟨Z868,(R u100 Z1867 100),Z3341,Z4025⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4141,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1116,Z2226,Z3661⟩,⟨Z476,(R (R Z1364 u28 28) u59 59),(R Z2567 u58 58),Z3883⟩,⟨Z701,Z1565,(R u120 Z2839 120),Z3967⟩,⟨Z897,Z1905,Z3432,Z4044⟩⟩,⟨⟨(R u7 Z316 7),(R u71 Z1171 71),(R u100 Z2264 100),Z3732⟩,⟨Z497,(R u92 Z1433 92),(R Z2643 u113 113),(R Z3908 u93 93)⟩,⟨Z759,(R u92 Z1633 92),(R (R Z3078 u28 28) u58 58),Z3986⟩,⟨Z919,(R u37 (R u7 Z1974 7) 37),Z3500,Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4071,(R u1 Z5 1),(R u1 Z5 1)⟩,Z940,(R u100 Z2048 100),Z3509⟩,⟨(R u71 Z322 71),Z1184,(R u37 Z2278 37),Z3746⟩,⟨Z512,(R u92 Z1438 92),Z2651,Z3914⟩,⟨Z772,Z1659,(R u126 Z3204 126),(R Z3992 u48 48)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4093,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u92 Z998 92),(R Z2140 u58 58),Z3563⟩,⟨Z387,(R u120 Z1227 120),(R u126 Z2374 126),Z3810⟩,⟨(R Z567 u28 28),Z1502,(R u120 (R u100 Z2690 100) 120),(R Z3937 u127 127)⟩,⟨(R u1 Z817 1),(R u100 Z1753 100),Z3322,Z4011⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4126,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1077,Z2188,Z3613⟩,⟨Z453,(R (R Z1311 u28 28) u58 58),(R u57 Z2493 57),Z3859⟩,⟨Z653,(R Z1547 u93 93),(R u126 (R u120 Z2793 120) 126),Z3954⟩,⟨Z877,(R u37 Z1874 37),Z3384,Z4031⟩⟩,⟨⟨⟨Z247,(R Z4148 u48 48),Z247,Z247⟩,Z1128,Z2250,Z3670⟩,⟨Z482,(R u92 Z1422 92),Z2594,Z3897⟩,⟨(R u7 Z713 7),Z1572,(R (R u120 Z2909 120) u128 128),(R Z3973 u48 48)⟩,⟨Z905,(R u101 Z1933 101),Z3443,(R Z4051 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4076,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z950,(R u120 (R u100 Z2054 100) 120),Z3517⟩,⟨(R u71 Z332 71),Z1196,(R Z2299 u61 61),Z3757⟩,⟨Z523,(R u92 Z1442 92),(R u120 Z2674 120),Z3921⟩,⟨Z791,(R u37 (R u1 Z1678 1) 37),(R (R Z3233 u59 59) u61 61),(R Z3998 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4101 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1019,Z2161,Z3569⟩,⟨Z410,(R u57 Z1242 57),Z2394,Z3822⟩,⟨(R Z572 u28 28),Z1508,(R u37 Z2703 37),Z3941⟩,⟨Z833,(R Z1788 u36 36),Z3327,Z4017⟩⟩,⟨⟨⟨Z141,Z4132,Z141,Z141⟩,Z1091,Z2214,Z3619⟩,⟨Z458,(R u92 Z1325 92),Z2541,Z3864⟩,⟨Z662,Z1556,(R u126 Z2797 126),Z3960⟩,⟨Z881,(R u37 Z1880 37),Z3390,Z4036⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4155,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1137 7),Z2256,Z3712⟩,⟨Z487,(R u92 Z1426 92),(R Z2615 u59 59),Z3901⟩,⟨(R u7 Z723 7),Z1606,(R u57 Z2927 57),(R Z3979 u127 127)⟩,⟨Z909,(R u101 Z1939 101),Z3454,(R Z4056 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4085,(R u65 Z26 65),(R u65 Z26 65)⟩,Z969,(R u57 Z2070 57),Z3527⟩,⟨(R u7 Z339 7),(R u120 Z1212 120),(R (R Z2350 u48 48) u62 62),Z3780⟩,⟨Z540,Z1455,(R u120 Z2680 120),(R Z3925 u48 48)⟩,⟨Z799,Z1729,Z3271,Z4002⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4116,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1028,(R (R Z2167 u105 105) u122 122),Z3575⟩,⟨Z441,(R u57 Z1250 57),(R (R Z2432 u109 109) u127 127),Z3830⟩,⟨Z602,Z1517,Z2753,Z3945⟩,⟨Z864,(R u100 Z1852 100),Z3335,Z4021⟩⟩,⟨⟨⟨Z158,Z4137,Z158,Z158⟩,Z1102,(R (R Z2220 u105 105) u123 123),Z3645⟩,⟨Z469,Z1355,(R Z2563 u58 58),Z3880⟩,⟨Z677,Z1562,Z2824,(R Z3964 u93 93)⟩,⟨Z892,(R u101 Z1889 101),Z3425,Z4041⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4166 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1148 7),Z2261,Z3722⟩,⟨Z493,(R u92 Z1430 92),Z2639,Z3905⟩,⟨(R u71 Z749 71),(R Z1629 u28 28),(R (R (R Z3074 u28 28) u58 58) u59 59),(R Z3983 u93 93)⟩,⟨Z914,Z1958,Z3472,(R Z4060 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4089 u48 48),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z992 u28 28),Z2119,Z3534⟩,⟨(R u71 Z365 71),(R u120 Z1221 120),Z2368,Z3792⟩,⟨Z550,(R Z1472 u61 61),(R u120 (R u100 Z2685 100) 120),Z3929⟩,⟨Z804,(R u100 Z1749 100),Z3318,Z4007⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4120,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1049 u5 5),Z2174,Z3589⟩,⟨Z447,Z1288,(R Z2485 u128 128),Z3839⟩,⟨(R Z621 u5 5),Z1543,(R (R Z2777 u56 56) u62 62),Z3950⟩,⟨Z869,(R u100 Z1868 100),Z3351,Z4026⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4142,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1124,Z2227,Z3663⟩,⟨Z478,(R (R Z1365 u28 28) u59 59),(R (R Z2588 u113 113) u122 122),Z3886⟩,⟨Z702,Z1566,(R (R Z2858 u117 117) u127 127),Z3969⟩,⟨Z899,(R u37 Z1910 37),Z3433,Z4045⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1174 71),(R u100 Z2266 100),Z3733⟩,⟨Z499,(R u92 Z1434 92),(R (R Z2644 u113 113) u123 123),Z3909⟩,⟨Z761,(R u92 Z1643 92),(R (R (R Z3099 u122 122) u123 123) u128 128),Z3988⟩,⟨Z921,(R u101 (R u71 Z1988 71) 101),Z3501,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4072 u48 48),(R u1 Z6 1),(R u1 Z6 1)⟩,Z943,(R u120 (R u100 Z2049 100) 120),Z3510⟩,⟨(R u71 Z327 71),Z1187,(R u37 Z2285 37),Z3749⟩,⟨Z514,(R u92 Z1439 92),Z2656,Z3918⟩,⟨Z775,(R u37 (R u1 Z1666 1) 37),(R (R u126 (R Z3210 u122 122) 126) u128 128),Z3993⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4094,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u92 Z1001 92),(R Z2141 u58 58),Z3564⟩,⟨(R u1 Z389 1),(R u120 Z1228 120),(R u126 Z2375 126),Z3816⟩,⟨(R Z569 u28 28),Z1503,(R u120 Z2691 120),(R Z3938 u127 127)⟩,⟨(R u1 Z823 1),Z1763,Z3324,Z4012⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4127,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1080,(R Z2191 u59 59),Z3614⟩,⟨Z455,(R (R Z1312 u28 28) u58 58),(R u57 Z2497 57),Z3860⟩,⟨Z654,Z1553,(R u126 (R u120 Z2794 120) 126),Z3955⟩,⟨Z878,(R u37 Z1875 37),Z3385,(R Z4033 u127 127)⟩⟩,⟨⟨⟨Z261,(R Z4150 u48 48),Z261,Z261⟩,Z1129,(R u100 Z2251 100),Z3699⟩,⟨Z483,(R u92 Z1423 92),Z2601,Z3898⟩,⟨(R u7 Z714 7),Z1584,(R (R u120 Z2910 120) u128 128),Z3974⟩,⟨Z906,(R u101 Z1936 101),Z3445,(R Z4052 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4078 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,Z952,(R u120 (R u100 Z2056 100) 120),Z3519⟩,⟨(R u71 (R Z333 u69 69) 71),Z1199,Z2329,Z3763⟩,⟨Z526,(R u92 Z1445 92),(R u100 Z2676 100),Z3922⟩,⟨Z794,(R u101 (R u65 Z1692 65) 101),(R (R Z3234 u59 59) u61 61),Z3999⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4102 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1023,(R (R Z2164 u105 105) u122 122),Z3570⟩,⟨(R u65 Z415 65),(R u57 Z1244 57),Z2401,Z3823⟩,⟨(R u92 Z584 92),Z1511,(R u37 Z2710 37),Z3942⟩,⟨(R u65 Z840 65),(R u100 Z1799 100),Z3328,(R Z4018 u93 93)⟩⟩,⟨⟨⟨Z152,(R Z4133 u48 48),Z152,Z152⟩,Z1097,(R (R Z2217 u105 105) u123 123),Z3620⟩,⟨Z459,(R u92 Z1326 92),Z2544,Z3866⟩,⟨Z673,Z1557,(R u126 Z2799 126),Z3961⟩,⟨Z882,(R u37 Z1882 37),Z3408,Z4037⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4157 u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1139 7),(R u100 Z2257 100),Z3713⟩,⟨Z488,(R u92 Z1427 92),(R Z2616 u59 59),Z3902⟩,⟨(R u7 Z725 7),Z1616,(R u57 Z2928 57),Z3980⟩,⟨Z910,(R u101 Z1940 101),Z3456,(R Z4057 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4086,(R u65 Z31 65),(R u65 Z31 65)⟩,Z970,(R u57 Z2074 57),Z3528⟩,⟨(R u7 Z340 7),(R u120 Z1215 120),(R (R Z2353 u48 48) u62 62),Z3783⟩,⟨Z546,Z1461,(R u100 Z2681 100),(R Z3926 u48 48)⟩,⟨Z800,Z1730,(R (R (R Z3288 u48 48) u56 56) u62 62),Z4003⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4117,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1032,(R (R Z2168 u105 105) u122 122),Z3577⟩,⟨Z443,(R u57 Z1251 57),(R (R Z2434 u109 109) u127 127),Z3833⟩,⟨Z605,(R u126 Z1539 126),Z2760,Z3946⟩,⟨Z865,(R u100 Z1865 100),Z3337,Z4023⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4139 u127 127),(R Z163 u36 36),(R Z163 u36 36)⟩,Z1109,(R (R Z2222 u105 105) u123 123),Z3647⟩,⟨Z470,Z1358,(R Z2565 u58 58),Z3881⟩,⟨Z678,Z1563,(R Z2829 u56 56),Z3965⟩,⟨Z894,(R u101 Z1890 101),Z3427,Z4042⟩⟩,⟨⟨(R u7 Z306 7),(R u7 Z1149 7),Z2262,Z3724⟩,⟨Z494,(R u92 Z1431 92),(R (R Z2641 u113 113) u123 123),Z3906⟩,⟨Z754,(R Z1631 u28 28),(R (R (R Z3075 u28 28) u58 58) u59 59),Z3984⟩,⟨Z915,(R u37 (R u7 Z1971 7) 37),Z3477,(R Z4062 u93 93)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4090 u48 48),Z35,Z35⟩,(R Z994 u28 28),Z2126,Z3545⟩,⟨(R u71 Z366 71),(R u120 Z1223 120),(R u126 Z2369 126),Z3793⟩,⟨Z551,(R Z1473 u61 61),(R u120 Z2686 120),Z3930⟩,⟨Z805,(R u100 Z1750 100),Z3319,Z4008⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4121,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1050,Z2177,Z3591⟩,⟨Z450,Z1305,(R Z2486 u128 128),Z3841⟩,⟨(R Z625 u5 5),(R u126 Z1544 126),(R u126 (R u120 Z2790 120) 126),Z3951⟩,⟨Z873,(R u100 Z1869 100),Z3352,(R Z4027 u48 48)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4144,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1125,Z2233,Z3665⟩,⟨Z479,(R (R Z1366 u28 28) u59 59),(R (R Z2589 u113 113) u122 122),Z3887⟩,⟨Z704,Z1568,(R (R u120 Z2906 120) u128 128),Z3970⟩,⟨Z901,(R u37 Z1911 37),Z3434,Z4047⟩⟩,⟨⟨(R u71 Z319 71),Z1177,(R u100 Z2267 100),Z3739⟩,⟨Z500,(R u92 Z1435 92),(R (R Z2646 u113 113) u123 123),Z3910⟩,⟨Z764,(R u92 Z1644 92),(R u126 (R u125 Z3192 125) 126),Z3989⟩,⟨Z922,(R u101 (R u71 Z1997 71) 101),Z3503,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4073,(R u1 Z7 1),(R u1 Z7 1)⟩,Z944,(R u120 Z2051 120),Z3512⟩,⟨(R u71 Z328 71),Z1193,(R u37 Z2291 37),Z3754⟩,⟨Z515,(R u92 Z1440 92),Z2662,Z3919⟩,⟨(R Z780 u48 48),(R u37 (R u1 Z1672 1) 37),Z3231,Z3994⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4097,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u92 Z1005 92),(R Z2142 u58 58),Z3566⟩,⟨(R u1 Z392 1),Z1229,(R Z2377 u109 109),Z3820⟩,⟨(R Z570 u28 28),Z1505,(R u120 (R u100 Z2692 100) 120),Z3939⟩,⟨(R u1 Z825 1),Z1765,Z3325,Z4014⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4130 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1086,(R Z2193 u59 59),Z3615⟩,⟨Z456,(R Z1313 u58 58),(R u57 Z2499 57),Z3861⟩,⟨Z656,Z1554,(R u120 Z2795 120),Z3957⟩,⟨Z879,(R u37 Z1876 37),Z3386,(R Z4034 u93 93)⟩⟩,⟨⟨⟨Z264,(R (R Z4152 u48 48) u127 127),Z264,Z264⟩,(R u7 Z1132 7),(R u100 Z2254 100),Z3708⟩,⟨Z485,(R u92 Z1424 92),Z2610,Z3899⟩,⟨(R u7 Z716 7),Z1585,(R (R u120 Z2911 120) u128 128),Z3975⟩,⟨Z907,(R u101 Z1937 101),Z3446,(R Z4054 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4082,(R u65 Z23 65),(R u65 Z23 65)⟩,Z958,(R u120 Z2057 120),Z3522⟩,⟨Z334,(R Z1205 u56 56),Z2336,Z3776⟩,⟨Z529,(R u92 Z1446 92),(R u120 Z2678 120),Z3923⟩,⟨Z796,(R u101 (R u65 Z1698 65) 101),(R Z3235 u61 61),Z4000⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4114,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1025,(R Z2165 u105 105),Z3572⟩,⟨(R (R Z436 u89 89) u105 105),(R u57 Z1245 57),(R Z2404 u48 48),Z3824⟩,⟨Z594,Z1512,(R u37 Z2716 37),Z3943⟩,⟨(R u65 Z843 65),Z1817,Z3331,Z4019⟩⟩,⟨⟨⟨Z153,Z4134,Z153,Z153⟩,Z1098,(R Z2218 u105 105),Z3632⟩,⟨Z460,(R (R Z1339 u89 89) u122 122),Z2553,Z3868⟩,⟨Z675,Z1558,Z2806,Z3962⟩,⟨Z884,(R u37 Z1885 37),Z3422,Z4039⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4159,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u7 Z1145 7),(R u100 Z2258 100),Z3715⟩,⟨Z490,(R u92 Z1428 92),(R Z2618 u59 59),Z3903⟩,⟨(R u71 Z740 71),(R Z1627 u28 28),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3981⟩,⟨Z911,(R u101 Z1941 101),Z3458,(R (R Z4058 u48 48) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4087,(R u65 Z32 65),(R u65 Z32 65)⟩,Z976,Z2086,Z3530⟩,⟨(R u7 Z342 7),(R u120 Z1217 120),Z2366,Z3784⟩,⟨Z547,(R Z1469 u61 61),(R u100 Z2683 100),Z3927⟩,⟨Z802,Z1732,(R (R (R Z3290 u48 48) u56 56) u62 62),Z4004⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4118 u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1044 u5 5),(R Z2169 u122 122),Z3578⟩,⟨Z444,(R u57 Z1253 57),(R Z2482 u128 128),Z3835⟩,⟨Z609,(R u126 Z1541 126),Z2772,Z3947⟩,⟨Z866,(R u100 Z1866 100),Z3339,Z4024⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4140 u48 48),(R Z164 u36 36),(R Z164 u36 36)⟩,Z1113,Z2223,Z3651⟩,⟨Z472,(R (R Z1363 u28 28) u59 59),(R Z2566 u58 58),Z3882⟩,⟨Z700,Z1564,(R Z2830 u56 56),Z3966⟩,⟨Z895,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z3430,(R Z4043 u48 48)⟩⟩,⟨⟨(R u7 Z315 7),(R u71 Z1165 71),(R u100 Z2263 100),Z3727⟩,⟨Z496,(R u92 Z1432 92),(R (R Z2642 u113 113) u123 123),(R Z3907 u93 93)⟩,⟨Z758,(R Z1632 u28 28),(R (R (R Z3076 u28 28) u58 58) u59 59),Z3985⟩,⟨Z917,(R u37 (R u7 Z1973 7) 37),Z3483,(R (R Z4064 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4091,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z995 u28 28),Z2128,Z3547⟩,⟨(R u71 Z368 71),(R u120 Z1224 120),(R u126 Z2371 126),Z3801⟩,⟨Z555,Z1500,(R u100 Z2687 100),Z3933⟩,⟨Z811,(R u100 Z1751 100),Z3320,Z4009⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4122,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),Z2183,Z3593⟩,⟨Z451,(R Z1309 u28 28),(R Z2487 u128 128),Z3854⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R u126 Z1545 126),(R u120 Z2791 120),Z3952⟩,⟨Z875,(R u100 Z1870 100),Z3353,Z4028⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z4146 u127 127),(R u100 Z187 100),(R u100 Z187 100)⟩,Z1126,Z2239,Z3666⟩,⟨Z480,(R (R Z1393 u89 89) u123 123),(R (R Z2591 u113 113) u122 122),Z3895⟩,⟨(R u7 Z707 7),Z1569,(R (R u120 Z2907 120) u128 128),Z3971⟩,⟨Z903,(R u37 Z1913 37),Z3437,(R Z4049 u127 127)⟩⟩,⟨⟨(R u71 Z320 71),Z1182,Z2268,Z3742⟩,⟨Z503,(R u92 Z1436 92),Z2647,Z3912⟩,⟨Z769,Z1646,(R u126 (R u125 Z3193 125) 126),Z3990⟩,⟨Z926,(R u101 (R u71 Z1999 71) 101),Z3506,Z4069⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1856964 ok1856964)
