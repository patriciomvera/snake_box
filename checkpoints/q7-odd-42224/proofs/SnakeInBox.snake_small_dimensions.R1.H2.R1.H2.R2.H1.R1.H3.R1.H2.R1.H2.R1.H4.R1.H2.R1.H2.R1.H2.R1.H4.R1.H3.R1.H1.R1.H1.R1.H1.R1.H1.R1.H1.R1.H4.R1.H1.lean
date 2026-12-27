import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2456595 : Store4 := (node (node (node (node (node (lf 2113570) (lf 7315529805) (lf 8523800631) (lf 2113570)) (node (lf 6510092321) (lf 1794139) (lf 14093884496544902398014) (lf 6510092321)) (node (lf 35737416622121) (lf 7315693605) (lf 3473717) (lf 35737416622121)) (node (lf 35738356244511) (lf 139104127393965) (lf 3539325) (lf 35738356244511))) (node (node (lf 3288473613) (lf 132505178579089) (lf 2039929) (lf 3288473613)) (node (lf 6778331173) (lf 8389402717) (lf 141304358969569) (lf 6778331173)) (node (lf 132503030833321) (lf 1108016365720617126) (lf 3522881) (lf 132503030833321)) (node (lf 106115691372703) (lf 1974385) (lf 2031736) (lf 106115691372703))) (node (node (lf 47832447049751) (lf 1098999269854691524) (lf 8523833435) (lf 47832447049751)) (node (lf 127005875314855) (lf 140202833862871) (lf 9482770504547611443392) (lf 127005875314855)) (node (lf 12550824083) (lf 15906726115) (lf 3318163) (lf 12550824083)) (node (lf 7121298999747529801888) (lf 1007715) (lf 117660227125306) (lf 7121298999747529801888))) (node (node (lf 6375612447) (lf 9076798002144061571222) (lf 141304224768237) (lf 6375612447)) (node (lf 1417261) (lf 12986944727638820388896) (lf 3244303) (lf 1417261)) (node (lf 136902151184553) (lf 110016382146554406048989228) (lf 3228023) (lf 136902151184553)) (node (lf 15503909063) (lf 1859795) (lf 15503909063) (lf 15503909063)))) (node (node (node (lf 11074084997) (lf 14027432133) (lf 113039213253971785714155574) (lf 11074084997)) (node (lf 105563922088080) (lf 14967087323) (lf 141304358887647) (lf 105563922088080)) (node (lf 62126769446957) (lf 1062975421309026468) (lf 3424567) (lf 62126769446957)) (node (lf 69823350956087) (lf 69826572574823) (lf 3441023) (lf 69823350956087))) (node (node (lf 5436088337) (lf 1080987069898653840) (lf 141303956054201) (lf 5436088337)) (node (lf 95119098552453) (lf 16980353243) (lf 141304358772929) (lf 95119098552453)) (node (lf 106114751733905) (lf 8121098343) (lf 3162443) (lf 106114751733905)) (node (lf 140200551866543) (lf 13577312605488510795824) (lf 102265856147496) (lf 140200551866543))) (node (node (lf 118209782210711) (lf 134155184259268) (lf 16980599003) (lf 118209782210711)) (node (lf 1384489) (lf 122610245099679) (lf 3227907) (lf 1384489)) (node (lf 34638307581975) (lf 16846282987) (lf 3514795) (lf 34638307581975)) (node (lf 9445602263833815416992) (lf 679987) (lf 125358687682646) (lf 9445602263833815416992))) (node (node (lf 12819112095) (lf 1777753) (lf 139104664527037) (lf 12819112095)) (node (lf 3288719399) (lf 9445746397716005191840) (lf 3211543) (lf 3288719399)) (node (lf 11585104751532957909018) (lf 139104127639781) (lf 3424633) (lf 11585104751532957909018)) (node (lf 13356277897) (lf 16712114405) (lf 13356277897) (lf 13356277897)))) (node (node (node (lf 11342520453) (lf 15906480325) (lf 16712130743) (lf 11342520453)) (node (lf 11476983971) (lf 14967070931) (lf 9445881521099733975230) (lf 11476983971)) (node (lf 91882494582086001678942224) (lf 1892455) (lf 3440955) (lf 91882494582086001678942224)) (node (lf 69823216705583) (lf 132507192090855) (lf 1490998) (lf 69823216705583))) (node (node (lf 11879456905) (lf 1794259) (lf 1121531563521802424) (lf 11879456905)) (node (lf 1026915284114751620) (lf 16980353229) (lf 141304224686305) (lf 1026915284114751620)) (node (lf 450611) (lf 7584129065) (lf 3342667) (lf 450611)) (node (lf 7084410014100092207262) (lf 1153054011731837136) (lf 131952670539816) (lf 7084410014100092207262))) (node (node (lf 119857371898002) (lf 52232641470487) (lf 17114816699) (lf 119857371898002)) (node (lf 792726454291169416) (lf 1144036915530088606) (lf 3350935) (lf 792726454291169416)) (node (lf 101717107859607) (lf 68726792478821) (lf 3457381) (lf 101717107859607)) (node (lf 13758931077) (lf 2007267) (lf 136354743648356) (lf 13758931077))) (node (node (lf 12819095703) (lf 1777879) (lf 9445872513900345131196) (lf 12819095703)) (node (lf 7449600047) (lf 6913040483) (lf 3227943) (lf 7449600047)) (node (lf 106115557187757) (lf 132507057823949) (lf 3539321) (lf 106115557187757)) (node (lf 114362498449544) (lf 2007269) (lf 114362498449544) (lf 114362498449544)))) (node (node (node (lf 1207006484530069517) (lf 53331750395921) (lf 16577781975) (lf 1207006484530069517)) (node (lf 2751766563) (lf 6510321755) (lf 141304359002361) (lf 2751766563)) (node (lf 132503030849705) (lf 1108016365720846534) (lf 3375425) (lf 132503030849705)) (node (lf 106115691405495) (lf 140203907735727) (lf 1835104) (lf 106115691405495))) (node (node (lf 14027202705) (lf 14698569875) (lf 8389615723) (lf 14027202705)) (node (lf 100616656707747) (lf 69825498701855) (lf 141303956250817) (lf 100616656707747)) (node (lf 12550856883) (lf 7449976939) (lf 3490135) (lf 12550856883)) (node (lf 175926223028256) (lf 1153054011731607728) (lf 125355869110316) (lf 175926223028256))) (node (node (lf 1279072873855795212) (lf 122610110881991) (lf 1711436586065690716) (lf 1279072873855795212)) (node (lf 10994736874783114616866) (lf 12986944728738600517712) (lf 3383707) (lf 10994736874783114616866)) (node (lf 9076653868811560468630) (lf 68727060930605) (lf 3309935) (lf 9076653868811560468630)) (node (lf 15369609413) (lf 2023651) (lf 138555109113976) (lf 15369609413))) (node (node (lf 4362346527) (lf 1843417) (lf 9445872510601273245884) (lf 4362346527)) (node (lf 16040583343) (lf 15369789603) (lf 3178801) (lf 16040583343)) (node (lf 138551150198956) (lf 132507057627309) (lf 3391869) (lf 138551150198956)) (node (lf 181426532859980) (lf 8121147479) (lf 181426532859980) (lf 181426532859980))))) (node (node (node (node (lf 1204357) (lf 5436448781) (lf 7986798679) (lf 1204357)) (node (lf 53330676293649) (lf 6376104027) (lf 14093884496544365527102) (lf 53330676293649)) (node (lf 62126769446959) (lf 13134568224772871192612) (lf 3522869) (lf 62126769446959)) (node (lf 69823350956091) (lf 9298240007368015970476) (lf 3359103) (lf 69823350956091))) (node (node (lf 2214731785) (lf 16175079633) (lf 206716307161176) (lf 2214731785)) (node (lf 6778363941) (lf 8389369933) (lf 141304358969537) (lf 6778363941)) (node (lf 106114751766673) (lf 7584145509) (lf 3547567) (lf 106114751766673)) (node (lf 140200686117047) (lf 62129856946225) (lf 2064508) (lf 140200686117047))) (node (node (lf 152837887868951) (lf 120960776290500) (lf 8523833403) (lf 152837887868951)) (node (lf 127005875298467) (lf 123710025162911) (lf 3187075) (lf 127005875298467)) (node (lf 20669939748) (lf 16846266603) (lf 3408225) (lf 20669939748)) (node (lf 9445602264933595545776) (lf 1007699) (lf 125357211287616) (lf 9445602264933595545776))) (node (node (lf 6375596055) (lf 9076770979996205891734) (lf 139105067180253) (lf 6375596055)) (node (lf 26941055082509) (lf 123710025212113) (lf 3260687) (lf 26941055082509)) (node (lf 136352328261800) (lf 132507057873125) (lf 3252619) (lf 136352328261800)) (node (lf 15436792007) (lf 1859763) (lf 15436792007) (lf 15436792007)))) (node (node (node (lf 13221568645) (lf 14832771277) (lf 17114800375) (lf 13221568645)) (node (lf 2617548835) (lf 14832853203) (lf 141304358887615) (lf 2617548835)) (node (lf 35737416572945) (lf 1099004218327990436) (lf 3506487) (lf 35737416572945)) (node (lf 69823350956079) (lf 69826438324327) (lf 3539327) (lf 69823350956079))) (node (node (lf 5436219409) (lf 1728595) (lf 1153058410315284696) (lf 5436219409)) (node (lf 125905692598437) (lf 15101305037) (lf 141304224751857) (lf 125905692598437)) (node (lf 132504104607913) (lf 7584145449) (lf 3195211) (lf 132504104607913)) (node (lf 140200551866527) (lf 132507192107217) (lf 105564391079976) (lf 140200551866527))) (node (node (lf 117658348609682) (lf 134155184308420) (lf 16980598971) (lf 117658348609682)) (node (lf 3288670247) (lf 1008928926708973726) (lf 3252619) (lf 3288670247)) (node (lf 11437512784544503578662) (lf 9224444023324234498218) (lf 3539297) (lf 11437512784544503578662)) (node (lf 1613893) (lf 13651140118577370775602) (lf 126458199326806) (lf 1613893))) (node (node (lf 14966595743) (lf 66526963769431) (lf 139104664395965) (lf 14966595743)) (node (lf 4228259887) (lf 9445746397716005126304) (lf 3277083) (lf 4228259887)) (node (lf 9224227824150620029098) (lf 130307900350637) (lf 3449251) (lf 9224227824150620029098)) (node (lf 14564335815) (lf 2040053) (lf 14564335815) (lf 14564335815)))) (node (node (node (lf 11342585993) (lf 15906611405) (lf 17114783975) (lf 11342585993)) (node (lf 12013854883) (lf 9224371956933029675162) (lf 9445881521099197104318) (lf 12013854883)) (node (lf 97318524526761) (lf 61029808365607) (lf 3522875) (lf 97318524526761)) (node (lf 69823216672815) (lf 140203907735787) (lf 1523770) (lf 69823216672815))) (node (node (lf 14026940553) (lf 1728659) (lf 1153058410315055288) (lf 14026940553)) (node (lf 1368103) (lf 1826911) (lf 141304224686273) (lf 1368103)) (node (lf 483379) (lf 8120999977) (lf 3178833) (lf 483379)) (node (lf 1581121) (lf 1153054011731837104) (lf 136350717116456) (lf 1581121))) (node (node (lf 270363) (lf 103367511432038939215151174) (lf 16846250171) (lf 270363)) (node (lf 828755251310133384) (lf 1843297) (lf 3416479) (lf 828755251310133384)) (node (lf 9076653869361651925158) (lf 68726792478765) (lf 3309933) (lf 9076653869361651925158)) (node (lf 1876165) (lf 2007251) (lf 138553766936676) (lf 1876165))) (node (node (lf 14966579351) (lf 16711885015) (lf 9445872513900345000124) (lf 14966579351)) (node (lf 12819243183) (lf 7181492323) (lf 3522857) (lf 12819243183)) (node (lf 139101174472891) (lf 132507057823917) (lf 3187075) (lf 139101174472891)) (node (lf 118760544960648) (lf 2023543) (lf 118760544960648) (lf 118760544960648)))) (node (node (node (lf 148437157003280) (lf 1513271052884082704) (lf 16577781943) (lf 148437157003280)) (node (lf 3020202019) (lf 8389369947) (lf 141304359002353) (lf 3020202019)) (node (lf 132504104607919) (lf 1108016365720846502) (lf 3408193) (lf 132504104607919)) (node (lf 106115691405487) (lf 140203773485287) (lf 1867876) (lf 106115691405487))) (node (node (lf 10403111059) (lf 14564352197) (lf 8389615707) (lf 10403111059)) (node (lf 127004935774371) (lf 12913288357382577635358) (lf 141303956119745) (lf 127004935774371)) (node (lf 12282388643) (lf 7315742763) (lf 3211609) (lf 12282388643)) (node (lf 175926222913568) (lf 1153054011597390000) (lf 131952938975276) (lf 175926222913568))) (node (node (lf 2214846491) (lf 119311441649815) (lf 208915598884972) (lf 2214846491)) (node (lf 102815948431523) (lf 12986944728738600517664) (lf 3178765) (lf 102815948431523)) (node (lf 106115288719529) (lf 68726792429645) (lf 3457393) (lf 106115288719529)) (node (lf 15369543813) (lf 2023635) (lf 15369543813) (lf 15369543813))) (node (node (lf 53330676293663) (lf 16711950553) (lf 2089087) (lf 53330676293663)) (node (lf 8781505959783715651750) (lf 15772475619) (lf 3375413) (lf 8781505959783715651750)) (node (lf 1564735) (lf 139104127590605) (lf 3416479) (lf 1564735)) (node (lf 1794253) (lf 8121147447) (lf 1794253) (lf 1794253))))) (node (node (node (node (lf 1335443) (lf 6241755205) (lf 7986798647) (lf 1335443)) (node (lf 123708011454623) (lf 6241869851) (lf 14093884494345342271550) (lf 123708011454623)) (node (lf 35737416605737) (lf 1099008066820260036) (lf 3359031) (lf 35737416605737)) (node (lf 35738356211759) (lf 9298226494919463764140) (lf 3383707) (lf 35738356211759))) (node (node (lf 5435957257) (lf 16174948497) (lf 141303956299993) (lf 5435957257)) (node (lf 95119098552483) (lf 15101305051) (lf 141304358904033) (lf 95119098552483)) (node (lf 132504104607917) (lf 8121016421) (lf 3211591) (lf 132504104607917)) (node (lf 140200686117039) (lf 7584210993) (lf 2080894) (lf 140200686117039))) (node (node (lf 100615985488019) (lf 134155184308434) (lf 17114833147) (lf 100615985488019)) (node (lf 127005875364007) (lf 140202833862815) (lf 3195139) (lf 127005875364007)) (node (lf 1499191) (lf 15906726059) (lf 3440993) (lf 1499191)) (node (lf 9445602264933595545760) (lf 1007667) (lf 131954281152576) (lf 9445602264933595545760))) (node (node (lf 6375858207) (lf 9076798002144061472918) (lf 139105067180221) (lf 6375858207)) (node (lf 11068532859376786243596) (lf 141302345490641) (lf 3293455) (lf 11068532859376786243596)) (node (lf 1531963) (lf 139104396091627) (lf 3375481) (lf 1531963)) (node (lf 14027382981) (lf 9224480056518695862450) (lf 14027382981) (lf 14027382981)))) (node (node (node (lf 13221798021) (lf 15906513101) (lf 16712130791) (lf 13221798021)) (node (lf 2885984291) (lf 16846135515) (lf 9445881521099734106334) (lf 2885984291)) (node (lf 62126769446953) (lf 9003074083391570215076) (lf 3522871) (lf 62126769446953)) (node (lf 69823350956063) (lf 69826438291503) (lf 1376296) (lf 69823350956063))) (node (node (lf 10805715085) (lf 185823505596499) (lf 1153058410315284664) (lf 10805715085)) (node (lf 125905424130181) (lf 16980386013) (lf 141304224751841) (lf 125905424130181)) (node (lf 132503030800529) (lf 8121016361) (lf 3244363) (lf 132503030800529)) (node (lf 140200551833775) (lf 132507192107185) (lf 117659019165736) (lf 140200551833775))) (node (node (lf 1270064576834289691) (lf 1761367) (lf 17114816747) (lf 1270064576834289691)) (node (lf 10920688686960707141640) (lf 1144037465621479582) (lf 3293443) (lf 10920688686960707141640)) (node (lf 11437512784544503578646) (lf 1941613) (lf 3391845) (lf 11437512784544503578646)) (node (lf 1679557) (lf 2023669) (lf 136353804124246) (lf 1679557))) (node (node (lf 10671579287) (lf 189124053770326) (lf 139104127525053) (lf 10671579287)) (node (lf 7449485359) (lf 9445746397715736690848) (lf 3326235) (lf 7449485359)) (node (lf 9224227824150620029082) (lf 139104127639725) (lf 3473785) (lf 9224227824150620029082)) (node (lf 14564253833) (lf 16980549861) (lf 14564253833) (lf 14564253833)))) (node (node (node (lf 92368641532036) (lf 8707854109071898083468) (lf 17114783959) (lf 92368641532036)) (node (lf 8338730055520019054755) (lf 1810525) (lf 9445881518900173848766) (lf 8338730055520019054755)) (node (lf 132503030849709) (lf 61029808136231) (lf 3277119) (lf 132503030849709)) (node (lf 69823216672799) (lf 140203907735783) (lf 1572928) (lf 69823216672799))) (node (node (lf 11879587985) (lf 14698602707) (lf 1153058410180837560) (lf 11879587985)) (node (lf 56628540153895) (lf 69825498701915) (lf 141304224555201) (lf 56628540153895)) (node (lf 417827) (lf 8121098281) (lf 3227987) (lf 417827)) (node (lf 35738356162593) (lf 1085498367919390896) (lf 138549740404776) (lf 35738356162593))) (node (node (lf 221197) (lf 103367511432038939215151126) (lf 16846119099) (lf 221197)) (node (lf 828759099802173576) (lf 53332690018337) (lf 3449251) (lf 828759099802173576)) (node (lf 9076653869361651925142) (lf 68727060930661) (lf 3211631) (lf 9076653869361651925142)) (node (lf 1613957) (lf 2007219) (lf 136354877866086) (lf 1613957))) (node (node (lf 14966841503) (lf 136904298930391) (lf 9445872513899808129212) (lf 14966841503)) (node (lf 11745452199) (lf 15504023779) (lf 3309867) (lf 11745452199)) (node (lf 139100906021037) (lf 139104396091597) (lf 3219847) (lf 139100906021037)) (node (lf 118761216065672) (lf 8523817079) (lf 118761216065672) (lf 118761216065672)))) (node (node (node (lf 1433759) (lf 15101206733) (lf 16577650871) (lf 1433759)) (node (lf 6778298403) (lf 68725987057741) (lf 141304359002337) (lf 6778298403)) (node (lf 106114751766697) (lf 1071983720075411622) (lf 3440961) (lf 106114751766697)) (node (lf 106115691405471) (lf 140203773452463) (lf 1884262) (lf 106115691405471))) (node (node (lf 14161207443) (lf 14832787653) (lf 8389615675) (lf 14161207443)) (node (lf 100617059377319) (lf 123710025195735) (lf 141303419248833) (lf 100617059377319)) (node (lf 12282388627) (lf 7449960491) (lf 3359067) (lf 12282388627)) (node (lf 106115691421881) (lf 1007735) (lf 102266795671606) (lf 106115691421881))) (node (node (lf 2214846487) (lf 9076798002144061571270) (lf 208915598884956) (lf 2214846487)) (node (lf 837765199746654370) (lf 12986944728738600452128) (lf 3162383) (lf 837765199746654370)) (node (lf 136902151184567) (lf 68726792429613) (lf 3482023) (lf 136902151184567)) (node (lf 1630279) (lf 2056419) (lf 1630279) (lf 1630279))) (node (node (lf 4362346513) (lf 2040025) (lf 14093884496544902529118) (lf 4362346513)) (node (lf 1450033) (lf 15504007331) (lf 3391797) (lf 1450033)) (node (lf 35738356244535) (lf 139104127590573) (lf 3441021) (lf 35738356244535)) (node (lf 1925339) (lf 8523800679) (lf 1925339) (lf 1925339))))) (node (node (node (node (lf 10872832132) (lf 7315628109) (lf 7986667575) (lf 10872832132)) (node (lf 123708011454609) (lf 104576584825608357357961242) (lf 115457101795695841518534718) (lf 123708011454609)) (node (lf 35737416605713) (lf 1099008066820260004) (lf 3408183) (lf 35737416605713)) (node (lf 35738356211743) (lf 1957999) (lf 3408255) (lf 35738356211743))) (node (node (lf 3288604689) (lf 132506252353681) (lf 141303956283577) (lf 3288604689)) (node (lf 125905424130211) (lf 139103322218715) (lf 141304358904001) (lf 125905424130211)) (node (lf 132503030833297) (lf 6913040425) (lf 3227975) (lf 132503030833297)) (node (lf 140200686117023) (lf 7584194609) (lf 100066832859176) (lf 140200686117023))) (node (node (lf 118209782145171) (lf 134154915823812) (lf 16980599019) (lf 118209782145171)) (node (lf 819750800968704162) (lf 140202699612375) (lf 3219847) (lf 819750800968704162)) (node (lf 34638307680279) (lf 16040943843) (lf 3490145) (lf 34638307680279)) (node (lf 9445602264933595480224) (lf 811059) (lf 136352327729216) (lf 9445602264933595480224))) (node (node (lf 10805829787) (lf 9076798001593970114710) (lf 141304224653533) (lf 10805829787)) (node (lf 3288719403) (lf 9445746397716005191888) (lf 3326223) (lf 3288719403)) (node (lf 11585104751532957909034) (lf 132507057873069) (lf 3408249) (lf 11585104751532957909034)) (node (lf 14564253893) (lf 16980582645) (lf 14564253893) (lf 14564253893)))) (node (node (node (lf 9731907717) (lf 14832738501) (lf 16712130775) (lf 9731907717)) (node (lf 2886000675) (lf 14832853147) (lf 9445881521099734106302) (lf 2886000675)) (node (lf 62126769446929) (lf 1099008066820014244) (lf 3359035) (lf 62126769446929)) (node (lf 69823216705591) (lf 13503521126143666995246) (lf 1409068) (lf 69823216705591))) (node (node (lf 10805715081) (lf 1761491) (lf 9445854497302812229816) (lf 10805715081)) (node (lf 125905692565637) (lf 139103322218701) (lf 141304224751809) (lf 125905692565637)) (node (lf 132504104607889) (lf 8121098341) (lf 3293515) (lf 132504104607889)) (node (lf 140200551833759) (lf 141303419363505) (lf 125355600674856) (lf 140200551833759))) (node (node (lf 120409073868947) (lf 52232775720983) (lf 17114816731) (lf 120409073868947)) (node (lf 828759099802173604) (lf 1144037465621446814) (lf 3326211) (lf 828759099802173604)) (node (lf 105015777091751) (lf 68727060930667) (lf 3424613) (lf 105015777091751)) (node (lf 15369609413) (lf 2056437) (lf 131956697071716) (lf 15369609413))) (node (node (lf 12819095707) (lf 15101272279) (lf 9445872513900345131228) (lf 12819095707)) (node (lf 7449468971) (lf 9445746396616225063072) (lf 3522845) (lf 7449468971)) (node (lf 9224218816401005428890) (lf 139104396091621) (lf 3506553) (lf 9224218816401005428890)) (node (lf 118761216065732) (lf 2072821) (lf 118761216065732) (lf 118761216065732)))) (node (node (node (lf 5167751181) (lf 1712209) (lf 17114783927) (lf 5167751181)) (node (lf 1351717) (lf 68725987057755) (lf 9408965512754617893054) (lf 1351717)) (node (lf 106114751783081) (lf 131407143526567) (lf 3350935) (lf 106114751783081)) (node (lf 96111964126363120197550110) (lf 132507192058031) (lf 1753174) (lf 96111964126363120197550110))) (node (node (lf 14027071633) (lf 14430134419) (lf 8523849851) (lf 14027071633)) (node (lf 10847144907794660253730) (lf 69825498701911) (lf 141303956250849) (lf 10847144907794660253730)) (node (lf 3959873587) (lf 1925227) (lf 3359063) (lf 3959873587)) (node (lf 175926223028272) (lf 9445818464107209818288) (lf 105564659515436) (lf 175926223028272))) (node (node (lf 761889) (lf 103367511432038939215052822) (lf 2072701) (lf 761889)) (node (lf 828759099802157192) (lf 53332555800609) (lf 3547567) (lf 828759099802157192)) (node (lf 9076626847213796245654) (lf 68727060930637) (lf 3285391) (lf 9076626847213796245654)) (node (lf 15369543813) (lf 2056439) (lf 136355548954736) (lf 15369543813))) (node (node (lf 1318945) (lf 16711885015) (lf 9335178535360133824700) (lf 1318945)) (node (lf 16040452263) (lf 15772459235) (lf 3522861) (lf 16040452263)) (node (lf 139101174472877) (lf 139104396091565) (lf 3375485) (lf 139101174472877)) (node (lf 876621) (lf 8121147495) (lf 876621) (lf 876621)))) (node (node (node (lf 11678236816) (lf 132506252353741) (lf 9372063017957162926262) (lf 11678236816)) (node (lf 3020234789) (lf 6510321741) (lf 141304358969585) (lf 3020234789)) (node (lf 97318390276241) (lf 1108012517094375590) (lf 3506497) (lf 97318390276241)) (node (lf 106115691372719) (lf 1144046262788374702) (lf 1966192) (lf 106115691372719))) (node (node (lf 1237015) (lf 14832836805) (lf 8523833451) (lf 1237015)) (node (lf 127005338443943) (lf 140202833862875) (lf 9482770506746634698944) (lf 127005338443943)) (node (lf 12550824099) (lf 16040960235) (lf 3211615) (lf 12550824099)) (node (lf 106115557171361) (lf 974899) (lf 136351656640566) (lf 106115557171361))) (node (node (lf 4228128799) (lf 8191327264458147414166) (lf 208915598770268) (lf 4228128799)) (node (lf 1053944578930204834) (lf 12986944728738332016672) (lf 3211535) (lf 1053944578930204834)) (node (lf 136901614297257) (lf 68726792233005) (lf 3359091) (lf 136901614297257)) (node (lf 21878325319) (lf 2056403) (lf 21878325319) (lf 21878325319))) (node (node (lf 6509830161) (lf 16711950553) (lf 14093884496544902529086) (lf 6509830161)) (node (lf 35737416622125) (lf 1876069) (lf 3424565) (lf 35737416622125)) (node (lf 35738356244527) (lf 130307497500845) (lf 3506557) (lf 35738356244527)) (node (lf 15705260236) (lf 8523800663) (lf 15705260236) (lf 15705260236))))))
set_option maxRecDepth 524288 in
private def p2456595 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1af61c3831a8d7709dc21846b984fe1a1a0e7c1cf06091896312814284c710440ae842c8093012413146b78316063426644c38436130c29946918886060c304404980920b3412e465985ea0c1a291c1e70609075e17a852304ee078433d831902a203140618639073e08dc003833f03ae0c1232bc319063e03dc1cf460987fe1962291c2770d2113d6266852303bd12260bb837708e9097e304847e81b3097c131848901b10cf613b842a81b30f8418c4001867a000427a80d88bbb04140db4585881a0f9c2bac4ab085515ce200814a8ac7104c1cd83188ac30f3c1ef82448abb040c1a7861a8ab70f4432b45498bbe1662283c5e30a0d150622a82928a7b0fc417b83e48a730fc42ee4535826a1322186c3f1061914be22f845b05360a8c21c852c8a4f0f3c1ef82468a2f04c40a6431d863a0f64190404f809e001a26ac44909a913b628b84ec83f315040fc401b8a82006a000c541000110262b18408845b158c11644f18ac613c2291c5630a4d132e2ba84ca89bb15cc26e44f38a4613ca27bc52309ed13962a4853889c315742ad42878b0a0a1a204c56108110a1e29e8286845b14d411641f98a5e07e200dc4e50035137626e801a899b138400d4001899a00022bcc4010af115ee209857a89ab08c426a461787de185a317c3f10c5d19c61f786708ad70fa430e44e38832078418c428f851e006a0cbc4e3032d07a60f4831e8a270ccc19a85ce89ff13fc1a6856b0afa116a287c5230a2513be2c2850e806b00d427746b5886e0fd42698458879716141e54115824e045400f455588a605aa295c1f9071e14ac2ba85548d6715f422e46b1883a01240aa46af8b1a02842cd466386e60c22049c09307c90996055830884bf097c1ed82648aaf10dc22e45158832078413244e38a2a006a147c55709c50a361ca86630d2902d609880b482db0a34147816c8d5b182434b46ab86f20eda354c3950771194e21b86528d4f0ee41dd8213067e07fa145c28b05120972352c20f0417082c0f7460b870e182a34ec1a1033e007a315c0a3013e16ba24ac1290c5506be0d681af003d124e051859a861f12541eb849286130c3c1e883088af702fc1ce831a89fb1a7430284fd09fe15ec2b585670afa108c1de845c8cef004433b46a3886e0fd4350c4d308b91a7e17a86948ca713fc329845c8d3b0efc269865c84c300fc1598260812b036c04a469b825a1a6600980d48ccb0f341e886648d2f10dc240469588260e5418c469386ea11ba348c433097e0f9c218468f881a10c2346c43d0d170a8422e45318a6207e2344c22f048d17ce2f981b88d0f0fa4215456987b6090226ac2a90525092e26a85688487090c1e9824a817302e4038468586aa116a341c4450b49137e26f801a8d0303040a9467f895e10b2296c52d03f119f61ef83cf039a09c4120467b85ea106431340b5880a02d40a543c18782116a2bcc1310af112162428471041e195233cc5e5028519c615486708a6f161429b451589c6155c28a4677815a034a33ac06b006a007a339c1d9048119c611882488c5f0bd4317466f87e202b40ed830a8cdb0fd421142bd86ca0ec211ac2bd046a0972335c23104810d261a483e48233046400f466986c6199e17b83048ccb030418f466387ba123a31dc4450c7514a6097811b003d130e261852903f10e261c482b70905198621b845a8ca715ac2be448588ea11cc1b283750ca5120e24283bd0905197e221816688f30efc1e2848088eb11d41e784788cbb0f1422e465b83a60c12133c1e104cd132e29581f88357132c211419d835206ac00f419b8336067232cc2b70901195e1f082448cab111c329c44903fd194613584228c9f18442bb464d87ce102c24c842a886b1044218443388660f3421a464b8c4a06ea324c2f50609191e1be83068c8b0d341da464386de0c1a320c2e705de01ac044463f882e06bc0aa463d888a11ba31dc395091d18e60f0841904c5132e26581ba8c6f10dc1ae845a8c6b10f422e4633881a103c0f1463187e218be0e9830a8c5b068c20b848e833b067400f462387ce188a277c0f300d2007a26bc4d709dd18ae08b801e8a9b15ec2a6454586ee11c226ac2e109aa1512314c3e1048d189e0f0831e8c4b178c28d4623895e10d2310c22305dd153e2b5854e8c3f04ac1dc461d881a10aa30dc01b03f2137c2ba852a80e3054c0ab8071009508ee1f0823b061518662f9814c8c2f09ec30ac2ad0489184e206842c8beb17e40dd4579831217d40db45478a92151a2a1c2db0af215ec2a14583845e098a2afc55f0b05143626b850c8c2316142c1460f8ad615a2306c2f50635182e159847c8c131624284c56b0a11181e11883e48abf161428c450389ae140a273c22f04b913661f4842c8457136411583cb8abe0f2a268c01b09a2139a302c09f0285180e05181428c0304c40a545ff8142050a2fec5eb0af917ee0dc85f98a3617de2bd8578847308e41f245f5829617ce28c85058b0a1412265c5690ad61472264c001099613222a8c55d0aa117c609981428bdf04c40a1452189ae14822f6c0810371134e2bc84d30ace108a2f5c4d509fd133e0fc85310002134426745e9887a116a2f3c5790af6159a2f2c5670bc715ec27e45e18036044426e857309f1131e00d84df098b131c26280008bbf09ac2cb45dd83a609022edc109036d) (ReplayFast.packedGroup 6 0x13e2172c30505ee07fa146c28d072a053c18e42c387c20d3418341d1845e07420e5c2f506e61572054c1cb0605002e05480d10016090a11bc3e70db108d61df821d8ca6050a0e8c2710a7105462f582950d65003e13a823703a2003c363843307a6054431c400f8e0e09d411b800f03a309d40f08235063a0c7c1a382fd000e07fc0e8821d03dd003e0f08237018603140a880070a2a0b0c172801f001e07d2312c3bf0c4a06ea365c3bd077e1b2a3a2c18303711d0e1f081e104e2139c02482890ab5139615b84e4886b057c21a474182fa06da39fc083021e06ea39ec08103751cee13e86ce898f022c263409981321ce629a814286af0d5c151c2a308bd015e16f805705b11cde03f82de8e6b08cc00347338122031a345c4230ace17dc34547318bee1c0a392c1370e491a8e15086a283830adc30481c105b51cbe26986608e5b041c30d4573826206242b9472b899603fc08384de8903103418d42618a0a184429380bb84c2120204ac0bb01291ca62e885d706aa176236fc4370c11075e1b5837f03fd03661f486df04ee19ec0eb815101b11c9e238821308e51c960c785728e4709f429c462d877208341d940f1890203c423e455586c60c1a1a2c3450aa9026604c84c8873b104c18e831907ba0bf4316839d018d02961b181fe812b04fc17e80a50129149e20085268e4302cc35e46c387c21b0a38fc6b1085518a61f8862906091bb61f782a908dd075e1f481d68ac318cc2b0448b821e1bb21d4c4190751075e20d81d680e3106c038441d87fe122a01ec41b0079045e0ad811681b3104c06c4049883a0122146c4130519199e1fc86508cb70fc43334415882a196a321c3ed0c85073e17a81ce8e3b0dc40e746e187d61b8238dc36f0e251afe1f486588b9f0db435f45bb8b9e16ea244c4b30911158e17d85628df70db423846b1881616922f9c5f30c01193e2fe845e875f074c123412987b20f3418340b1825202c20ccc1990272054a08bc41b018207841d7831f0252045c32743af8182189c1f183d901820eba333c1d30ccd19fe1b484708c9f0f8c34e86b1003d02e600280b88c7f1c0c2d2460b856a1bea245c2b70c120f0c129427b8816007c0d7863f00e6122a09dc27b0b310356067800901a902e609d80b8891710b41e7849080970d64330403b8076012a1d7c15301aa004c34e43a983c2138c305825c871b0ff40c5838d08fd035e00880ad01ad000e060800286930e1c1d4425b87ce126421641b587ce19fa022c13d0089047e1f5864e808b1a7400f804502a902c600980d6811b020c0da8167011a039c263404b80da012a038c31f063a0ebc38d4031819e00c4069400382ae096c0f6807101a603540018005023e02c201ec13d02a603e42458157007a1c6c1a4839e8e370f8c17d815309160e7a37ec0ad0a17029c003426f845e09bc28546ef86ea0d940ff432188320784190462184f2188215ac43906a2116a14cc299056a0b6a1cec41307390f1614d86fc826b050c1e281350cba132422d829b05461bba38cc0a306ba050c1e2845a8397072c12147178cba050a1cec39d034a123a032c0eb05c20b6c0158065099913c627884cc8c77126c209863a813b0274262471582860274264471385ea1c461f683048e1f0e4417d84e28e1b0e4417d831a8db70fbc36d448587da1212385c3ed08e5196e16084a5091915761f8865a804b0e54209848d00ea123a011c02500460b7a27cc3eb045e09cc1224111830a061c26884dd09f2157414b829d0dda14c408886f588720d4c22d455d89ba13e422e845f087210ec2ae861b06be04422aec3570ab91b1637a845c8d77103435d40d983c20362017c27f096e088c0f781f50016005401780310d8a0bb414486a68e1312dc363425f88020c7c18c80b3070e097c300470787d6103c35d47058816127c2164703886e1a2a380c3db048d1bfe14b86fd8876117237dc45d08b6081c14b852c838305ec03b81c08df306dc0dd86d3030a020c30d46f787b6091237ac29504891bce1f586dc8de30fa4208815f085919960af86650c251bbe1a8852c8dcf074c121434f869e1b9a376c1030aba186c373c43908b5193e13e84308a87150c22e46158a06050a2c4c47d0c9e1982285c3ef0c291396285850909ca162437346eb887e110430d46e985520912373c25507861822372c1dd04ad0b7604082dc8c97020432545ff826217fa371c449055211ca370c40d0dbb09f421546db8db60d941ba86d50dba07fa36fc40f0679185e21583db0c2d1b7622484728db711c423a84470da91b6625686c68dab0aa436a448586de11c424283dd06091b5e34186c08dab0ac40ff46d3830e1b4603d81b88c0f103c13984e6825b0fac3034119825a04622b0c4b70855149e09881890299083e293820f0ac11aae1e2847e844304ec09e8006824f049c11086aa8d9f0fc40e9830b0c530f4431445f58bea117a291c2f50a461a7a366c3ff056e11f2365c35501421b2622d85fd02851b1e207827508551b1625b822304fe0bba11bc047046e18e235cc4a10d711b0e1e9830480b706040dc805b02d1154e076852a820304040c581b686c3106c17e80c3063507e61b081f90aa5099e20c82668d830fb41b7846e8d7f0e040ff45cf86ee173a2ddc5bb06de16e22e7c37d0b9d01861be83ed08ed017e02f80610901)) (q (ReplayFast.packedGroup 6 0x166a1d2c37700e109fe2bb86110b02148423f83a5036d080e1aa86610b0216440c481038a42140c0db81b9021e040c101402f84fe158401740b7811e02da147c05d051d0f4e20d86808573141430882b90e490f2e1c38644877f0df413243bd8dea1cb2116c535045a0f2a02cc41b01821832026c04d00b10e76369872b0df10c4e301835d0c9d0b862f7828f836e06e4300802701d2131a13dc5210a0606ec04c827a84a310dc0c485050c220a3c28b82510d2d0ae6390847e851f04c40c485050c220f2c2b9831308fd09b60db81b90186009c101c07900c9053e2b2842281c705d40a7409d87de08c4374407b8bc609342f7808b098a14ec1364043831217b428c85050a4e147c2a3851b0bc617bc04584c5048a13a414a807b0085019626f84cd013a1ce200cc2e100ca00ac39c828f09ba13ac26d804d00b2080c071801884ef15dc2c086110a4209dc34b422b826208ac130407b857201ea094c0ab025105be1f085050c22180424180b3070e120205dc5050c2202ec28b416b8aee1172028c16b00a205ba130c18904c10d1e04082a1068d01be272851680a301bc0284239828208e2076c0e901da1aac0a543478bf6155a146c02705190cf608481aa8673074c0f942df8372146428d86110bc611e40a141f5844a07d216ac703059709642c0410b870e120a046c5710a060232041c10b010606aa046c08d0be10b1e2b882598a42140c04c8101046e06e412c81ba85831cc42c3428d80560b7a13dc10b099909de16a81b884eb085c17040ad815a190a046c1330306110c2b2857109de1484046874480e3112c0384105878a1bd408282738a6201e403e84d0820b04140dd40538e8a014c0b4425982161ada11bc07900fa1332030c17500c1082e0c686d083db041439e414f829e11ca046c08d036d053e23b8377098101ee03d82da81b3112c23840d381e214ac23e4047830617b42af869080630bf401840038006011c1fb859c808f000c1fd8591008e030406980d9000619ec2cd832f0b3e0e541904047808e1632089c0c10cee0882023c047000603641fc859701920cd41ce859e808f034c138804681a7000c1fc8596807b126c01e40478006032406c83f9077a165c06986af02261604023826f045e168c1fe845d072a0a5420a83cf0489044e1df8614808f000c2cc80d307f616441fc859701b20fcc11781130b3e053c023839503c21c3c1b084e7000e1a5416381d503fe082c2ad414f80060fe431c85968227165406486af08c1034e00182f507f2165c06c80d30b3e0e5427140d980060fd42d240d3866a000e00185a08173089435440a187e20eba001c003017202841f583f30679028605083eb04c502e600184a3017209cc21440b98006128c05c83eb07e610c205cc15d068d000e00185a0801f0fb405586468007000c0078591080a1672007c0030172003a061c185020606da05cc6e1014207842b183f3023e109c13b822f0c0e091c0e682c703fd02862c884070b2d01c60ba84708007000c2d04039876200e41d9403d8d3e0dbc38d81e50c0900c6061831e8007003c050833904f60fcc0af80b9007a00c430983d107aa15ec001403187e6057c05c803d0b36096c2d180c1077e127c2cf85150b02140c0a18603012e163c0698031019e06bc089815300e20f540f68434807b03040af83e90de2183433b8705007a001a050c00f014203641f9814f0d7216340a8c59d064e166a0a7c275058212841f9856b046e0ff41ca8151086503660a7827a8143003c06c827b04b20a342c680a10b450a3613d827307d208bc1d7425987e6096413dc5970806167206cc145001e11ec188814f049a102406c827b077a0efc2cc85a30b361abc0a185fd0c1509ee1f9825987ce126419e40d9801e053c1f980d907d2127c1ca87050d3e10ac12c815081b30fa406c86ba829f003c1f984bf04f6127c1ca814f051a0f441e7831b07a60b2a146c3f3029e127c25f83bd077e1c14215828d0b461abc0f5814309fe18120a7c395093e0fa426c82f50ad60c6c291814f0e3a0d8c247844f03fd023603d808c84f7003c25f827b07fb16341fe85a284f709ec2d144bf87e60f9c24c86dc801f003c1a34461821a17321a3c5a508021642007c00f0b4210a419cc15f0e0d003e00785a0846b0ce42a9400f846a0fcc2d2834707fe003c2cb44298b4a0ffc2cb43fd8b361b2c2cf4235846a0fcc2d283ff0b2e0fac19e4235846a16941ff87070b2d0d1e2d283fd0b3908d621485a3097e16941ff85970b32163411a80a18142166a11ac42707fa16742c683470cb2025c1508234868f0efc1a683730cc2163c1a38580885316542c684ab0b3e04342d283ff0b2e0ff42ce85990852109c1f984610d5e1736040862488c308bc17a85cd04420f94223844908c21b1c38945cd848a076c23386488b9717341fb83f90b9517362e684030ba9035606080d504411d0e12281e704911b6617a866f04420f92313c7430c4d1b1e0ec81fe8d670fc4158837b0c790e7625381e1072a0e72332c4730e4e194e15481fe8c0b0e541d8427b877a0efc17a862f0aba025c1a686c8800710cc13d80030cc914561de868485970e5434a8025086612340f5827f05961aa41d881fb03fa04541c243d3829e123a1a3c5030c090546246830f07ba053c18d40a1877a0efc050814302a2) (q (ReplayFast.packedGroup 6 0x20aac34f078a0d5c30d848b07a903b61e6856881a3102c37940a98506050a02cc1cd03fd011e1ac845e807f08941dc400b8066002c156803f00f60b84060807b00660ab4170826902aa166c19780ed0b3e011c027c09d03fd002e01f80330b4610dc005829508ba160412c858d01820162005c03f00f600cc17080c10b46106c13481550b360cbc076859f008e07fc00582810b0215f4281854f009e025404b80a30b1e0484068855b03d2090a04ac143078e02a2027c30106a20d6c39c852c801700cc2d1807b05c200fc06081550b3603b4134832f0b3e011c0ff8231044610dc1fa8661069a18dc180858f026a048427d8503076a002c308826d070e11f40c182b30b26150404a804e82ab09a40b54049886e01ec1fa85650ae2159c30885210bee1a5c23f81b70cc20e8c0b7403f80f616441348033036611ec01f859702aa0ab402482e102d6166c197859f03ea088c258864082d70bd431785390cde029c39a4155826209a42d1816b02aa058c1f8859a82d7062403d83f50a0a18440a6824f0d2d058e27d857704c2050a0aac5a3026213ec2bb816b02861984180859a80930ab4170804907c208cc0aa859f065e166c317866f0a150556156822309621884173806b02c5012615683ef0e8500fe1348033083207842c8818900f60fd42c184e7007e09bc15985270d5a168a019c07b084211ec0aa80330b220624024866d04d2061420c858309ce01cc1668289013a156c2d1843704bd01260c4807b07ea0a3a019c15500f616641fa842108f6106c01980c104fe0c7c18e8597030a0f8c1c38667056e159429b86110d9a120c1e1817b04ee0952019c41b02aa01ec210847b0b1a095c134818509ce08bc024828903a200cc2cd425780f60b1c336415580f616641fa8421036607740f08597030a199c15b8565011a14dc308859304ae107401f817b0312164420d813902a9038e22580e284ff106c31340ed84f201640e68242808f011c3864059819201ec0018295054a0ab415585a303fe10dc22e85770b02141430885210a0601642cd832f0b3e1c3420d859103120a44076405986220bfc172859f04fe062432d8591067e0162172c3630cb50b862c6842106660ff42cd859f05ea157413c836306e214e411881fe81b305cc06c42df878a06dc0dc807909150b5e0998602832309f400486330d0d03be0c8816701de11fa168c44b08e5010612a8253008213d20c2c5490b4103fe0c280ff036d01c60ba807108e60aa42e742cb8156074c33142c382fa1a342fc85ec81e31b1c0784291814617ba0b1c29105a105560aa842702c50ae62fc845e850704c409985bc80d301a40d841f1802607c213bc03f084d09b621b85810b1619841e5847e813714d404d814284c30c0433040ed80f60fd40db81b900fa01e407685e080670ccc03d4015865e01ea004c27d03a607cc0f78033002a0024367423589561bca115c4370d0905be3308557040e0a0c11a415186be0d4c298410b88a614f2078c371060902d620082b880f7003c2d0406f85ee1552030c44b00c1011e1e686f6801b003400340438c2203c2017c5ff0a0e02d2007c02f0b1a09f403785a302a216440c48043008e165c03d859d081a1614007856b0b3e163c25681090bb616642bc8519056e02cc308810b0c1901ee023859702a216440c483eb00f616640b7859f06de15d41ec855c82df0e242c581d30a420efc2ed858e80f70fac25682ad08560f6c29c404787d6103c21581d103a60ac4154846705c9010e017858d04fa01bc2cd80430b46011c2ce83eb081a10ac2568599056e16142cf81510b22062404e807b048a05bc27d851904d901ee0c482b103fe0bec040810307fe162c05986bd0905010e03785a304fa00bc2c681510b36011c2ce83eb081a10ac25685990b2e08bc2c88189010217b41ff851b00f6010a023c1510b2206241f5822b0b3209842cb82b70646167c2558081008e0b7c2c980a3074a163a130c3eb081e10ac25582518646167a115c3eb095a185a101c1750b2505461f5843480df09f4017858d00060fac21b806f0b3610d42c8818902a2165c0b585050c220944204847f0b3a02cc1c3840d0c1905ae21b84fb0aee17bc3628661012e0b0a0a8c40f02d501be13e802f00060fac0a885910312080c115859d081a05ac2cb806f0dbe09dc2c585570a420b5a0b5c437045e13e4130829502d508ae017827d07d605441018591086e0bc41708597045e103c11582ca85c316440c4800300de094413b85190aae0b5e16b81b88407164421b83eb0b32080c2cf84b70c3a1c24215859d0b2e0f6c12882cb8aee1b120a8c4350b1901be0018591031201bc36f80410b161484281850d05c100be13e802f0b46054416582b1055207fc16ac3690cb50b2e37381518b3605442c283310b3d00be13e802f05aa1662017c2cb0dce03241f5859b066200bc2cf42cb886e0a54165845c884f106c0608158877b03fc1de441587e2105200cc0eb003108ae001822a82df000c0b740bb800602ea130c00304c10ffe00185f284a30ffc128441588361b620fac01303e908ee1f8823a8813000c3004031883600c212dc40b04b51016319811e880703d4399400f85ea003a1fec5a107e70cd42c6410f821e0f5603e81ba851f15942b885050a42140c29381b9051e17ba02cc59d00b2) (ReplayFast.packedGroup 6 0x9ac011828d07f6052c038838703ba03340c4814100520b6c0a3c295028d077605981490dca09820a3c097013e0cd419985bb028e07d41f68306828f0ccc28985c3091216e20a0c2b704d61cda038c32d00e103661e4814704a902b625984850b3501c60a2814b031e062413583fb0262108c2b885030652164c22580710b5616c41f7817309660364168872706ca194a038c3ef08f6108412681e900e202b40a7844b07821714360800d0da902b61f1813f0282053c2e280ad000d01c623d8071029f05cc2cf84b301b20b441b286d480e3170c22583c100e2180c2db414b84d60fec0a782b704d60fec28285370c221824241847907860e1c0a5825301660772146c2b70519042e0ad80c1021503a61d380e88783006416941358ae2159c28185f702690ede26985e8862f030418b434f87de0ab42374209860a08241d8433b82561a9a145c13b086507e60be8137087a146428d84ef0bee059c1e2845d06520cec103832503f1045613b81e10515021e08a83b6810b0214043801e86071004360411982320ee20e1c5ef0a0217ac2a8857d07820c0a0cdc2a1043903a60b880e90386021c0cd42af84da0d3a153c2a7055e07fa204c1f507e2074c203871d006509761e38087010a0972203c231054a14e214fc1d3053e0732112c277045e0892079c32d01e50d3e060834e8803111c22486c707be0f741f6871108c609221ffc22303dd0f5610f82ab05cd08960f08224806f0ba401b82e687a7088c1dd43cd855a11ca12ec01f0a520a241dc4041880e01020fdc4a304b903c60fd80f0853309e414c401989660062169c2d3098108a61698228859b0b4c16642cf85a60b3a176c2ed0b310bae175859885d30ba42cc42e785ce1662177c2ef0b31021e0438598810b02142cc42a7854e1662152c2a50b31089e11385988447088c2cc42e385c61662162c2c50b310afe15f8598843f087c2cc42ab85561662157c2af0b310f2e2528598878f12f42cc43bf896e1662156c2ad0b310ebe2588598875312742cc43a7897616621d2c4a90b310e2e256859886d312842cc42f3896a166213cc2790b310af614182bc8033126c2588018853f0da42ae41cf87da0dec0e7429987be111c1d2425984ee078412c41b587e202ac17840e387ce096c0da842d095a006600c80d18b2a023603d85a480a31ac41f585750dae0ac4154823f006719a40ff40198b2a000c2cc85a5074e108c04685930ade151c2b884d70a0614842b2861100a2168c1f780330842020414c85ed0e7a082c00c80eb052a0a7c071858f020e186c26686eb07160bcc36680d0874f01442d185a507de166413485df045e0ebc0198347864a166a028c59900060e9c21183470c7e17f402843a78b32159c2fb863e868f025c001842304d216942ca800b064a1b3c2cd40518b3216942ca8703068e062c39c800b0b02063402884cd0a42163439f873d064a167c08383638b360a8e165858e848f07ac0f28246816b063c05a423b879a1c02000c133087a000c31a821d0aee14142778611000106660fa855c821709b40cc40d58ae2159c28185f70e3101be060815b02561a6c34e80d4801b0fc41b182f7021601bc1828233014e00320a8c3f103a61b3c11d8248825b13441e2853102a20a8a002c26f050204b4002428f84e20a3a1d2c3ef0daa09121d1c447045a0a0c1a5439b89661a4a0a6c00302990e5e1c98038862b09a404e40958a06153404a4181830201e40dc40b9823202e20d8c32501e709fc01cc48f091a0ecc01c8075033a03cc0d781b085eb0a54244427b87da0da431e40db87da19fa04cc16105e90146281827b013208da002c00501b601420eec1dd062a09821cac3f50e5d05be32882a102dd0c661f481f50615097625c8318844b09c412e41f1844a07c21c8c3f500f505ae0b5859c806700cc2ce40d581aa167205ac0b50b390e2630e859c86c30f4c2ce43538d1e1672188c3110b950d3e306859c8227044c2ce40b981721672190c4150b3900f601e859c806300c42ce41cb8396167208bc1170b39099e133859c863f0ea42ce431d8642167218dc4e30b390c6632b859c862f1c342ce42fd8dc2167217dc63b0b390bd6309859c804b00942ce41cf839e1672178c6590b390b9635f859c85c30d842ce42c18c5e1672147c6390b390316062859c817f02fc2ce41e183c21672144c3970b390a161cd859c85070e442ce428185fa1672060c0c10b3909fe209859c84ef10642ce426f881a1672136c41b0b39098618e859c84bf0c6c2ce4259863e167212bc3190b39093e1ca859c84870c5c2ce422d85f616720fac2f50b39078e18881e283d30c4420f40538306110c2b285710a4213bc099805283930f5c1e684b30a890716264823682d30f9c217414d88860002091c1770df503a60e481c50246066a068c0030459032e24f80d0816f126c31e408f887a0fec05b858108b61174103817d026e052c02e851909de05a40b38285011e0cec267405d82fa04dc1fd814b029a10f422d845d040e1d040dc80e9074e032c013805d0bc20f141de40b782fa04dc1fd85210a1a143c3a081b90296059c02d80e9004e032c27880b6839b19c40ff4043886e155c0218576830b074c314416f8bce117a06ac0d507a503be150804681170b0436f400b80161672000c0ef031e1c9432f847f0116)))) (q (q (ReplayFast.packedGroup 6 0x108c1fe832f04d205ac2cd40678ae2140c16b85f10b36025c0a8405d80b61684029859f00ba015a01bc2ad006e165400585a500a6167c02d85a104f6015a01bc59500161a0c2d280530b3e016c2d08003054e11bc239834d006e09a421185710a42140c03381ff057e01dc2c7837d02ea166c2c9810f020606040a540778006108c2b684e10ae21484084833d0bb601dc0bd82eb061e085c1a4406780b6168402980670b3d00de153859500161a0c2d280530b3e016c2d08037057e07fc033c37b00af0cbc2cd40378b2a002c2d282e905ce00dc10681ff00ae0f6c14980670111016e1c5805b0b2a002c1f3806982761c7a02dc13b00b501760bf80db054d016e1f3805b015a0f6c156824480b70e2c1f380530b3e05842c6832b01b1014e1d780530b4a00342ca82ad00b605cc2c9805d07ce01a40ae8161037e16442c6818f02760e24177802f043e166c32a86c080d3014c2d2800d0b2a017409d862280bb0ebc15685a10606166c02e806586661632030c3ef01f101761d780530b4a00342ca82ad0912163c181859b0b42016c0b9859300060b5c27d8611001a1654095844304460ee41c3832504ba01bc17582db0b21016e1d782ad08ea0dd432a806880a70ab402d837506ca07fc15f8053075e09e4173405386ea0d940ff82bf088a11ec1d783a10756123435884170b42014c2c8405b875e11141a740538b3e0fec1ba836503fe014c2b883150845014e2cf836f0b360ddc2c785030521009e09b817d087a023c0dc8741004e014c0b3805b01ce1782029c51109de14242bb805c80a301442d0404b872e1b52024c37104110056093858e8017002c00a80530b25005600a85a307de0034005807b084211ec0d983c10cda15c429085ed02f606242c88139009201942cd810d0305012622582d108e20d1436a401580f6002c21b800d07221a2a006c07b002a168c005866d001a15943088437071a062c024400d802a168c006807b001619b42b385f70cc215c4290804b037206340aa82c70b1a04d41b1859e809700542d1807b086e002c1c886a1053619b42b385f70cc2081c2b88521001a163c03c807d02aa186c2cf83510b360b2c163858c801b01ec00a85a3001619b42b885670a4217dc0068591031203fc0dc80790259003603d80150b46002c33685670bee19841af85710a4200342c68101020900360308593027200542d1807b001619b42b385f70cc20d34025859f0c6e166c21b83910d420a54006807184f214e2030c00b00a701ec029866c802b0a64156800b00f600542cd80710b3e19b404d858f00c2082a04dc07b001619b42b885030a420e442ed833d0316071404d823680e30ebc3604015855a00542cf83af069e0d341bb858f00f6002c051866d04f201c2105c0530b25080e22386550daa19f2005c2030b3e002c134807b04ca166c1f881d30d12082a132c07b064a002a105c26903c6177c1ff420380f60ca4005418380f6108423d81b305a606140c182690bbe08bc29c86d508da196a0c2c17f01b61b520c1c07b072219b417c80530406163a032c5a500f602041c8866d035615c42908503041606e40c581830b2605d42c7810700c90436040807b07220dbc00c81930cda06ac14a856f01fa151c13a83ba81571654210807b0b4a02ac065859e81df0dcc2c740ab821a16342ca80ef0212163c055873a81df0a8404081bb0a3617dc22f80ef069a163c0e98264821b09f42ca8081021a06ec28d85f70542117c1a68184860f0d5422f85f50b0204342c6815f032a164211fc23f0e210be621185710a42167c084873c85eb09ac1db42dd8666166a16dc2b3031e121a0a0c3eb074e050216cc07b0b290a362d1819b8262066a13bc3590d91095610981fe84a7192c2f741ed8a4207b20dbc0ab0b1d044e0898360825b06dc08386f5025909360dc81bb030e0ef2119c6630b1d0496092858e84370ac41cd417182e2163a10cc2a105b907e615080810be907de25c843283d305dc2c741df87d604ec21741dd87de0f7c223844900b209220a4c0a70291071e2d2801b0b2d036e22380da816b110c05a41a188760a5c35040bb845e09dc05d419d84f2101a0cac5030a42040c08780c3030e0192047c5190a0a146c2fb843d011e07e422d419380320c0a0a6c14d0be105fe200870a819b0304066403385620aa40194169878e0f4a006c3db04621b0c00686c6826b0c0409a414b82fe01920a4c2f90c61051e1f5827d06a5050609d842a81f30aa433540d982760e22066c15b03421a7424a8698815b12bc0b440958542117a038c571012a159a034c3ef0799015e2468491035e067407c8068808309e411182ee805308cc37e402384460ec200dc26b0d46168c0a5818f0b26052c00d818900460fec13582b7084615bc2a3807102f609ac04b85950b1a00a42cf832f0582166a014c173096602b409581c7014601dc2c782f505b5008e0a583fb04d6108c15b85650a6e036433c401b80e2052c0c98195056e09ac1fd84230aca15bc29b86110a8e0cd401184dd00360104299855907861b341c781f70436015a011c3fb04d6108c2b285370ade151c2b884f30c2201c40a58189056e0a3401180290d9a0f0c220843f04aa094c0a481df019a14940a084ca80530fec13584230ade151c2b285370ae213cc01441418432051c16c4029856e) (ReplayFast.packedGroup 6 0x163408c818d031e00d413c82ec80c3084c052401f830205fc00f404f84460f1c30f403b82a2068c0ca82e300ea0462018c14f029a07fa00ec01d02a212cc341816b032a0604294817f007e007a00ec4b300d200743778090803b00c403481a9036207a40b984b3005e07f400e8529007e0ee400f804f0076098405980bf035e024c138855b0635013e06282e1033e02ba00ec01d00e601b426a401d846201a41f7809d0e8600c413080b300d2013c00e81a9036205cc0178061035e09b40194061806209840598069035206c40f48173012609b40304093801a18ac054826b0b2217242e0814b0b590186018826108920fbc049404f8592099a01dc1e503d60182018c28300d206a40d881e902e600341d080c706ea1194234804f04d209c407a80fb00620364079403184da00c439a824900b2088401d83e5048605640de815681f707540e640f58506031c1ba804f03fe079c338409d801a03d4138809c81eb01bc03481a9036207a40b9800d025a177c06cc4930153000c21185e50151031e03484b301230fbc0ee846e80d306c4259846d05620aa40488069057a07fa048c11b01f501a60d881e902e6024406c80690da9024606382a905620a040ff828300d20244130825f03d608ea063c2a9036211ac23681e902e612cc02c823d050601a415e80f5048e036404882608127031c1408092836b092c21141af8ba216cc2c9814b0b7d031e01980c68197032c0d78224836312cc36d41ad87de1b8a0d4c4b3060500ee01d84d500e606a2009c1f303de004c114409d81960894039809d035906be03981ac810f026c043417782ee06520d6c47b059906a623d82ce834f11ec1cf41a5892e16920d1c48d0b49065624785a4831f0c3c2d2418d858a16920c5c3a50b4906261b485a4830b0a142d24183835216920c0c1a70b4905fe0d285a482fb06b42d24179834616920bbc3990b4905d61c985a482d7093c2d24169894e16920b3c49b0b49055625185a482a309fc2d2414f889e16920a6c44d0b4904fe20b85a4821f11442d2405b87de016a002c13f0009043621281fa809307d4024410388aa08e2073c3ef0435014e0ad8052817304ac0b440b783d2040a055c26d062d01a61b283a2801f108400785a501560da41f48068815702dc2d181b3015502de05b823105521c8a05bc421001e169405b84990d6609ec0ff40b78842003c2d284990d6606140ff846d05ee08fc326407d855607fa03cc2bf0b49014615281fe807300e402885a104fa0272028c2a900a201e403e803c80a3002c2d2842107de02dc073859e80730fbc01c81ff01720ac423780190b3e01442d080e7865e0ca41fe810d0b3500e601c80e681e7049c2d040e780f616942d0827d0c9900e601c800b0b4900e6073814d0b3e0e4c00c81b3036203cc01c859b021e16320a6c2d500ad04ce1e585a481e30fc40ce827903a619a40ff80f107c204ca0a5c5ff0a0e1c9204fc09f04ed04e6201834a81eb046c07a83b503ca098209bc131029904ce1f882ab0ce5030e2e3812d0bae115c17f8729026206542c080c30a5e17ac38a412d805e168207dc289076502be05780fa82530c9419685ae824f00bc2cf4123845e09c405040c38a3a15f4061835702aa061c16f408d82c20232090c15d03bd03a6099843d04ed03461fc835d05e9032e117828e811b036c074406380c60aea017c4210196034401784b9011a05840c8402f87d6049c04681610972048c06583a104fa0bf438f81210b361abc094814f0b26063c017412182420232094c28d0b49049e04681610b19048e1df808d0842032c2d2807b0b2a058409181910b35048e04684210196169403d859502c216341f583bf02760c9c1c4408d811a165413e81f6811b032c210808c824305742c8411d81020c1a082c4470209044e10882130481016e02d858e821f04a42c74087810e163a074c0e90b1d0016002858e821b06d42c741058246163a081c1c90b1d04060e5858e81f3075c2c740e181c20e0a073c36d0b1d037e1b5858e81bb03841c240db823a163a06cc0e101b903361bf858e81730e042c740af81c2037a056c0e102f1026e1b3858e811f0de42c7407d86ee163a03cc37d0b1d01de057858e80cf04842c74065801a168a02ec3d700b90096136802480bb00cc02e80650b410176033859f0802166c1e7805100ba0cc42c640678066019411a85a080cb1644222800d0406071a02ec1610859016e0bb81230cc900ce01285a100a200cc17e4051893212bc2d2803780161652019c0250b4200cc2ca83e704c500ce01b859b00660c9c2c64037801600dc0128050806f167c019832b0b1900ce01285a102be00cc12d85a4806700942d083e7001616542578262804b00942ca80370b36074c02d80330b3d00de01b806480b70fcc01bc025006e16540ad805303a600cc025c3290b3d00ce1f784b300660c0a01bc0250b2a166c192806f006d00f602b859e806f0cbc2cf4025806e002c2d28445004a167c194832f0b3600a616080290641009600585a5088a126c01e859b064a0bec01280b9035d00f600585a5093611140d9836f00960c0a01bc00b0b4a10842c683fd06660cb42cf803d0b35003601b83a905e616940068594806f0fbc01b4053819a044a01bc2ad00ba00dc0b9859302ee163c02d85a10006014c2cf80670652)) (q (ReplayFast.packedGroup 6 0x203ec1f5000101ee160800080f30b9400040738e220002037c2f1000101b618c800080d70644000406781f20002032c2a300010026004800080c70ce4000405d83a2000202dc6310001015e06b800080ab08cc0004053861a0002028c66f0001013e06f8000809b0c2c0004041814e000201ec0cd000100ee0ec8000805b076c000402b860a0002012c3090001008e17b8000804303bc000401f86de000200ec1d30001006e1f880008033014c0004017800207d40cc81010099002e07880018002002a00ac15d028d000600a800105b2005c2d0400b8076164400a800105b20074005802d0032168c25781e9035a041402e80228033006400e801500020b6400585d903d201ac00f40198002005400582d9003209bc02080e30b45006600085a08017166c00a800100161c0c2c085030bfe1684000801505b201040a34001802a000401b8019003a009401980b700950066005859b0032177c19980210b19006600580150d46168a000c015006e0074000805d00b6006401e4001801600541fa801d0b3616442d1801b026210dc15086a30b2e058c0008269064a08bc308859301760c7c065817102f60f8c0b6855a802f10440ae811e8017005c079859b0662002a00bc2dd0017163400a800b00ca00ac2ca804f003a005c00a859b045615dc2c0850300a202342d040518a0a18442778015003a164c09b8590809f168420883a7024100ae02b80178b1a005401b81270b42167c1e3801d00ce0054032843707ea09e405c804f002e0d341c382b30b1100861928116803b166c010832f0039008600a807b0b2a00742cd85a1004210dc028402180aa005403d85950b4200ac01040558b360cc400e402b80560072028c0a30d0a0c8c2c081470a0605740b085ef0662169a026c31b0126096407b81a68043051c17e8161095e16d200ec59b01e60054051801d064a18dc19985810a0617bc01080a30be2164c2c6810b0b21007600e8064804300dc00a401d81e600742cf859b0146005438185810a0617bc19983250b2200dc037858c803b00542cd80f3004200dc2d183250039008601e80f2803f06c42eb40158b3600541998050802b013400a80210b360c9400f803c808301042c6401f82d6049400f40158b360144199805500a200ec01080150b360cbc2cf806d07ba043c031406d82d6054403081810a52007a031c16b003e0c6c09585ad0b6a03442d4405580a200ec010801d00790146036804d8b1a00ec01085a102aa0fac04c404182c2168201dc3470b3604b4128402b8646166a010c5950042014400a859b009a0cbc2cf802b0076168a015c04d0b3600842cf802b0146059c34185ef0bd60c9428e804102f60152026c02100a200542cd80a30b4203cc3588109009a057c08f404d84a6164201dc03b0b220c940b580c100060c742ef80d5084500ee14881310bd60c4c28e857d053a0a5c15a839c805700fc2c8402782a208b40c2825e8043165401d85a30b2a014400a859b00e6167c079832502d6019c064800300421644060831d0bbe165c013842280430c940b5802b069a0d441ad8301076a17bc10b85eb0afa0a841fd8081036a09ac37f865d0a62132c276853f0042152c10c82bb00c61b4c0c3861880431bfc16180810542148426b85ed0da606ec0888021009900ae1fd81f9012a16042be857f0a42183c2a385ed0da6108c0bd80eb04d217840a8802b04320acc0d2820f006101ce2cd832f0b2a00542cd832302a2168408f82a1023901b6052859a80830544036403f827e00ca01dc6830071009e09a816e80471c9c0ff401580460054013859b065e167c1928084804f163416e80238b4200543588140802b00342cd8051007e009c2c88015027e0cbc192859f02d60304055813304be09e401183d107c2044c06e4015865e167c192813301560052013c5a30b2a01042ca803f0b460144064859b065e167c01381330b260c9401d40418b360a442f5857d0a3a028c1ae80ff056a117c22d81c308760814139824c807f003403c403b821e088c0a8816b00e600fc01d81a30cea010203cc05100f216842c881890d62057c0ef4079828a166c03c80f3031204ec1f583230711005e111801707a501e62ec80c30b7d01d609f80bd00e901462c680870b35005613c8223002a0f5402882e6802b01e403e8014810f0ccc052406b8662166a016c3ef07d6176200ac041044601ac0448079005a00540ba81ff00b2023c10a4015810e00540ff40a5866203ca01fc10f030605da00fc169007e18b400f408381020a840b7826b0106068435081b50872027610084c281370e9c0b0828a802f005c17340858256062c042409386820cfc18d409188921bb2042c16b077218b4113801e80eb05f40a9407382d60ee200fc151003e00c4030406d82d60652034c257067e0432030c16b02d2065202ac5ed001900d608a80ca802f00d401b80f1044600d4096834d052a10dc22c858109ee15dc30886b504d20a941fa8213001a0e841e386a7067603f4092811b025218ac06e808501ca087419b82ed00aa005c1e482b3050e034a01ac2a5006a0eb411181330d4d00d61528061044604cc12a83b9006a04bc294801f031a063a01ac03500d20cb409640698266026c1a1812d069a0a540068151032a05ec19985d30b860ae42ee4035844604cc1dc82230266) (q (ReplayFast.packedGroup 5 0x2ac2cb4001800a00042d040058b2a001400680030012001c2d0804b0005001e00e8005012a12cc00f80e700e6024400a4005800e00141d3809b00d50016003800b000a167c19a85a0800b000c00380ab03c6163413c80a500c600440024007800e000c004c0090156078a004c00904fa0074017801302c2047c35280ec800f168c05580070b42000c00e82a10622177c21185710ace140c2fb858d002e0cd438b859f012e0152003c5a10006029400e80ab03c60c442ef8019028a056c007801b0b3e04ac0f880570b2e001c09e8021027e01d40224021854206cc21b855701160adc2bb857f0a86010c308854700be01fc02981c080370ca400140198006177c00e82a10622108c2b885670a0617dc2c881310286117c04b834d0049005e27e858c802b008c0ff400f82b6029406d80a900ae033c02d80b1000e02f41ec8044800b1cd40504003800601040028003095e0bf2002c003008200140aa82fc800b000c02080150b2204c42d1842101e610dc00c834d002e163404f800f007a013c2c981ff08aa001200cc00300f2025c1378041028200542d1819b0b21005e137801b00fa02640b0840500d210c2002c01704de006c03e8171000a001c08181fe802f00b403b806c801f09bc03e85e9016a15da001c017005600fc2d0802b002e09b400d807d001e00642ca80210b1a0cd42cf816b04ae002c00181ed0ae2108c0f085de8043168c0158017012600a40b5810f0b3e00ec2c9809701d1006613681790032163419a859f02d205ac03080490061003e00780a300420ff42cf400f8056005c03e80c1005202a4013814f001d00ae00b826d0066168400b802b006e00642c68335006b002c2cf402b81460d342d1839504d200d42ef4017802e01f40428088802f168c2d08457002e013403d802b0b21010600085948057025c2f785e30ace000c015842307fa09a4046859e805717ac2be807d00a2010439a800b00e2167c14a8046802f01ec0268017011e00aa026c5910b4204c4001807b012e0174026402b815201f400d8067005601640a681850272009a02ec0ab0bbd00d601a805c809b19e4211403b80fa006c037804d067e00ec0704053815a05940cb40178b46005c03d8097015e014c2c840af8b22066c0054053886e04c413b859e802f168c2d080a3002e00f402781ff011e177c351400f80b207fc01e80528003003c000402980520002055c123000101de03b8000815306dc000404980920002038c071000102860508000814f064c00040a582920002051c19900010256200800081270abc000408f833a0002046c4090001022614f8000810f0b540004085839e) (ReplayFast.packedGroup 2 0x600040028329006900160018001000a168c194859f014e021c36a400580060014000800707ee020415083290156177c2cb868b034206ac0da816f0872041c04e4007800600041948035000a001c2d180950071001e00180010652000c000800507ee167c032858d0106)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2456595 : (runProg 5 (evenMask 217) (s2456595,get4 s2456595 0) p2456595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h14 h26 h28 h30 h52 h58 h64 h76 h100
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3895 u12 12) u76 76)
  have u67 := (R (R Z3896 u12 12) u76 76)
  have u33 := (R (R Z3946 u12 12) u76 76)
  have u97 := (R (R Z3947 u12 12) u76 76)
  have u39 := (R (R Z3949 u12 12) u76 76)
  have u103 := (R (R Z3950 u12 12) u76 76)
  have u106 := (R (R (R Z3951 u12 12) u42 42) u76 76)
  have good : Claims4 f s2456595 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),(R u37 Z1908 37),(R u57 Z3012 57),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33)⟩,⟨(R u14 Z774 14),Z2276,(R Z3234 u64 64),(R u14 Z774 14)⟩,⟨Z1187,(R u52 Z2554 52),Z3568,Z1187⟩,⟨Z1556,Z2799,Z3879,Z1556⟩⟩,⟨⟨(R u7 Z337 7),Z2053,Z3052,(R u7 Z337 7)⟩,⟨(R u26 Z879 26),(R u14 Z2345 14),Z3296,(R u26 Z879 26)⟩,⟨Z1221,(R Z2645 u116 116),Z3619,Z1221⟩,⟨Z1585,Z2859,(R (R Z3957 u12 12) u76 76),Z1585⟩⟩,⟨⟨Z512,(R u106 Z2164 106),(R u57 Z3117 57),Z512⟩,⟨Z952,Z2414,Z3315,Z952⟩,⟨(R u121 Z1280 121),(R u101 Z2732 101),Z3756,(R u121 Z1280 121)⟩,⟨Z1653,(R u57 Z2923 57),Z4057,Z1653⟩⟩,⟨⟨(R u7 Z714 7),Z2219,Z3186,(R u7 Z714 7)⟩,⟨Z1076,(R Z2461 u64 64),Z3385,Z1076⟩,⟨Z1438,Z2776,Z3853,Z1438⟩,⟨(R u100 Z1799 100),(R u121 Z2942 121),(R u100 Z1799 100),(R u100 Z1799 100)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 Z1932 101),Z3024,(R u65 Z64 65)⟩,⟨(R (R Z805 u76 76) u78 78),(R u101 Z2304 101),Z3245,(R (R Z805 u76 76) u78 78)⟩,⟨Z1197,(R Z2590 u116 116),Z3575,Z1197⟩,⟨Z1560,Z2811,Z3883,Z1560⟩⟩,⟨⟨(R u7 Z343 7),(R Z2061 u103 103),Z3097,(R u7 Z343 7)⟩,⟨Z902,(R u106 Z2361 106),Z3300,Z902⟩,⟨Z1225,(R u52 Z2652 52),Z3661,Z1225⟩,⟨Z1594,(R Z2883 u64 64),Z3983,Z1594⟩⟩,⟨⟨Z538,(R u106 (R Z2168 u74 74) 106),(R u121 Z3137 121),Z538⟩,⟨Z970,Z2421,Z3321,Z970⟩,⟨Z1358,(R u101 Z2740 101),Z3763,Z1358⟩,⟨Z1658,(R u57 Z2928 57),Z4141,Z1658⟩⟩,⟨⟨(R u71 Z739 71),Z2223,Z3202,(R u71 Z739 71)⟩,⟨(R u7 Z1135 7),Z2484,Z3424,(R u7 Z1135 7)⟩,⟨(R Z1470 u30 30),Z2784,Z3860,(R Z1470 u30 30)⟩,⟨(R u100 Z1848 100),(R u121 Z2974 121),(R u100 Z1848 100),(R u100 Z1848 100)⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),(R u101 Z1937 101),(R u121 Z3029 121),(R u100 Z183 100)⟩,⟨(R u65 Z849 65),(R u101 Z2313 101),Z3260,(R u65 Z849 65)⟩,⟨Z1205,Z2594,Z3593,Z1205⟩,⟨Z1568,Z2833,(R (R Z3943 u12 12) u76 76),Z1568⟩⟩,⟨⟨(R u71 Z366 71),(R u121 (R u106 Z2096 106) 121),(R Z3102 u116 116),(R u71 Z366 71)⟩,⟨(R Z915 u90 90),(R u106 Z2372 106),Z3304,(R Z915 u90 90)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u52 Z2660 52),Z3670,(R u57 (R u26 Z1239 26) 57)⟩,⟨Z1600,(R Z2906 u116 116),Z3995,Z1600⟩⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z2183,(R u121 Z3144 121),(R (R Z647 u69 69) u78 78)⟩,⟨(R Z1019 u116 116),(R Z2434 u103 103),Z3328,(R Z1019 u116 116)⟩,⟨Z1375,Z2758,Z3780,Z1375⟩,⟨(R u100 Z1751 100),(R u121 Z2932 121),Z4155,(R u100 Z1751 100)⟩⟩,⟨⟨(R u71 Z748 71),(R u106 (R u100 Z2251 100) 106),Z3206,(R u71 Z748 71)⟩,⟨(R u7 Z1149 7),(R u57 Z2490 57),Z3501,(R u7 Z1149 7)⟩,⟨Z1528,Z2791,Z3864,Z1528⟩,⟨(R (R u100 Z1867 100) u116 116),(R u121 (R u106 Z2980 106) 121),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z2026,(R u121 Z3039 121),(R (R Z270 u2 2) u5 5)⟩,⟨(R u26 Z866 26),(R u14 Z2333 14),Z3291,(R u26 Z866 26)⟩,⟨Z1215,(R Z2641 u116 116),Z3614,Z1215⟩,⟨Z1580,Z2841,(R (R Z3953 u12 12) u76 76),Z1580⟩⟩,⟨⟨(R u71 Z370 71),(R u121 Z2109 121),(R u57 Z3110 57),(R u71 Z370 71)⟩,⟨Z945,Z2392,Z3308,Z945⟩,⟨(R u121 Z1274 121),(R u37 Z2703 37),Z3722,(R u121 Z1274 121)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2910 u116 116),Z4011,(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z2201,(R (R Z3179 u58 58) u64 64),(R (R u14 Z676 14) u30 30)⟩,⟨(R Z1046 u5 5),(R Z2456 u64 64),Z3341,(R Z1046 u5 5)⟩,⟨Z1393,Z2768,Z3824,Z1393⟩,⟨(R u106 Z1755 106),(R u121 Z2936 121),Z4165,(R u106 Z1755 106)⟩⟩,⟨⟨(R u14 Z761 14),(R u106 (R u100 Z2260 100) 106),Z3210,(R u14 Z761 14)⟩,⟨(R u71 Z1175 71),(R u121 Z2523 121),Z3545,(R u71 Z1175 71)⟩,⟨(R (R Z1551 u78 78) u90 90),Z2795,Z3874,(R (R Z1551 u78 78) u90 90)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z3002 57),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u37 Z1909 37),(R u57 Z3013 57),(R u65 Z21 65)⟩,⟨Z778,(R u37 Z2278 37),(R Z3235 u64 64),Z778⟩,⟨Z1191,(R Z2566 u58 58),Z3570,Z1191⟩,⟨Z1557,Z2803,Z3880,Z1557⟩⟩,⟨⟨(R u7 Z339 7),(R u100 Z2054 100),(R (R (R Z3075 u28 28) u58 58) u64 64),(R u7 Z339 7)⟩,⟨(R u26 Z882 26),(R u14 Z2349 14),Z3297,(R u26 Z882 26)⟩,⟨Z1222,(R u52 Z2648 52),Z3620,Z1222⟩,⟨Z1586,Z2863,(R (R Z3958 u12 12) u76 76),Z1586⟩⟩,⟨⟨(R (R (R Z515 u3 3) u9 9) u12 12),(R u106 (R Z2165 u74 74) 106),(R u57 Z3118 57),(R (R (R Z515 u3 3) u9 9) u12 12)⟩,⟨Z958,Z2415,Z3318,Z958⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R u101 Z2734 101),Z3759,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z1654,(R u57 Z2924 57),Z4073,Z1654⟩⟩,⟨⟨(R u7 Z723 7),Z2220,Z3192,(R u7 Z723 7)⟩,⟨Z1088,Z2463,Z3386,Z1088⟩,⟨(R (R Z1446 u76 76) u90 90),Z2780,Z3854,(R (R Z1446 u76 76) u90 90)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),(R u121 Z2943 121),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z1933 101),(R u121 Z3026 121),(R u65 Z65 65)⟩,⟨(R u1 Z814 1),(R u101 Z2307 101),Z3246,(R u1 Z814 1)⟩,⟨Z1199,(R Z2591 u116 116),Z3578,Z1199⟩,⟨Z1562,Z2817,Z3886,Z1562⟩⟩,⟨⟨(R u7 Z344 7),Z2064,(R Z3099 u116 116),(R u7 Z344 7)⟩,⟨Z903,(R u106 Z2366 106),Z3301,Z903⟩,⟨Z1226,(R u52 Z2654 52),Z3663,Z1226⟩,⟨Z1595,Z2888,Z3984,Z1595⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R u106 (R Z2169 u74 74) 106),(R u121 Z3138 121),(R (R Z541 u67 67) u76 76)⟩,⟨(R u52 Z977 52),(R Z2430 u103 103),Z3322,(R u52 Z977 52)⟩,⟨(R Z1363 u28 28),Z2748,Z3764,(R Z1363 u28 28)⟩,⟨Z1712,(R (R u57 Z2929 57) u58 58),Z4142,Z1712⟩⟩,⟨⟨(R u71 Z740 71),Z2229,Z3203,(R u71 Z740 71)⟩,⟨(R u7 Z1137 7),Z2485,Z3446,(R u7 Z1137 7)⟩,⟨Z1495,Z2786,Z3861,Z1495⟩,⟨(R u100 Z1849 100),(R u121 (R u106 Z2975 106) 121),(R u100 Z1849 100),(R u100 Z1849 100)⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),(R u101 Z1939 101),(R u121 Z3036 121),(R u100 Z186 100)⟩,⟨(R u65 Z851 65),Z2325,Z3261,(R u65 Z851 65)⟩,⟨Z1209,Z2607,Z3596,Z1209⟩,⟨Z1571,Z2834,(R (R Z3944 u12 12) u76 76),Z1571⟩⟩,⟨⟨(R u71 Z367 71),(R u121 (R u106 Z2100 106) 121),(R Z3103 u116 116),(R u71 Z367 71)⟩,⟨Z917,Z2382,Z3305,Z917⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u52 Z2662 52),Z3689,(R u57 (R u26 Z1242 26) 57)⟩,⟨Z1606,(R Z2907 u116 116),Z3996,Z1606⟩⟩,⟨⟨(R u14 (R u10 Z653 10) 14),Z2191,(R u121 Z3149 121),(R u14 (R u10 Z653 10) 14)⟩,⟨(R Z1020 u116 116),Z2435,Z3331,(R Z1020 u116 116)⟩,⟨Z1389,Z2762,Z3816,Z1389⟩,⟨(R u106 (R u100 Z1752 100) 106),(R u121 Z2933 121),Z4156,(R u106 (R u100 Z1752 100) 106)⟩⟩,⟨⟨(R u71 Z749 71),(R u106 Z2252 106),Z3207,(R u71 Z749 71)⟩,⟨(R u71 Z1163 71),(R u57 Z2499 57),Z3515,(R u71 Z1163 71)⟩,⟨Z1530,Z2792,Z3866,Z1530⟩,⟨(R (R u100 Z1868 100) u116 116),Z2999,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z2034 u36 36) u39 39),(R u121 Z3040 121),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u26 Z869 26),(R u14 Z2339 14),Z3292,(R u26 Z869 26)⟩,⟨Z1217,(R Z2642 u116 116),Z3615,Z1217⟩,⟨Z1581,Z2843,(R (R Z3954 u12 12) u76 76),Z1581⟩⟩,⟨⟨(R u65 Z424 65),(R u106 Z2145 106),(R u57 Z3111 57),(R u65 Z424 65)⟩,⟨Z947,(R Z2408 u39 39),Z3309,Z947⟩,⟨(R u121 Z1276 121),(R u37 Z2710 37),Z3726,(R u121 Z1276 121)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2911 u116 116),Z4013,(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z2205,(R (R (R Z3180 u30 30) u58 58) u64 64),(R u7 Z707 7)⟩,⟨Z1054,(R Z2458 u64 64),Z3372,Z1054⟩,⟨Z1425,Z2770,Z3829,Z1425⟩,⟨(R u106 Z1758 106),(R u121 Z2937 121),(R u106 Z1758 106),(R u106 Z1758 106)⟩⟩,⟨⟨Z768,(R u106 Z2261 106),Z3211,Z768⟩,⟨Z1177,(R u121 Z2525 121),Z3563,Z1177⟩,⟨Z1553,Z2796,Z3875,Z1553⟩,⟨(R u101 Z1891 101),(R u57 Z3003 57),(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u37 Z1910 37),(R u57 Z3014 57),(R u65 Z31 65)⟩,⟨Z794,(R u37 Z2285 37),(R Z3236 u64 64),Z794⟩,⟨Z1193,(R Z2588 u116 116),Z3572,Z1193⟩,⟨Z1558,Z2804,Z3881,Z1558⟩⟩,⟨⟨(R u7 Z341 7),(R u100 Z2056 100),Z3084,(R u7 Z341 7)⟩,⟨Z891,(R u106 Z2356 106),Z3298,Z891⟩,⟨Z1223,(R u52 Z2649 52),Z3644,Z1223⟩,⟨Z1588,(R u52 Z2866 52),(R (R Z3959 u12 12) u76 76),Z1588⟩⟩,⟨⟨Z531,(R u106 (R Z2166 u74 74) 106),(R u121 Z3132 121),Z531⟩,⟨Z961,Z2418,Z3319,Z961⟩,⟨Z1341,(R u101 Z2736 101),Z3760,Z1341⟩,⟨Z1655,(R u57 Z2925 57),Z4075,Z1655⟩⟩,⟨⟨(R u7 Z725 7),Z2221,Z3193,(R u7 Z725 7)⟩,⟨(R Z1102 u30 30),Z2469,Z3388,(R Z1102 u30 30)⟩,⟨Z1447,Z2781,Z3858,Z1447⟩,⟨(R u100 Z1845 100),(R u121 Z2945 121),(R u100 Z1845 100),(R u100 Z1845 100)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 Z1934 101),(R u121 Z3027 121),(R u65 Z71 65)⟩,⟨(R u1 Z817 1),(R u101 Z2310 101),Z3258,(R u1 Z817 1)⟩,⟨Z1200,Z2592,Z3579,Z1200⟩,⟨Z1563,Z2824,(R (R Z3940 u12 12) u76 76),Z1563⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z2086 u9 9) u33 33) u42 42),(R Z3100 u116 116),(R u71 Z362 71)⟩,⟨Z906,(R u106 Z2367 106),Z3302,Z906⟩,⟨Z1227,(R u52 Z2656 52),Z3665,Z1227⟩,⟨Z1597,Z2889,Z3991,Z1597⟩⟩,⟨⟨(R (R Z625 u5 5) u9 9),Z2170,(R u121 Z3142 121),(R (R Z625 u5 5) u9 9)⟩,⟨(R Z991 u28 28),(R Z2432 u103 103),Z3325,(R Z991 u28 28)⟩,⟨(R Z1364 u28 28),Z2753,Z3776,(R Z1364 u28 28)⟩,⟨(R u106 (R u100 Z1749 100) 106),(R u121 Z2930 121),Z4144,(R u106 (R u100 Z1749 100) 106)⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z2247 u12 12) u36 36) u42 42),Z3204,(R u71 Z742 71)⟩,⟨(R u7 Z1139 7),Z2486,Z3449,(R u7 Z1139 7)⟩,⟨Z1496,Z2788,Z3862,Z1496⟩,⟨(R u100 Z1853 100),(R u121 Z2977 121),(R u100 Z1853 100),(R u100 Z1853 100)⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z1957,(R u121 Z3037 121),(R (R Z188 u67 67) u76 76)⟩,⟨Z859,Z2329,Z3262,Z859⟩,⟨Z1212,Z2613,Z3610,Z1212⟩,⟨Z1572,Z2837,(R (R Z3945 u12 12) u76 76),Z1572⟩⟩,⟨⟨(R u71 Z368 71),(R u121 Z2102 121),(R Z3104 u116 116),(R u71 Z368 71)⟩,⟨Z926,Z2385,Z3306,Z926⟩,⟨(R u57 (R u26 Z1244 26) 57),(R u52 Z2665 52),Z3701,(R u57 (R u26 Z1244 26) 57)⟩,⟨Z1614,(R Z2908 u116 116),Z3997,Z1614⟩⟩,⟨⟨(R u14 (R u10 Z657 10) 14),Z2193,(R u121 Z3150 121),(R u14 (R u10 Z657 10) 14)⟩,⟨(R Z1021 u116 116),Z2442,Z3333,(R Z1021 u116 116)⟩,⟨Z1390,Z2764,Z3820,Z1390⟩,⟨(R u106 (R u100 Z1753 100) 106),(R u121 Z2934 121),Z4159,(R u106 (R u100 Z1753 100) 106)⟩⟩,⟨⟨(R u71 Z751 71),Z2255,Z3208,(R u71 Z751 71)⟩,⟨(R u71 Z1167 71),(R u121 Z2516 121),Z3524,(R u71 Z1167 71)⟩,⟨Z1535,Z2793,Z3868,Z1535⟩,⟨(R (R u100 Z1869 100) u116 116),(R u57 Z3000 57),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩⟩⟩,⟨⟨⟨(R u71 Z330 71),(R u100 Z2048 100),(R u121 Z3041 121),(R u71 Z330 71)⟩,⟨(R u26 Z873 26),Z2343,Z3293,(R u26 Z873 26)⟩,⟨Z1219,(R Z2643 u116 116),Z3616,Z1219⟩,⟨Z1582,Z2850,(R (R Z3955 u12 12) u76 76),Z1582⟩⟩,⟨⟨(R u65 Z428 65),(R u106 Z2148 106),(R u57 Z3112 57),(R u65 Z428 65)⟩,⟨Z948,Z2409,Z3310,Z948⟩,⟨(R u121 Z1277 121),(R u37 Z2716 37),Z3733,(R u121 Z1277 121)⟩,⟨Z1633,(R u57 Z2919 57),Z4034,Z1633⟩⟩,⟨⟨(R u7 Z710 7),Z2217,(R (R (R Z3181 u30 30) u58 58) u64 64),(R u7 Z710 7)⟩,⟨(R Z1070 u69 69),(R Z2459 u64 64),Z3382,(R Z1070 u69 69)⟩,⟨Z1427,Z2771,Z3830,Z1427⟩,⟨Z1765,(R u121 Z2939 121),Z1765,Z1765⟩⟩,⟨⟨(R u14 Z772 14),(R u106 (R u100 Z2263 100) 106),(R Z3232 u64 64),(R u14 Z772 14)⟩,⟨Z1182,(R u121 Z2529 121),Z3564,Z1182⟩,⟨Z1554,Z2797,Z3876,Z1554⟩,⟨(R u101 Z1901 101),(R u57 Z3010 57),(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u37 Z1913 37),(R u57 Z3015 57),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z804,Z2299,Z3237,Z804⟩,⟨Z1196,(R Z2589 u116 116),Z3574,Z1196⟩,⟨Z1559,Z2806,Z3882,Z1559⟩⟩,⟨⟨(R u7 Z342 7),Z2057,Z3091,(R u7 Z342 7)⟩,⟨Z894,Z2358,Z3299,Z894⟩,⟨Z1224,(R u52 Z2651 52),Z3645,Z1224⟩,⟨Z1589,(R u52 Z2872 52),Z3982,Z1589⟩⟩,⟨⟨Z535,(R u106 (R Z2167 u74 74) 106),(R u121 Z3136 121),Z535⟩,⟨(R Z964 u67 67),Z2420,Z3320,(R Z964 u67 67)⟩,⟨Z1353,(R u101 Z2738 101),Z3762,Z1353⟩,⟨Z1656,(R u57 Z2927 57),Z4076,Z1656⟩⟩,⟨⟨(R u71 Z733 71),Z2222,Z3198,(R u71 Z733 71)⟩,⟨(R u7 Z1132 7),Z2482,Z3390,(R u7 Z1132 7)⟩,⟨(R Z1469 u30 30),Z2783,Z3859,(R Z1469 u30 30)⟩,⟨(R u100 Z1846 100),(R u121 Z2973 121),(R u100 Z1846 100),(R u100 Z1846 100)⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),(R u101 Z1936 101),(R u121 Z3028 121),(R u100 Z180 100)⟩,⟨(R u1 Z823 1),(R u101 Z2311 101),Z3259,(R u1 Z823 1)⟩,⟨Z1202,(R Z2593 u116 116),Z3589,Z1202⟩,⟨Z1566,(R Z2829 u39 39),(R (R Z3941 u12 12) u76 76),Z1566⟩⟩,⟨⟨(R u71 Z365 71),(R u121 (R u106 Z2093 106) 121),Z3101,(R u71 Z365 71)⟩,⟨Z909,Z2369,Z3303,Z909⟩,⟨Z1228,(R u52 Z2658 52),Z3668,Z1228⟩,⟨Z1598,Z2894,Z3993,Z1598⟩⟩,⟨⟨Z644,Z2177,(R u121 Z3143 121),Z644⟩,⟨(R Z1018 u116 116),(R Z2433 u103 103),Z3327,(R Z1018 u116 116)⟩,⟨Z1372,Z2755,Z3778,Z1372⟩,⟨(R u100 Z1750 100),(R u121 Z2931 121),Z4154,(R u100 Z1750 100)⟩⟩,⟨⟨(R u71 Z745 71),(R u106 Z2250 106),Z3205,(R u71 Z745 71)⟩,⟨(R u7 Z1145 7),Z2487,Z3458,(R u7 Z1145 7)⟩,⟨Z1498,Z2790,Z3863,Z1498⟩,⟨(R (R u100 Z1865 100) u116 116),(R u121 (R u106 Z2978 106) 121),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩⟩⟩,⟨⟨⟨(R u14 Z267 14),Z2011,(R u121 Z3038 121),(R u14 Z267 14)⟩,⟨Z864,Z2332,Z3263,Z864⟩,⟨Z1213,Z2633,Z3613,Z1213⟩,⟨Z1574,Z2839,(R (R Z3952 u12 12) u76 76),Z1574⟩⟩,⟨⟨(R u71 Z369 71),(R u121 Z2106 121),(R u57 Z3106 57),(R u71 Z369 71)⟩,⟨(R Z940 u3 3),Z2388,Z3307,(R Z940 u3 3)⟩,⟨(R u57 Z1248 57),Z2700,Z3716,(R u57 Z1248 57)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z2909,Z4002,(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u14 (R u10 Z665 10) 14),Z2195,Z3158,(R u14 (R u10 Z665 10) 14)⟩,⟨(R Z1022 u116 116),Z2448,Z3339,(R Z1022 u116 116)⟩,⟨Z1391,Z2767,Z3823,Z1391⟩,⟨(R u100 Z1754 100),(R u121 Z2935 121),Z4162,(R u100 Z1754 100)⟩⟩,⟨⟨Z758,(R u100 Z2257 100),Z3209,Z758⟩,⟨(R u71 Z1174 71),(R u121 Z2519 121),Z3534,(R u71 Z1174 71)⟩,⟨Z1541,Z2794,Z3873,Z1541⟩,⟨(R u37 Z1876 37),(R u57 Z3001 57),(R u37 Z1876 37),(R u37 Z1876 37)⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z2051,Z3050,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u26 Z875 26),(R u14 Z2344 14),Z3295,(R u26 Z875 26)⟩,⟨Z1220,(R Z2644 u116 116),Z3618,Z1220⟩,⟨Z1584,(R Z2856 u103 103),(R (R Z3956 u12 12) u76 76),Z1584⟩⟩,⟨⟨Z493,(R u106 Z2154 106),(R u57 Z3116 57),Z493⟩,⟨Z950,Z2411,Z3314,Z950⟩,⟨(R u121 Z1279 121),(R u101 Z2729 101),Z3752,(R u121 Z1279 121)⟩,⟨Z1644,(R u57 Z2922 57),Z4047,Z1644⟩⟩,⟨⟨(R u7 Z713 7),Z2218,(R (R (R Z3184 u30 30) u58 58) u64 64),(R u7 Z713 7)⟩,⟨(R Z1074 u69 69),(R Z2460 u64 64),Z3384,(R Z1074 u69 69)⟩,⟨Z1429,Z2773,Z3833,Z1429⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),(R u121 Z2940 121),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39)⟩⟩,⟨⟨(R u14 Z773 14),(R u100 Z2266 100),(R Z3233 u64 64),(R u14 Z773 14)⟩,⟨Z1184,Z2541,Z3566,Z1184⟩,⟨Z1555,Z2798,Z3878,Z1555⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z3011 57),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2456595 ok2456595)
