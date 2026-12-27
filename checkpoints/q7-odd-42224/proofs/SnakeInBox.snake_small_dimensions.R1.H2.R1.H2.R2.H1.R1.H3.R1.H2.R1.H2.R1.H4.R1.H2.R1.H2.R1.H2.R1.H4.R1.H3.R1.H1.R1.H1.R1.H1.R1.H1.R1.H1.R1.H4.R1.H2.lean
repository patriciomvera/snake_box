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
private def s2472821 : Store4 := (node (node (node (node (node (lf 2113570) (lf 12953526441) (lf 62129722466349) (lf 3441023)) (node (lf 118757994446984) (lf 9445602264933595545776) (lf 2056437) (lf 139653412798566)) (node (lf 56628540153895) (lf 122609976533143) (lf 1711436586065690716) (lf 56628540153895)) (node (lf 16040583343) (lf 12986944728738600517664) (lf 3211543) (lf 16040583343))) (node (node (lf 11342585993) (lf 105565801365676) (lf 132507057627309) (lf 125355869110316)) (node (lf 12819112095) (lf 13356277897) (lf 16980549861) (lf 12819112095)) (node (lf 10920688686960707141640) (lf 16711950553) (lf 14093884496544365527102) (lf 10920688686960707141640)) (node (lf 106114751783081) (lf 15772475619) (lf 3359035) (lf 106114751783081))) (node (node (lf 3288604689) (lf 69823216672799) (lf 132507192058031) (lf 117660629778496)) (node (lf 15100813471) (lf 7315529805) (lf 17114783975) (lf 15100813471)) (node (lf 837765199746654370) (lf 6510321755) (lf 141304358969585) (lf 837765199746654370)) (node (lf 450611) (lf 135805189808295) (lf 3178833) (lf 450611))) (node (node (lf 152837887868951) (lf 140200551833759) (lf 132507191877809) (lf 131955757547606)) (node (lf 2751766563) (lf 132506252353741) (lf 8389615723) (lf 2751766563)) (node (lf 1433647) (lf 123710025195735) (lf 9482770506746634698944) (lf 1433647)) (node (lf 11437512780695877238806) (lf 1621357445350457384) (lf 3375481) (lf 11437512780695877238806)))) (node (node (node (lf 10872832132) (lf 1531963) (lf 110016382146554406048989228) (lf 105564391079976)) (node (lf 118759605141640) (lf 9445602263833815416992) (lf 2056439) (lf 138555109113976)) (node (lf 100617059377319) (lf 9076770979996205891734) (lf 208915598770268) (lf 100617059377319)) (node (lf 35737416622121) (lf 123710025212113) (lf 3244331) (lf 35737416622121))) (node (node (lf 5167751181) (lf 35738356244527) (lf 9298226494919463764140) (lf 1490998)) (node (lf 14966579355) (lf 118761216065732) (lf 8121147479) (lf 14966579355)) (node (lf 101716168335497) (lf 6241869851) (lf 141304358756543) (lf 101716168335497)) (node (lf 97318390276241) (lf 13134568224772871192612) (lf 3408193) (lf 97318390276241))) (node (node (lf 10805715081) (lf 140200686117051) (lf 1144046262788374702) (lf 138551351017536)) (node (lf 15101075617) (lf 15906513101) (lf 16577781943) (lf 15101075617)) (node (lf 1053944579064422562) (lf 8389369933) (lf 141304358904001) (lf 1053944579064422562)) (node (lf 12550856883) (lf 1108012517094375590) (lf 3318163) (lf 12550856883))) (node (node (lf 14429708439) (lf 35738356162593) (lf 1153054011731837104) (lf 125359358771296)) (node (lf 6778331173) (lf 16174948497) (lf 8523833435) (lf 6778331173)) (node (lf 7449468971) (lf 123710025162911) (lf 3227907) (lf 7449468971)) (node (lf 105015777091735) (lf 16040960235) (lf 3506553) (lf 105015777091735)))) (node (node (node (lf 11074117765) (lf 9224227824150620029098) (lf 139104127639781) (lf 125355600674856)) (node (lf 761883) (lf 15369543813) (lf 2056419) (lf 761883)) (node (lf 127005875298467) (lf 66526963769431) (lf 9445872513900345000124) (lf 127005875298467)) (node (lf 62126769446957) (lf 9445746397716005191888) (lf 3391797) (lf 62126769446957))) (node (node (lf 148437157003280) (lf 35738356211743) (lf 69826572574767) (lf 131953610063926)) (node (lf 1318945) (lf 118761216049288) (lf 8523800631) (lf 1318945)) (node (lf 828759099802173604) (lf 14832853147) (lf 9445881521099733975230) (lf 828759099802173604)) (node (lf 132503030833297) (lf 1099004218327990436) (lf 3522881) (lf 132503030833297))) (node (node (lf 14027071633) (lf 140200686117039) (lf 62129856946225) (lf 1884262)) (node (lf 2885984291) (lf 15906611405) (lf 1153058410315284696) (lf 2885984291)) (node (lf 103915728511147) (lf 138553297944780) (lf 141304224751809) (lf 103915728511147)) (node (lf 12550824083) (lf 6913040425) (lf 3457381) (lf 12550824083))) (node (node (lf 963870386419851410) (lf 106115691421873) (lf 1153054011597390000) (lf 126459138850916)) (node (lf 125905692565667) (lf 14698602707) (lf 16980599003) (lf 125905692565667)) (node (lf 11879702695) (lf 140202699612319) (lf 3416479) (lf 11879702695)) (node (lf 9076653869361651925142) (lf 9224444023324234498218) (lf 3375485) (lf 9076653869361651925142)))) (node (node (node (lf 9731907717) (lf 106115557187757) (lf 132507057823949) (lf 138549740404776)) (node (lf 2214846487) (lf 15503909063) (lf 1728691) (lf 2214846487)) (node (lf 1035927981531652258) (lf 1777879) (lf 2089087) (lf 1035927981531652258)) (node (lf 91882494582086001678942224) (lf 9445746396616225063072) (lf 3359031) (lf 91882494582086001678942224))) (node (node (lf 11678236816) (lf 69823216705591) (lf 132507192090855) (lf 117660227125306)) (node (lf 6509830161) (lf 1925325) (lf 17114800375) (lf 6509830161)) (node (lf 828759099802157192) (lf 16846119067) (lf 141304359002361) (lf 828759099802157192)) (node (lf 132504104607889) (lf 7449927719) (lf 3195211) (lf 132504104607889))) (node (node (lf 12013723795) (lf 140200551866551) (lf 13577312605488510795824) (lf 2080894)) (node (lf 11476983971) (lf 53331750395921) (lf 1153058410315055288) (lf 11476983971)) (node (lf 8707655931444491223180) (lf 69825498701911) (lf 141303956250817) (lf 8707655931444491223180)) (node (lf 34638307581975) (lf 8121098341) (lf 3309935) (lf 34638307581975))) (node (node (lf 12416376969) (lf 106115557105825) (lf 1007699) (lf 139653278580836)) (node (lf 774711505958748292) (lf 52232775720983) (lf 17114816699) (lf 774711505958748292)) (node (lf 12819226795) (lf 1144036915530088606) (lf 3211535) (lf 12819226795)) (node (lf 12953526455) (lf 68726792478765) (lf 3539325) (lf 12953526455))))) (node (node (node (node (lf 1204357) (lf 136902151184553) (lf 68726792429645) (lf 3539327)) (node (lf 118759605141654) (lf 9445602264933595545760) (lf 2007267) (lf 136355548954736)) (node (lf 10847144907794660253730) (lf 9076798002144061571270) (lf 208915598884972) (lf 10847144907794660253730)) (node (lf 8781505959783715651750) (lf 12986944728738600452128) (lf 3227943) (lf 8781505959783715651750))) (node (node (lf 1187977) (lf 138551150198956) (lf 139104127590605) (lf 131952938975276)) (node (lf 14966595743) (lf 14564335815) (lf 2023543) (lf 14966595743)) (node (lf 101716168335525) (lf 2040025) (lf 14093884494345342271550) (lf 101716168335525)) (node (lf 132503030849705) (lf 15504007331) (lf 3391803) (lf 132503030849705))) (node (node (lf 5436088337) (lf 106115691405495) (lf 140203907735727) (lf 125357211287616)) (node (lf 123708011454623) (lf 7315628109) (lf 17114783959) (lf 123708011454623)) (node (lf 1053937981860438178) (lf 8389369947) (lf 141304358969569) (lf 1053937981860438178)) (node (lf 483379) (lf 1108016365720846534) (lf 3359063) (lf 483379))) (node (node (lf 12282159251) (lf 7084410014100092207262) (lf 141303419347153) (lf 136353804124246)) (node (lf 3020202019) (lf 132505178579089) (lf 8389615707) (lf 3020202019)) (node (lf 3288719403) (lf 140202833862875) (lf 9482770504547611443392) (lf 3288719403)) (node (lf 11437512784544503480342) (lf 1925227) (lf 3408249) (lf 11437512784544503480342)))) (node (node (node (lf 9463472261) (lf 11585104751532957909034) (lf 132507057873125) (lf 1376296)) (node (lf 120409073868947) (lf 1613893) (lf 2023651) (lf 139654889193596)) (node (lf 127005338443943) (lf 9076798002144061472918) (lf 139104127525053) (lf 127005338443943)) (node (lf 62126769446959) (lf 141302345490641) (lf 3391789) (lf 62126769446959))) (node (node (lf 94567664820356) (lf 35738356244511) (lf 1957999) (lf 117659958689846)) (node (lf 12819095703) (lf 114362498449544) (lf 8121147447) (lf 12819095703)) (node (lf 101716705222821) (lf 6376087579) (lf 140203773386943) (lf 101716705222821)) (node (lf 132503030833321) (lf 1099008066820260036) (lf 3440961) (lf 132503030833321))) (node (node (lf 11879456905) (lf 106115691372719) (lf 1144045712696983726) (lf 1753174)) (node (lf 123708011454609) (lf 14832738501) (lf 16577650871) (lf 123708011454609)) (node (lf 1417261) (lf 139103322218715) (lf 141304358772929) (lf 1417261)) (node (lf 12282388643) (lf 1108016365720617126) (lf 3440993) (lf 12282388643))) (node (node (lf 14429905047) (lf 175926223028272) (lf 1085498367919390896) (lf 131956428636256)) (node (lf 6778363941) (lf 132506252353681) (lf 8523833403) (lf 6778363941)) (node (lf 7449468967) (lf 140202833862815) (lf 3252619) (lf 7449468967)) (node (lf 105015642742935) (lf 15906726115) (lf 3539321) (lf 105015642742935)))) (node (node (node (lf 13221601413) (lf 9224227824150620029082) (lf 130307900350637) (lf 126455112319016)) (node (lf 761889) (lf 125358017388676) (lf 2056371) (lf 761889)) (node (lf 127005875364007) (lf 15101272279) (lf 9445872513899808129212) (lf 127005875364007)) (node (lf 35737416572945) (lf 8302034753247350751392) (lf 3424565) (lf 35737416572945))) (node (node (lf 1302673) (lf 69823350956087) (lf 69826438324327) (lf 136351656640566)) (node (lf 4362346527) (lf 876621) (lf 7986798679) (lf 4362346527)) (node (lf 792726454291169416) (lf 14967070931) (lf 9445881521099197104318) (lf 792726454291169416)) (node (lf 106114751733905) (lf 9003074083391570215076) (lf 3547567) (lf 106114751733905))) (node (node (lf 14027202705) (lf 140200686117023) (lf 7584211025) (lf 1966192)) (node (lf 2886000675) (lf 14832738445) (lf 1153058410315284664) (lf 2886000675)) (node (lf 130304007577771) (lf 1826911) (lf 141304224686305) (lf 130304007577771)) (node (lf 20669939748) (lf 8121098343) (lf 3211625) (lf 20669939748))) (node (node (lf 10805764233) (lf 141300197744817) (lf 1007735) (lf 131956697071716)) (node (lf 95119098552453) (lf 14430134419) (lf 16980598971) (lf 95119098552453)) (node (lf 12819243183) (lf 140202699579551) (lf 3449251) (lf 12819243183)) (node (lf 9076626847213796245654) (lf 1941613) (lf 3391869) (lf 9076626847213796245654)))) (node (node (node (lf 11342520453) (lf 139101174472891) (lf 132507057823917) (lf 139649252048936)) (node (lf 6375596059) (lf 15436792007) (lf 9224480056518695862450) (lf 6375596059)) (node (lf 1384489) (lf 16711885015) (lf 14093884496544902529118) (lf 1384489)) (node (lf 97318524526761) (lf 15504023779) (lf 3408183) (lf 97318524526761))) (node (node (lf 1187857) (lf 69823216705583) (lf 140203907735787) (lf 125356808634426)) (node (lf 6510092321) (lf 1925339) (lf 16712130791) (lf 6510092321)) (node (lf 10994736881380318601250) (lf 9224371956933029675162) (lf 141304359002353) (lf 10994736881380318601250)) (node (lf 7084346957107568115856) (lf 61029808136231) (lf 3244363) (lf 7084346957107568115856))) (node (node (lf 14161207443) (lf 140200551866543) (lf 132507192107217) (lf 123159664394326)) (node (lf 12013854883) (lf 1513271052884082704) (lf 1153058410180837560) (lf 12013854883)) (node (lf 8707709976289488486540) (lf 69825498701855) (lf 141303956119745) (lf 8707709976289488486540)) (node (lf 11437260579116744491030) (lf 7584129065) (lf 3457393) (lf 11437260579116744491030))) (node (node (lf 14564139169) (lf 141300197728433) (lf 1007667) (lf 131956831289446)) (node (lf 1026915284114751620) (lf 103367511432038939215151174) (lf 16846250171) (lf 1026915284114751620)) (node (lf 16040452267) (lf 1843297) (lf 3244303) (lf 16040452267)) (node (lf 12416639145) (lf 68727060930661) (lf 3359103) (lf 12416639145))))) (node (node (node (node (lf 1335429) (lf 16711688377) (lf 68726792429613) (lf 100066832859176)) (node (lf 118759605059720) (lf 9445602264933595480224) (lf 2007251) (lf 138554572243056)) (node (lf 100616656707747) (lf 8191327264458147414166) (lf 208915598884956) (lf 100616656707747)) (node (lf 1450033) (lf 12986944728738332016672) (lf 3309863) (lf 1450033))) (node (node (lf 11342585993) (lf 1564735) (lf 139104127590573) (lf 102266795671606)) (node (lf 10671579287) (lf 14564253833) (lf 8523817079) (lf 10671579287)) (node (lf 92919941079177) (lf 1794139) (lf 141304358887647) (lf 92919941079177)) (node (lf 132504104607919) (lf 1876069) (lf 3522875) (lf 132504104607919))) (node (node (lf 5436219409) (lf 106115691405487) (lf 140203773485287) (lf 131954281152576)) (node (lf 12953329809) (lf 14027432133) (lf 17114783927) (lf 12953329809)) (node (lf 1053944579064430763) (lf 68725987057741) (lf 141304358969537) (lf 1053944579064430763)) (node (lf 417827) (lf 1108016365720846502) (lf 3408215) (lf 417827))) (node (node (lf 14429642899) (lf 9371810785588751483038) (lf 141303419347121) (lf 138552827412566)) (node (lf 6778298403) (lf 16175079633) (lf 8389615675) (lf 6778298403)) (node (lf 3288719399) (lf 123710025195679) (lf 3195139) (lf 3288719399)) (node (lf 101717107957927) (lf 7449976939) (lf 3424633) (lf 101717107957927)))) (node (node (node (lf 11074084997) (lf 11585104751532957909018) (lf 139104396091627) (lf 117659019165736)) (node (lf 270363) (lf 15369609413) (lf 2023635) (lf 270363)) (node (lf 127005875314855) (lf 9076798001593970114710) (lf 9445872513900345131228) (lf 127005875314855)) (node (lf 35737416605737) (lf 123709890961617) (lf 3178801) (lf 35737416605737))) (node (node (lf 112159850864772) (lf 69823350956091) (lf 69826572574827) (lf 123157516910646)) (node (lf 14966579351) (lf 118760544960648) (lf 8523800679) (lf 14966579351)) (node (lf 97318121808009) (lf 14967087323) (lf 9445881521099734106334) (lf 97318121808009)) (node (lf 106114751766673) (lf 1099008066820260004) (lf 3473729) (lf 106114751766673))) (node (node (lf 14026940553) (lf 106115691372703) (lf 1974385) (lf 1835104)) (node (lf 1008911880453079184) (lf 15906480325) (lf 2039929) (lf 1008911880453079184)) (node (lf 59926672416811) (lf 139103322218701) (lf 141304224751857) (lf 59926672416811)) (node (lf 12282388627) (lf 7584145509) (lf 3490145) (lf 12282388627))) (node (node (lf 118209782145171) (lf 175926223028256) (lf 9445818464107209818288) (lf 138553498501216)) (node (lf 95119098552483) (lf 1080987069898653840) (lf 17114833147) (lf 95119098552483)) (node (lf 7449600047) (lf 140202699612375) (lf 3326211) (lf 7449600047)) (node (lf 7010591510958326464662) (lf 16846266603) (lf 3187075) (lf 7010591510958326464662)))) (node (node (node (lf 13221798021) (lf 9224218816401005428890) (lf 139104127639725) (lf 131952670539816)) (node (lf 1302559) (lf 1630279) (lf 1859795) (lf 1302559)) (node (lf 819750800968704162) (lf 15101272279) (lf 9335178535360133824700) (lf 819750800968704162)) (node (lf 62126769446953) (lf 9445746397716005191840) (lf 3473717) (lf 62126769446953))) (node (node (lf 1433745) (lf 69823350956079) (lf 69826438291503) (lf 138550679928886)) (node (lf 53330676293663) (lf 181426532859980) (lf 7986798647) (lf 53330676293663)) (node (lf 828755251310133384) (lf 16846151899) (lf 9445881518900173848766) (lf 828755251310133384)) (node (lf 132504104607913) (lf 1099008066820014244) (lf 3211591) (lf 132504104607913))) (node (node (lf 7674638256168252833928) (lf 105015911309487) (lf 7584210993) (lf 2031736)) (node (lf 11208532131) (lf 8707854109071898083468) (lf 9445854497302812229816) (lf 11208532131)) (node (lf 103915728511141) (lf 53332690034775) (lf 141304224686273) (lf 103915728511141)) (node (lf 1499191) (lf 7584145449) (lf 3309933) (lf 1499191))) (node (node (lf 12416458903) (lf 141300197744801) (lf 974899) (lf 136354743648356)) (node (lf 125905692598437) (lf 14698569875) (lf 17114816747) (lf 125905692598437)) (node (lf 16040468655) (lf 1008928926708973726) (lf 3547567) (lf 16040468655)) (node (lf 9076653869361651826838) (lf 68727060930667) (lf 3416479) (lf 9076653869361651826838)))) (node (node (node (lf 1122437) (lf 139100906021037) (lf 139104396091597) (lf 105564659515436)) (node (lf 6375596055) (lf 14027382981) (lf 16980582645) (lf 6375596055)) (node (lf 26940786663461) (lf 16711950553) (lf 14093884496544902529086) (lf 26940786663461)) (node (lf 106114751783085) (lf 15772459235) (lf 3424567) (lf 106114751783085))) (node (node (lf 2214731785) (lf 69823216705567) (lf 132507192090799) (lf 138550948364346)) (node (lf 53330676293649) (lf 15705260236) (lf 16712130775) (lf 53330676293649)) (node (lf 102815948431523) (lf 1810525) (lf 141304359002337) (lf 102815948431523)) (node (lf 8855301943827497320592) (lf 127008828350631) (lf 3293515) (lf 8855301943827497320592))) (node (node (lf 1237015) (lf 140200551866527) (lf 132507192107185) (lf 125358687682646)) (node (lf 8338730055520019054755) (lf 16174948557) (lf 2056315) (lf 8338730055520019054755)) (node (lf 8707709974640019669132) (lf 69825364451415) (lf 141303419248833) (lf 8707709974640019669132)) (node (lf 11437512784544503578662) (lf 8120999977) (lf 3482023) (lf 11437512784544503578662))) (node (node (lf 14564139145) (lf 141300197695649) (lf 679987) (lf 136354877866086)) (node (lf 1368103) (lf 103367511432038939215151126) (lf 16846119099) (lf 1368103)) (node (lf 12819226791) (lf 53332690018385) (lf 3293455) (lf 12819226791)) (node (lf 136901614297257) (lf 68727060930637) (lf 3383707) (lf 136901614297257))))) (node (node (node (node (lf 1335443) (lf 16711622825) (lf 68726792233005) (lf 102265856147496)) (node (lf 972878685320429704) (lf 9445602264933327044768) (lf 2007219) (lf 139654083887216)) (node (lf 127004935774371) (lf 9076798002144061571222) (lf 1711436586065690716) (lf 127004935774371)) (node (lf 35737416622125) (lf 12986944727638820388896) (lf 3522857) (lf 35737416622125))) (node (node (lf 1384585) (lf 35738356244535) (lf 130307497500845) (lf 105565330604086)) (node (lf 12819095707) (lf 14564237449) (lf 8121147495) (lf 12819095707)) (node (lf 97318121824393) (lf 6376104027) (lf 141304358887615) (lf 97318121824393)) (node (lf 106114751766697) (lf 7315693605) (lf 3375425) (lf 106114751766697))) (node (node (lf 10805715085) (lf 106115691405471) (lf 140203773452463) (lf 136352327729216)) (node (lf 15100813457) (lf 14832771277) (lf 16577781975) (lf 15100813457)) (node (lf 1053944578930204834) (lf 8389402717) (lf 141304358904033) (lf 1053944578930204834)) (node (lf 3959873587) (lf 1071983720075411622) (lf 3293535) (lf 3959873587))) (node (node (lf 12282224791) (lf 1581121) (lf 1153054011731837136) (lf 139652339056726)) (node (lf 3020234789) (lf 15101206673) (lf 8523833451) (lf 3020234789)) (node (lf 7449485359) (lf 140202833862871) (lf 3219847) (lf 7449485359)) (node (lf 105015777091751) (lf 7315742763) (lf 3449251) (lf 105015777091751)))) (node (node (node (lf 13221568645) (lf 105016045559979) (lf 132507057873069) (lf 123156577386536)) (node (lf 6241394715) (lf 13758931077) (lf 2023603) (lf 6241394715)) (node (lf 127005338427555) (lf 1777753) (lf 9445872513900345131196) (lf 127005338427555)) (node (lf 35737416605713) (lf 141302345375905) (lf 3375413) (lf 35737416605713))) (node (node (lf 112161729912964) (lf 35738356211759) (lf 69826572574823) (lf 125356540198966)) (node (lf 14966841503) (lf 118761216065672) (lf 8523800663) (lf 14966841503)) (node (lf 6789194545579406164104) (lf 14832853203) (lf 9445881521099734106302) (lf 6789194545579406164104)) (node (lf 132504104607917) (lf 1062975421309026468) (lf 3506497) (lf 132504104607917))) (node (node (lf 11879587985) (lf 140200686117047) (lf 7584211053) (lf 1867876)) (node (lf 2617548835) (lf 13758931085) (lf 206716307161176) (lf 2617548835)) (node (lf 11068532859376786292748) (lf 123160135155916) (lf 141304224751841) (lf 11068532859376786292748)) (node (lf 12550824099) (lf 8121016421) (lf 3514795) (lf 12550824099))) (node (node (lf 118209782210711) (lf 175926222913568) (lf 1153054011731607728) (lf 139653010145376)) (node (lf 125905424130211) (lf 6107619411) (lf 16980599019) (lf 125905424130211)) (node (lf 11879702699) (lf 122610245099679) (lf 3350935) (lf 11879702699)) (node (lf 9076653869361651925158) (lf 16040943787) (lf 3219847) (lf 9076653869361651925158)))) (node (node (node (lf 92918464454789) (lf 9224227823600260169882) (lf 139104396091621) (lf 136350717116456)) (node (lf 2214846491) (lf 21878325319) (lf 1859763) (lf 2214846491)) (node (lf 1035923583082487970) (lf 16711885015) (lf 9445872510601273245884) (lf 1035923583082487970)) (node (lf 62126769446929) (lf 9445746397715736690848) (lf 3522869) (lf 62126769446929))) (node (node (lf 1433759) (lf 69823350956063) (lf 13503521126143666995246) (lf 1523770)) (node (lf 4362346513) (lf 1794253) (lf 7986667575) (lf 4362346513)) (node (lf 828759099802173576) (lf 14698569883) (lf 9408965512754617893054) (lf 828759099802173576)) (node (lf 132503030800529) (lf 1892455) (lf 3227975) (lf 132503030800529))) (node (node (lf 10403111059) (lf 105015911309471) (lf 7584194609) (lf 2064508)) (node (lf 11476967587) (lf 1712209) (lf 1121531563521802424) (lf 11476967587)) (node (lf 8707709976289488486564) (lf 69825498701915) (lf 141303956250849) (lf 8707709976289488486564)) (node (lf 34638307680279) (lf 8121016361) (lf 3211631) (lf 34638307680279))) (node (node (lf 14563942551) (lf 106115557171377) (lf 1007715) (lf 138553766936676)) (node (lf 125905424130181) (lf 1761367) (lf 17114816731) (lf 125905424130181)) (node (lf 11745452199) (lf 1144037465621479582) (lf 3162383) (lf 11745452199)) (node (lf 106115288719529) (lf 68726792478821) (lf 3441021) (lf 106115288719529)))) (node (node (node (lf 11342520453) (lf 139101174472877) (lf 139104396091565) (lf 1409068)) (node (lf 10805829783) (lf 14564253893) (lf 16712114405) (lf 10805829783)) (node (lf 3288670247) (lf 1843417) (lf 14093884496544902398014) (lf 3288670247)) (node (lf 132503030849709) (lf 15369789603) (lf 3522871) (lf 132503030849709))) (node (node (lf 5435957257) (lf 69823216672815) (lf 140203907735783) (lf 1572928)) (node (lf 12953329823) (lf 6241787981) (lf 16712130743) (lf 12953329823)) (node (lf 129205167038635) (lf 68725987057755) (lf 141304359002305) (lf 129205167038635)) (node (lf 1466419) (lf 131407143297191) (lf 3342667) (lf 1466419))) (node (node (lf 47832447049751) (lf 140200551833775) (lf 141303419363505) (lf 126458199326806)) (node (lf 1351717) (lf 14027432081) (lf 8523849851) (lf 1351717)) (node (lf 8707709976289488437388) (lf 12913153249393756520478) (lf 9482770506747171700928) (lf 8707709976289488437388)) (node (lf 11437512784544503578646) (lf 8121098281) (lf 3252619) (lf 11437512784544503578646))) (node (node (lf 101165808402568) (lf 7121298999747529801888) (lf 2023669) (lf 138553901154406)) (node (lf 30239724216359) (lf 103367511432038939215052822) (lf 2072701) (lf 30239724216359)) (node (lf 16040452263) (lf 12986944728738600517712) (lf 3326223) (lf 16040452263)) (node (lf 16711622839) (lf 68727060930605) (lf 3408255) (lf 16711622839))))))
set_option maxRecDepth 524288 in
private def p2472821 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc62be80308aef15dc018457b8af600c2390c1fb0e41173e25885ce8aa308142a8457f840215fa3fcc4c10bcd1d8e29d8762871f01441c74517838e145a377c1f70ddd1e7624f86b48d8705dc36143ef82f60fba37ac4c705320f0a2b2c2990f39000600085650b01005e00b812e8bfb0f741ef86728b4b16cc2d245a18bfa16821cfc04f0de903761cf80dc8a03137c25285710a01175e0d8819f007116e615a84370b7217bc2eb47f7863e0b941c947f58db217823f9c021011101be265806f03e11fc616882d302b51fbe01380888fdb10ec29747eb858e0b4423647e981d219ca3f3c0db09351f9626386d4891b106c07a83ae861711142974305860a123418547e389be14123f0c4c705320c2a3a8c43f0ea21eda3efc1c10ee918ae25484ab0c551f76210846c8fb710fc23747d984020a223ebc065060d1c860f881ef00ce1c82397c4df0e5d1f56237847105a20fa415e47d3844a10ac28e47d1865e0cb418147cf804e021a3e6c2cb058e0aa2369c42b0da51cf6126824b00711bb607580e70c2114d60e086c684c306cc376425f84be098401c45338a6a122429943b588fe14b21d7c3b509060eba2f3c10b0b27111c1e245918e7a1b1c2c885930bea179c2f185f7099e11cc2824767803e1d9a3e5c4df094a1f262b885048f8f0e6c3db472f8b261cbc282473d88ea15c439e43ef87de050a3e2c13d01b91f0e23f8483021611041e24355887e0f12177c2ef06aa0bea3e0c4df0a3d1efe08683c50a4e07ba3dec10d0f77009c09b47b98646009c15847b7898210fc1e147b5891211fc20e850c8de307dc37847b386120c2c17883768f63069c14047af89b215843d6c49d09ad1eae25d84d68f53153426c47a789ca1e961a385048b7f16fc15a47a38d6609b23d0c49f09a11bce0e081e08bcb07cc0f8817d0de515ce2b985e48f3f0c8c3cec027055906b60d6819d00711e6e1fd85028af315e4018479989da19623cbc5ab0b3a1dd23cac2db006217042f685768f2704340f747918a9e19ba3c7c06d03e516ee2dd82b48f1b01ac184478b8646135a3c4c31b09ad1e1e03581f08f0b08940f7478380d607ec0f84781836a11c2039c073025d1dfe08281ee8efb1284248839d0d5614323bdc29107611de60e186c68d970304365477780d607ca373c39b098e1b9a3bac4b5020207723b9c6b904d51dc6264865088ef11dc281459f88f611d42cf45cf8382173a291c5230a1e1dbe16587308edb1a740e945c38bfa170a3b5c0c503661da610082868ecf03dc09a4765894a133a3b1c43b0ec31034233475f88720e841e1436186c21d7617883028eb7019c01c4759846609aa3abc1a300711d56205839d07551d4e21f810d07891d46248852e8e0f13b4383474f8372069401c474d80d60a64184474b885e0d6429045658bde15923a4c4df0a051cbe2f385f68a47144c288840d083a1cba290c52308e614823a3c4eb04151d1623a847b0a3d1d0e32987418aa619321c7c09f071d145e258823903bd144e28984810a2d1cfe219851a8e7b11ec282473b85320c3239cc5b905691cde25586ff8dfe133a123c25b04ba00e2122c245048d1cd61ac851e8e67081c26d473189de1cbe27882bc8e5b0c44267472b85ca0c7c1cc47298db217c2393c25104a600e2392c13701aa04e2391c24303e11c8608480388e3f127425c853909a11c7625f84d68e3706ac07a813889b70c8c26cc4d908fe136a38cc0ef02691c5e1cd83aa8e2b10941d6471387e611aa388c41707591c3e0d5841f08e11c3616682cb0a191c2e08681348dbb0c8436e470989da1432383c43f0a5d1c1624f84d68e07127437c84d68e030a6426383088dff15ac13746fd89be101428146fb89ca141237cc4bb097a0a6a1c7c38f01991bde08281cb03e51b7624e86dc848f091c01c46f182121bc4125848f891e07d237ac1730de7028401c46f1849607b2377c1a1021204da2a8c3230aa11bb60d080388dd704e409b80d501f5172e15782ad058a0a4a2b9c3870ae6172a374c4c3060d1b9e14c83c88b1717d42c5461d8c3a069c0d586448c3b18740da86228dcb1284212850e8dc703d409946e18d3616a236fc2e5055d1b762a784da8aa3154426d46db86461952367c64d0cb2150c32a459f8b3e09aa35ac4bb09a117ee01882b50af217bc2dc45cf84661ad413545cd8b9e17322cfc51d0d9e17ea2bac5750b3d1b662fe85fa8daf179c2f246d587360f12369c3530a351b46300859d8bce1672367c5fd0b4d165e2ba85968d9b0fcc28146cb818e00e2364c49f09a515fe0da80bf050d15be018856f0afd1b1e07381d28d8b03ac0e946c381b20462360c1b7004204da35fc1c103b91af607481d282bf1a8c2fb414982be056c06b81488d7709b435cc5a90be717d42f9408f811e09b235bc2f509351ad60ee86b38b4e16662fe85988d6309b42b5c5e50bce16aa2b4c0010ad615a22e8c5dd0ba11abe0e181d28d5b07040e945b18aea16c2355c34b069a0af2354c0bb04d91a9e21482bb06a115c62f985710bc6133a352c5ab0382074c351c5730b2515b615a85bf000215bc2b646a189ca140a34fc5f30bea178a34ec5e30d3717d42c84699806206642bb85ed0b191a5e01885790acf159c2b280008d2b043409b469381ae0022348c34106aa0e02347c64b06221932346c19104d5) (ReplayFast.packedGroup 6 0xd1428440e181c215a245ec4191177102c15e47c583f207c218ac367062a0e523bac7450ee9073e0e783a301da1f12427c4b1109d22e62218468904703f441144218842103c15e48b7827e103c21c83f0916b0c8410388669073125441c48b3914e13421c5c4c707151d36265874c91631be4428487f899221fa434c19710d10e2e189838a8da7131c36947bf898a1efa3a8c4c10ea11d3618c874c915f12a439644338a8210ca045c4fd0115005e0d4801690ff07f443f48ad840e20320cec4c3033922ae2508710903b0e6c40e48a9883220723c7c4cb0f1d209e20b887a8c47209c311413d89ea04f2401c555100507861d081e08b8f0b3c2e3484d863e2132453c4b90cb10e3e0138089055e0e3c042488d840a13622eac5d503a51e8e3d186be8b93057c284408b81160744003800305761724446821481e7122c23f83ac802f03cc00b48a58392042412a81ee8f63087c3d848a38746041c1e248a183e602ac0f7489f89f20964297489d8262003409b477f83961dfa00fc01f05220aaa44dc0e30ad122661ff87488da70a6437a86d3060510d62568235086a147244bc01f01ee04e244ac2cd08e1224e34285390d0d22461668292911f18fc0c8861e911b05e40a1488b888614ba444c63f0ab2194a406c027027109a6012813881a302f4134820b01a2058c34b400f801e0a4a1c5c2990dea0c0c1e4880d02fe0da41c582b900720abc1548019052521fe086878b0906121c1e281f303de06040558039004204dc191887e90e304c402581348f1f07343c7448f81ee03bc00441ed891e07b2418c41110550fde20e840d05790f2e263829907950d5e27b84c310610d0627083f70a0507d61a08357070106ce10081b303421cf401c806703e91ef60da81f70f790d0e1a18870910f03ac20281d308f6140a423c4c9108d1c2e0fd870a910b07ec0338086910707ec34a48818112027c042487f873e02222c1c5830af51c1e29d84c10e0d1c3e2a9870e90fb03942b3487b873621e625083aa90ef10e41d086f490eb10e41d083c4824b0494155458d87361b9c41d86f48a471284291419d86ce151c296403f887e130429680af0a5d00f601f803d0709066611782310ade15dc2c6819d067e0d1443485bf03321fee27083f90a0506762bb858d0a0a142427084e3033a17ec2038198833b0ff40ce479789761e22219c4b908651d4614c87fa886710fc3a887b707960e8c0be81148203040411984b109be070435f8797023a166c2fc86030d36140c282851d0f821af436382c308660c9c15a411d838216c42cb8575023a09aa400c4b107920f0c07e842b10021afa3d9c4b90a821ecc3db44bd897a1e222e2c4b90a82134a177c4e305de1714282487389be1e92438c4e30a0921be282850305860cfc2dd411d83ba04740e9486d84d609bc42d822f017a17ea435c4bb0e09219e2ab84d88b3f08cc3cb842f032a167a2e2c5f30b890fd61fa886690d3062c0ce85fb10cf138428147298e521d22294c1f10a521ba23c6c49509161e32432c4bb078a1ece24184d080df0c1418487b3093202bc0374863862e0a6a430c4e709d217ea17fc29505fd1e8619187a08d7b070435e4797832a08cc3cb87588a47105c287852309220eaa42fc2cb075d21761cd83c890b708c442cc0b504d9215e35c850290ab05f40bf852e90a70b7416a4757836e1d5a428c55709a1213e0e0823303bd1c8e0e48722909b0b94158484b80b201c2424c47b0a39211e0fc873d108b07bc0f881130eb51f760e582e3839a00220d8c1b105c61f72408c39b10221f1a421c4af06b2146a420c3fb01d2140c0af81d2907f057c37d483d89760f241e1883b82fe045240fc4bd103d01b603682f30e0120e624283aa812f08ac1368097041920de0b385b8906b10ec27a852c8313062411a826a906713241d181110789175607085668813071c3ba42b588120ad42ea442d885a1472418c2f109351cee263873a8ad715ac3b2482f832a09aa416c4a1082e1432414c8291057108c15e48298ce6107415e4827883e209a311c623082e1882413c4250ce5202e263880a8a2b10942508514904b13ac11d84310a39208e21583c4904308b428f480f845a203a40fc3170e09207614683aa90371b840e948198dc209aa40bc235046e15ea40ac05b0935204e1cd83ac90230a7c1d5480f89d6201a406c3c3079205fc224480b85320e6c37383c302fe112408a83e901aa0eb2404c39b0e291cd62578734900f12b4217851c8b6f15ec2db8296900b128433a40a7814e02bc19d4803843e107c28948018da214723ffc5a90d361b1a3fdc305061214943fd47fd8062176421b47fb892a0f0a39cc18d04d517d625d849d0a9a13422f7c4b103b9078626084450785015e052805700e106b60728696833b062c1fa85fa825303f40f0805d010204a4041413d888a0e841f84117848608640fc813d04fe06740d68067022d04f60d3820104fd045e0e481ed03e212242648211027a045a2f6c69b0b35177e0e881cf0011177601182e900a907160e285688b9313f42e482128bb707040ef43c7878e122c1e545c9811600222e3c0130059154624e8550856b172415a40318b9200c22dec5c90b8d160e2ef85828b6f177c2db45b38bde1ce22bbc5ed0aed161e2d985868b4717d42d1457d8bba176a15ac5bd0569)) (q (ReplayFast.packedGroup 6 0x2ec331826d032a08943838660803301ac14c874d00da1b9c3f081e105e2044c0888373001200e400c82bc8d031d3403686e705e204444188009052220e2294c53b0a5119b603784ab0cd618a433684850e9919b603784ab0c5219a414c874d0dce078408889088cd701bc254864a8ccf07ec086861b0ccd19a603784a50cb1199e3ee81f28c9307ec08681ec892b1dac01c41b3821a06ca185c4f506150e2e0fc80c50e7a12541c545cb837211c22abc10d036604da25ac4f706da14da24ac0c5017e01dc01c811303d901be0378654871707e40f68113010609d606280bf007101be037827506af081426d427580de151413a831b0ccd09d6037838b0a8a08142518357090e155c035827501050d5e1028356886701ac391438b8a8a199a1abc4a309ad0c5622284470d961aac18a41e789ee0db4296406f80de1952091c4a101ea1c5203cc42708260af2037c1e7096a01e40f3812300dd0c5e117818b04d5048e399868105320c5c3d9871f0946048c10383170f2e120c242838a82470c5c14c849f0736207c37386f5020e048c29283b106060a44179800885bf127c45941db827e04f20d6c21d0a1d01e60f384b500de079c340831b08e611d425182990e3e10cc03c8357035a182432186491082191203cc29906361b9c1e483c700f212542928302835b01bc0f38681053210cc18d871f0a32128c1ab8079035a19a42a1866d0cd6183a0d6c31b09460d5c03c875100ba0a64219871f0a3211d432782df01fa11d41ed86050c321e6c2f885f90b3216c42cb81db11da216c0e9822f035901e614c831b09b213442418485107a0c2400280790b950d5e14c81e1093e0e6c2c680db01aa0d5c1d8828d05791a563ab86948d17013c04446878c261f722c9c10d0cbe00e424b85928a73119c02984688a531f1c20b8827053a241a0f3c1e70ca907f608883c883cf01bc0f381fd0a72242c29c81fd09460c6c03585290e39197e12f87208c2b041438c45398f4a1ccc0fe853906461c7229cc483090e1efa0f3c06f03ce1e942518615090e14e230ac06b063607fc0f888fb04bd14e625185390f49171601a80cc83cf01bc0f384a303fe0c6c03584d709b214a624384850a5114e60ff878885bf224c30a82a385be074a0f3c06f094614e432f8541087e079c2e2848309020f143c882a28b8b07fc2e241e7887e150424f86c907361e741e2881103ce22a4205852f0cf313dc15e465f80de14e432f849f0cf119fe12f884481a302d4068467b804600e2335c8f90cd519e632986570c1623e4327465f894607fc3c545398946127429c81ff09a501be03785578cb212c431442df82be0b7a037c06f0aae195230dc01b03f604340f681f3113a0e7c03f4613803602122abc1fd0aae0c84309806b0c36121c3bb81090d961f3a30dc3210e39184e43f865e8aaf07f42518557063601ac382871d0f5e121c242877703e20c1c084810d015e0ddc01c875705760ba4456844b0f720054448846a8aaf128c32f8323095f04340fe871d0f5e121c3e188a10d8200e2037c06f0ca912b61f2883680df01bc0ff832109b201bc2ab81ff06420dec25184ad0c361a2c34388f90e0a19e2256c06f116e07fc2ab8321095a12bc486890f0cfe184c33d88f9103e19c2487c60b00de22dc2ab8657121e23e4329490f80de07fc190886b0c9d243632f86610cca183443588f90cb922de03784a303fe0c8445b490b86361362333c6670cb101be25181ff00de197c18d806b09ae121c242877703e20c1c0be80af007223ee011808480df196425181ff0cce0c6c035829900dd19f6074864e8ccf12bc325465f8cce12b4257865e8cc702ec47d43b388220eca259c4b3094e12a432f44b38cc612cc33e489d821a22743ee490985320e6c17882f300120af4148881d05920ec400682aa833b10fc0ce4905920a1942483c43f08cd2416325865305321f1a481c2250e0d24063db85fc91ff107416e846687170a6437a83030a4a0e2c2b0479b88e61e6a151c43f0f6e00fc26c852d05460c741ba87db08ce10a615b82bb0bae10a23c8c1e70a5d1a0632584b70c5119a633c85430cd1199e34084b30ccd1a2e47f87910d1523fe29c85430cd923c632c85390cad1e9632884b30c9512d631484b50ca10b7e23987a48033006414782df056122de24e88f0809b01340298136866b0cd424d472f8e5e074a13ec3a109f622da13ac27d04ea07c247ec291001123ee23a881b903609ba47cc47308ea210247bc61f0a2a193a15fc381057e0e1247ac22d04d923ce0e481f28e3b07f438e48f18a9e1352477c22704d51e0e26581c90f0523b605e819704dd23ae05d826e8d2f033c34b40e181c223a60e281d287fb0ff4473c3490a1123961c2809306fd02e605c838491c7036408a48e180c607ca46fc0bb0dfd1e1e265878691bb02f42b748c3838e230a46dc47f0a1d23661a387ca91af0fcc3a448d58ae21d22469c18f0bf517be0e082330bdd23462cb86ae919f1d6435c8748914b2284452803883c709ac35c86fc83b7078c23a81da919b182c465c64f07ba19523f4c4bb07891dde25f81ff0eed073e08381ce8c2b1fa430a48c98382206c3ac48c784d61b8435e48c58a1e0b4428848c3847217ba460c46f059211a20b6c51f02da146a3f6c4f50fd922fe20583ac8faf0bcc3eb44038806) (ReplayFast.packedGroup 6 0x1fec4694415882a04fc0ab4669840e1c122e4c6c5080a172232ec85b0ff6234c436462d8c5a1ab205ec0e30ace15e405e818f0e6d18b6135826d0d7e01042c0c1650d2d02160428658895f08cc2cc86d90bde208c28e43b381660252042c0850c990a8e1ce83b283e70c4446c40cf8bc2133a066c39d075902562bc857b10fa23a2042c63f010a18a411980950c5a195a04ac4af0c7e08cc04a81f3040e0c8c3d48653019a194421786a90b4e166436c884f0a421d2c02e83530c961c0c18240cd89761eba04ac1f30546009c0cd863f095e197411980bb0d521e8c2d385a901fa166434d884f0d5a017406f80cf0102159c0998581009e018404a80cc8cbb0c3c151c4af0c7e195411982a30ec9196e0ca83fb119d07ce0f9864c8c5b02ec1a3865c83e707cc31f446585220eba0f9c60b08ca196c257862d03e60d4c1ac864b04661aa42d38599109e1f7c02e862b8fc219420f9c23301761aa42d385a90db207cc34d87450ca217d43298195093a08cc36388c70c56187c32780df1011198e27588c30da2147a330c1d10d6d164e119811d0c061f022a6c54d0a45119631f84650c15059e0b2816710920772232c6550c5a12bc11980850176164c34784650cc223320b5c16b03b919862508299098e0e6c405838f0e21196e326863f0646196a05ac0b511b9197635d87e28cb719542578233061e18e615184ce895f021431444998ffe1ce21c7c3c90786035441d4265884a06b2022c041008907ce2cc86d90ee902160428658837f064437f419b86221952042c19b03e602140df84bf095d06fe0f9802703e602140cd81fb037e0a6c1c78732837f07ec25f870500d6021c26b8487090a17941838033009e01441bb81390f720adc00a8292810b193431f8085037e19520fac48f0e1506fe0cd81f304ca06fc18881f4837f043426481fb0176009c385813701be06fc31c81c90d1622920fac359033607cc0fd84c9021a1d942f085c30db2126423c82fd00ba07d2132c10d099207ec035878f0dee184c00440858caa0214265864b04ca1942042c65b01090246048820c8cb719541e78650810b07cc0cd80850536185433a867104ca197230ac02703f6185415782ad052200243ee8063010e01442f2408583f6066c04241f383e61932318c39d07e107ce0f9863e8c5709b42d385a90db21a6c3a281d283e7182c0f9862c8b8b0ba415741f3833617140f941f5810607b447981f48b8b12fc0ff87ac83e7193431f865503e6182a068c5eb0b2e034435741f38b8a066c0f984cf0ca218ac316c657031217e4439462b8d1e1a0446644758bd606262d8859701c2062418d826d08ea09ba042c06b0c1e18ac04241f38bd6165c2d881f28c5700743ee460f899601ac0428083009217922e2c2bf0ca90e1607486ae857f0f5c305426581760d6418888af0dfe17842f585e90db216c42e681fd04da0e1415f86910c1d0116022838483e702ec136826f0326038440b41bf83e623d20cdc1bf0cb103b6076812f033606a401c41f58142171413241bf8c9a18fc36d81bf061e0c64325865106b2133c2f085eb0bd21b642d885cd017607d437f826d070a0afc0fe860f846a0114430873f0bf503460e1822d09d617842f585a10b62034447a45938d62133a0d6c4f3035911961eb865088c7119423180548a2b0d0c3fd84a30b7e02cc05b856e8947063413741bf837e18fa11bc8f5011a08320dfc2370db60c3c26785eb0b62165c0df449986b2043426487350a36089421581ef092e0f120dfc1fb021a1324013870b026e037c0c281d304d606fc3c242378c7e1b6c18782370cde183c26785eb0b62165c0c480e106361bfc13684758326205a18dc0b3016e15ea18ac21d0a2908de18c86db061e196426785e90b9a17ac2d881fd0c160624325835901761bfc1ef82bf070a064c3ca41fd846e2162068c0d104d505b60b685b90a3507ce37086ae83670c6c32a419d874607f2037c00d002a0aaa00cc01900de129c328401980de12ac0ce84a30cd218ac00c81f30c09067618a810d0366128c03581fb03390c5600c860a854717ac2d886a883670064334806f0952128c30681fb021a0a8c12781ef03662272151c06f0952006430686690c820a8c1128259062a18e2151c06f0952006430681fb0cd2128c15186490cc2019c2c980210d2907ce18c8299004e15940f082af058a0af41b6875c833b06740f94473821a1d9c3ee4315821a07ec013870b026e037c0c288190d5d0a8e03784a90032183408681fb094619243bf806300121d9c1ec865c803301bc2558629003219a4251824f0cd601ac3e2819d89321d32036c21f0dc90066335831900da01bc33484ab08e611d425182a30cd60d9c00c83150c6a18bc07488f903a618c4351843f0a8e06742fb81e709ea141415e833d05c20e4218ac6690cd60d9c03587e0803301bc25586290cd2006433542a380da19a425184ed0a7a19ac1b383150a5901b6336806d0c860f74037406d80da19b403784ab08ea196c331862f0c5a18d407482a28cc719a414c878d0c9e195c47c87b70ca5196e036866d00de19a425584750cb618bc31680e903a6198c35180bb032a16ac13689030c61196e037866905321e34480406d8cda01bc254865d01d201bc254865b08ea01b4151866480db03a40378669095211d40e986a30b56))) (q (q (ReplayFast.packedGroup 6 0x1c7c2a8808480ef09d403b86f0832b065447546c5804e080409c46c184021a2a34fc0df10191a060f5807e8ccb041433245ef8d3a1cb21f3c2ab00fa0aa2194c5e30be617ac2d8854c841714ec3844165865a0d4208fc2890506093413040d383f6072c08285ef0cbd023e2728227038e18b42fc850501a6166c2cc85a30b4e023c10640d389ca12ac31685f90a0614141618227038e077408f85a70b420834105832901a60f9c2b6411f844e071c25581dd03be13942818505058623bc136816508ae047c02080990d320d0c2ab462d844e071c25585b10aea1694477826d03ba082c04b81650082047c2c18680889f071c2f085eb0b3216842d88597012e18b21b0c505089e140a179c69f0a1104d60138134859f0064178830306c20db4042401380260b3c149406585e60194184468b85120a0406282448bf70314144454d862e0ff42a682310d1515361fa834307fa17ec434854c8d7f0ef40e946bb8a5e05e41f846b9887e227a109c0df01d6187409c41518426054410b46a781fa14bc1128696895b0ba4237445189f6126a11ec4df013a12942f085eb0bc61b642d885f30f821474135874908a212b204dc23d041a026c28f46a58ff614241a285ba8d170d0c135826d016621a2185c4c503de1b0412f423b813a196209ec13d0616035c1078179028105a611d820b02d214721aac4c106a916de17e82fb00be16da076c10501d919ce26287528813089c204466f845e061c13540cd88260332151c0f5054519ae11387a70d721aa2332c0ef0261196e202864e8c4b03ac35644d1914e1504268459f84da1acc2ed430d8dd20a7c186430785e20db41834593912a003a24ec593093a20122c9c689093e19da25fc039048e222a258c6b90a11013621f8757009a11ba257c2e908e10f06262803904be111c29743bd8382070c31243af906220a42068672874f02841314025804a0aaa190c41908cd0b4e386842310f5078e2038508838b137c2fc86030e920b4c28e41678ad2071407181d281ff0a341d7409381fe12c42cf80930c16193c0b3861f097e194c172870e82cf193c049860b013a129425f865301d6059c2f584cf079e194401381e30b261a9431441e3861e07ec190869482cf16c42cb826b04da23a40c3831a8127182c04e864f094a195c26f81e30c3e12fc32981ab0126133c1e7830f0ca2009c36f88830c52059c35680df074e04cc3a483c1077a12bc2f840938bd6178c2d885f30125078e32b84df0c9e0274252814b0dfa17c42fc86d90b621f0428e83530856196c0f1826d05ca009c0c280b1109a11ac3fb82cd0d4d196e04e85f587b2194a2cfc54f0c9d164e172855304d609b40c280b10e560d2c3ea41678b1e1a8c2cc86d90b560274252826b04da02dc05981670d31153e1ee809c81ff027411282330c5208b431b864f01fe12c225fc3d9013912c604e84a50a32099c04240ff839213341ec88cd01fe194a251c6e109450ebe20c83ae895b1d243f182c3064e12b2227c33f07f3101c1fc85be873b0e7445f431589e60c521d9c7570e490c8606088848327064c2a6417589be00640c485f90c061d2428283430a3a0b0c1f285bb01c21a8c2d5882f0e720ad208ec39b10260eac0ce8101802a002204ec09d0ca903fe18f81fb004e1e0c1c3866e81e71d642d386d90a3a113c467409384da024c3f1409d84ce14641908019010a12fc314809d01e6195c2a7879d0ca2062c133860b01fe167c32940f3893e08cc00c851904ce021426f81010c16081c45a87ab0e0a194c32883b3100e187c2ff80f50be6235c079410189be127c1198019020212c408e86510bf2180c25d87490fc6147442883e505860c9c32985bb105e1b84070409d8032099c28c8321097e18a4042864f013a195c24e81750c16081c45a87ab0ca60f34328417584661af42c786a30b3216ac3ef86510bea20bc329409d803212fc31482330a32099c0428593013a182c45a81750ca5027626f823300321af432d811d0b1e17e43018599068202742ed4593803214641338085020219ac30544bf897e07fc2c987050c9d164e00c81ff0a32099c042866510fe164a332c01904ce146404286510cca19ae45a83cd0ca5199632883d10c15164e30583db10ce194a190c32108030064042414f80d6199209dc1c709d61a2c461402985661004014813b029d155e0c3866a896312c42c944c98992155a331c4b10cc5186e264861a8ccf132433346b78392229232fc4c50cbd10ce2658432895f006425742ef867e0bba358c4851211155e0fb85568d5700643d1411d80320472331c2390cc519fe264867e8acb0c642b24415843a1052219c1f90865176e00c85da8d2f006435f426589420992151c4a1054512d626184b483cf130c0f3430b89820c2a0cec4c903391a460bb88e28d1f0e6c09145ef804204ba0cbc1970a9b02dc13743b383221dcc44c418b840e1b720bac4df07f61d242f886d90bf216c428e845504d505562d8859704d609b40cb818b076503fe20b849d0a9e1df41d6854d064222c417282af08ce11c4011815502ea06ea04ec6bd0b1e16642f780ff0466231c28f851d032602743fe468b84161a0606981028ce31c3414942698eae09a401c466f85361b7a1c3c4c90f250b4e215871285830b041c341498fe20b4c3f5817b029119b60bd844a8cd7) (ReplayFast.packedGroup 6 0x192c235818504fa0cf418f80d70e920b0c19a826b0b4e1b6428e851f06a60d741c985b90182031c0b08038866b08b4001863684fb0f7c32983d7099a046c466839b003a22a408782e502ea195c06b87e282eb1cc43a0882d0aa60d2c15e410f87be194c1eb84cd023623341cd801d115218fc23a810e82db13ec27e82bc821f1d94457830f0c961c1c14c84c7059e0af200ec3d70c7e146423f8485003a11d43b288af061e192c14c86c9059e0c0c0348376803b18fc266811b119a128432b847f07ae0e6c28c801d0182031c01c8175088208cc1e281130c51035e2fc81890c7d000e1cd8439073a1d5420584fb07e209f400180a981ae040200ec11b07ae0c7c32c84a507be0b9400e863f09be06242fc86030e920d0c3f182c3067a0e4c1a9851b07ca05b200ec10f063e0b941cd80c90aba153c1cc8397067a0cb415e87d506f222a43c886e9035e02bc05680a9090e11fc240801d01be000c34987c5042e0ef4397410f821e0c1618f806b0d960a6418281130721043e18f82e50e0e131c14c864d0d961634157828d021e0af433d87d101820cd22dbc2e50aba032c06185b68a9f10e42a7478389821e0a1dac3b50a1d17be25485ef0d5d1e7645783df1209135618e84d48ee7166c34d86ae8ecf0b841cc40078ece074a001c003000e03e2398c7730e611dde08686d48ee71dcc248828d10f11dce27884ef10551d9e0e186368ab3182c1b2c3df0ca50ce62ac8766866b0d941c9433386660cd219bc3370672126a3b0c36b0a65193614c831305510e4618c8369007219ec17382ae80a30e540288390858b0b9423842ad855e0ab416282bc81470e441cc80a3019616de01c874f088211ba2b0c31f01920e6209dc239027512de25b85b682d313ac0b4409b89d6026a026c033009901ce10080728ab307e43b941f784021dda032c31900c9047e0fb811e86430b7419043578ab20d5a200c55508010dee1bd8560869f0dec1a7456386f6158a176c37b05d90dde1bd837686eb0dec1ba4397872e19321c9c3930c990e561ca864c87230e44326439987321932063c0c70c99032e065864c8183030432640c3818619321a5c34b0c990326064864c86270c4c326431f863e19321c6c38d0c990bae175864c85cf0b9c32642e585ca19321c4c3890c990da61b4864c86d70dac326436586ca19321b1c3630c990d9e1b3864c85c30b84326434d869a19322a3c5470c9915762ae864c8a7b14f4326455b8ab619322a5c54b0c99150e2a1864c8dd30b4442f455388721d82200c53b0aa61002360c4a108461b8235ac21b0aaa06d436046a7898e0a641e4431d863a193225dc4bb0a821ad421f84810d4e1ba20c5c2050a8a136a042c323031602123cdc88f0ca507f626787cb0bd6178c19f83450b6217cc0fe85568f2f0b7438e407384ea042403986f0882705fc08c415d839a238209fc13f082605723cac3a3020e0d523c9c0c50dc90e2e1c580828993009c264451583861de424c86a3045216ac2fb86a1080e14523c8c2cb058e0ac23c7c20706461bda3c6c1b50f1308043dd45bf8032137c3e0851d0ff61f8c3a48327058616e22b7c4c1087e14ba1fcc56f068616fc1fc88e68ee71dcc05fc0bf0e9d019614c80648f0b105c36f4783887e14b23bec4ef074210e41f84777818a1fca115c22b016609b23bac43f0a7314bc29684690a7202bc123817304be098a3b9c7670502092c13a476b8e7a0a1a3b3c1f905060a240dc873c84e7080413982610ebf019c0f6475d83f60e1a293c4870906130408681fb03de149c1e2475383f6043409a47518fa607ba1ddc29507760f1a3a6c4a511a91d2e36b84ce82e305c408a42f38e5a0d1c17946b987360ec2012c2e90049112e252809c876f0edc225466d876e19b2328c6b90ca1179e2f386508ce719cc328413d827a19421aac3550ca10136026865087830f0432842d385a6194239fc7e50ca11cee3af8650823b047432847379146194235ac6b50ca10e1e1c386508e571eac328468f8d1e19420fac1f50ca10e3e1c786508cff19fc32844b3876e12ca36ac6d50ca111ce239865083b7076c32846958d2a1942324c6490ca10e2e1c586508d631ac432847178e2e194238ec9070ca114a62948650833b067432845658aca194230dc61b0ca1132626486508ccf199c32847198fd2194213ec27d0ca11c5639d8650839f073c32846d38da61942389c74d0ca10f2e1e586508e232174328470f8f7a1942386c3b710c51c2e40086508deb1bd4328458d8b1a1942383c8770ca11c1643a86508e071c1c3284701904e194201fc03f0ca11bde43586508dd3219432846e78f8e1942372c8470ca11b8640e86508dbf204c32846dd906619420f0c1e10ca11b6e3fc86508da31f6c32846cb8dce1942364c7010ca1043e08786508227044c328410b821619421dfc3bf0ca1041e083865082230444328429985321942220c4410ca1111e2238650888b11143284439887219421d1c3a30ca1043608686508983130432844c7898e194225dc4bb0ca11b0e1db86c282330edc08c43c7878e19421e2c3c50ca10f261e4865087870f0c328443f887e19421d0c3a10ca10e6e1cd865085370edc14d4631881618c22a7c40b08cd08de11684eb0bc217ac2d885a1038608da0bac54f02e9067e0cf88b88897060422540858032)) (q (ReplayFast.packedGroup 6 0x61c2bd41358746041c353412181fa10ac1dc873e819f0bac122408b863e1fba022c2e508cd00c601881f30cad00f60d082748063033c11c8637019e08cc31f80cf0466064c01e80310c16011404580df004e1b14109861d07c2038c2b385d281170f6432784a1019e08cc0c98031007a037c305821b008a1a3c36f842308220e6c15e81350086022c0838008817309d41424045840218fa021c0f70ef500f606784ab0622133c1ac85e10b8606c43b640318326033c11f824106b20c4425584cf0bc217a42e186d90b9a0f7c01e8577006212dc2e085d908f2210c21b82b305b6239201ec4ab0622133c2f085c30bd217342f585870db2064c067823306b2011401e8043108611e427484e705fa0bec0ec8297024216d405c85b2808712ac18884cf0bd217342f085c30bd6161c02140b985b207741bf404386b20c4401e80450956033c0c9842b03ce048411980b900860e040eec33d03b9079e07e81d905fe0f1a0eec0df01ce0f7c1ee862303ba0e6c25083ac83bb0f742fe86431006188205cc359062202e20c9c3d70325075e2aa8522836311f40eb82fc8327033c11c823307a618dc305863f0d6a194a0b1c7250825033e18884ab019e0d6418884ab0b32170c36c87350a421d1423c842b03ba0bec07e83ba829b15740648286808b0d640224123821609d404440e980321bca069c4010ac502362b886a0809b0b94158401d8ee6102200dc637011a007402686590036182c00e836480370074329801b044a089c31481fb0eba11cc048c3d90c9d006e3298267012217ac2d8859704d61abc0c2888f01be03a4314810d03f6034c097802100360b8c32f40e9811e0f6432b868f0c9d024632982670032133c1ec830f0c9e009c1cd80d10db618a404786570246187c34685a70b52166434d86970bb61abc07e805d01be0204099804f0379013632986370ab213ac1168019012601342678027089e0344314404d81260e6c02684eb045a006401380910c960344314808f0c5a195c30181230a3e187c17c868d0d66213a068c66700c607d2048c39b098e0c1414c870b0c51013600c80d10e5a192c05b8092803b099c00c8091009a1964068872d003a192c049860b016f131c04bc39b0d4e01942b2810711f9013604b804d0c51025e21f84c10122099c047865709da14e420f841707ee187c32781e701d602da026c091099a013430580970c3e1de434d85e30f3a233204bc43f0122099c04b841b0842193c0f380e9016f17bc3254097898213f2048c1c3016e195c04b8659087e023c314814d0a2a187c0d8836302c6024427a82e10579024621080910361058e21f803f0ade0f0411282eb09320b0c30f842108d90536305804d8ce604340fd8497009a19fa04bc0b70cae1394226826700320074116860b011e18a404b851d0856043c0494097845a13940e186030bfe16c42d285f304d623d43a380970d4201040b1814d0d3102de27f80b70cb20f8c054813985ca154a05bc4cd065614a4466409186d6102a046c3790c6e099c0e18019011a169c2d485ab0b421a6c2f986d70d5e0f5c26780df079e182c187864f004e02dc0d587570442220429181fb0cae18a427286fb044e024205bc027016e203409981fb01fa18a411386aa811b0de431b8019011a1a8c34d85f70bc60f5c26783cf0c160c3c327820d030a064c05b818f11ea09b430f8659044e03d409c8628841b23ac135826f05ca08b405880b7072e19641b58756832718dc115844d04ce061405b826d04521a640a582210a46195c37d83430692155a05bc0b101760b94162839707320cb445e408d845611340e186af016e1aa4135826d0162010404681930cb20ea4275820d0b4617fc21a831b11361a620c9c3cf0c9e0614172831f058a0e5c1b188bc816f1abc06f822b038608b411382290cb218a429580b7032609bc3058185027114ae06f85790baa159c30580e30c3e06ac09c437987a6194a09ec7310822143c09e86de86eb091410843698f0600fc1ba435f8e9e09c43b0432b89da1c0c3c1803f06c609f43ab83788187030c1b483968277071c275813b041a161419585bd06bd13f621f87970a7213dc27a82bc89f706ac238447786ce0c0a0bcc0a102f111d626382990fa111ae22587c0887b066c325440b8bae11b21f2c0c3019600e21f1c65701260ef6398882c87530274133801c87230b94157437985c20bac01c82bd087a1034234435d85d60e5a0d8c533098a097c2968835036219e20bcc17900710cd626183670a6104e626280d303f604e400d80210012097c0e687208587175c3ab861f0932182a13ec36b0a5607163ab846e83131ab42ca86a30ba217dc23b83a882eb133418e84d90ab61b3c04e863e82c30d1c397410f8ee21dda06bc2c307ca0ad2054c34b069a0af200ec3d7099a046c466839b07be194c00e88a904fa0af431f810f05ca05d432b80d70e920fcc1d683ab02c20894119822d0c5218dc3b881c909fa0cdc24d821705ea02a20b0c3d7099a046c46683df0ca60e6c00e88a9021e0b940ba86570c7e035c3f1833d0e920b0c18f827d057a0c9426f83dd094a05840c481c482c3061413585a70db2147428f83e506a60ad42dc83930296058406381ba84fb0f7c329863f07ae133408d88cd07360074454810f05ca05d432b84df094a0f8c38384390816) (ReplayFast.packedGroup 6 0x120c240801d006a18dc0258039088621540cf83c507e6012435085f90b2e1abc33e860a809712040254035890200d200ec5190646134424084b90a821c7c26d81ff0e66004c16e82e9003a18dc01ac247097e1fb429883710579007628c854105be1bb41ab863f0d5e163c35185990bee00d430c8635003a12ea01ac65b0d41004e1ab84b90a8214642668013006a01540a586370e660c8c16f84d10dda120435782410d4600e40dd85f7007e11c41f986a10091052e27c85410026091c2b784b9097e14c41b9829b048201541ab85190e660c8c0dd82df055e164c154405580aa0bec00984b90a821464399832309a2120412080390097012c01f40558a820dfc38e851906460b7c025c3810c15012624e83d10c3100d6191871e80270c8c01a84b90a3213442408541009214c4112814b00660b7c38f848305ce136424283570c7e0abc158829b061a195c02e81e90026061419d826b0b4e16a42cc869b0be6176c443862e802701d400940498a82012c024804f04c60ac4237847106da0b3421d82bc8097150428c82df009600d4009c01300a900d601980350cf5012e2a0814b0066146416f871f09a2120c24082e700960abc14d830101010b9e21f86f50da21c74214836884c7012402782af05361b420a5c54109720b940a5848104820c741318023032700e41b582568047008c0c982af06ce0a6a131c541063a13640ff873302961204241851905be0b941ab84b9087e1c642b786d1007e215408a839f04c612fc33d800507320b9c3c8829287030f44327427386c60af20a5c519063a1342012c273026d005601984af004a0054448406d80da187a07ac0f50c3d05060a581408293052430f413d829604f21bfc4fb0c3d04fe09f861e82a3054430f436182961e6a0e7c1cf0c3d067e0cf861e83b7076c30f40ed81da187a03cc0790c3d0a8e151861e819b033430f4359891a187a18ac3150c3d0996132861e86ab1a3c30f4349882a187a00bc0170c3d0d163d8861e8687200c30f4117822e187a19fc14b07dd0cee2eb861e866b1c6c30f432b8dc6187a18dc14b0dd5054e0a9861e805f052c01741a7834e187a07cc14b01f100ae0a5802a8377052c0dd41bd829606f20a1c14b028505160a5814482b3056430f415b82b6187a189c4270c3d051e0a5814682af055c30f42238296088a182c40f0c3d0bfe20f861e84bf109430f421d843a187a0d4c1a90c3d06ae0d5861e83e7101c0b381f280db1cc4036423d818e18342198606846b139c216420d851e19c20fec367066a0c4c10640b5813a1d9411a85e30be617ac2d884df089607f41b080b504dd08d62f086d909be10d411a823c816719bc13680b304bd08de04e82370ec90bf604e856b0eb10bee20d861e85db177c24d42e785d2008c158425785ca095a07ac0f50d890b8e2ae82c285b71334465408d8622023216cc5c5007108ee11d863e85870b942b042b38a1e11fc382429791a217e20b0c1c102c103c6078861e84ff20fc35741f786461e7c013828d055e07dc176427b81ea187a139c725023109c6239838684d3043c3b8810d08e61d4212fc26b031e1fec1fc425781820e5a0f1c4ab062222bc0ef85eb0bc616c42f9866f0cba0d140f1424d89f2091c29b41af835e187a10cc2190c3d06b60d6861e8483110c237817382e614ba0bbc23b044e19620a0c3ef028205dc1e2421f843e187a11fc03f098210fc234874f0a7108c601f84c1087e1dd413084688457059c35242298fea210a113c64b006218a2110c10b0f11077e271833f0f91065e14d80fa82d708bc0b541558462077a04ac5970b6205540cb831704620252106c39f072d07d620083bc83e7138427185ba8027004c158409f813e00e20f6c5f307fa0d0c07083f50b7507ae2a386d083cf07ec3b8810d02ba1adc2478870822304441d186a683b3151c2b741b3874211420d0c55d07ca0a1a052c0a5067505be24b848700861f72098c3d706aa17f208fc10d0ee207ec32f825f092e07b42f3875a81f7009c18f8390802b009400a8268818f031c035830f010e047c11280fb024f006431c40c78c9606cc035c64b03f6183c325806b03f61a1a043c64b099601ac0fd8313024e1f7404385e50211021e01080c7010d049e325831300d607ec309411f8c96047c0358649024e0f3c32a412783f61e1c24384bc823f192c0fd8787090e125c3ee80430c9d03ee01e863e80a7052c07d401f912e014c00f407791020684044407383f6072c08280ef01ba19940b787570356019c45081ed08fe095c1ce8144807b009c093803d00ee002201ec6ef007a132407b801500e6019c03580390536009408f4127807a07ec06a872504c209343af411f8ca60f34327407780c601ce0fd86f104ea01fa01ec1fb007a01cc03f811f007a01dc0fd8021024e1daa084c027063e021a039c11f021201dc039411f80ee00f408f81fb03b20984138875e80e7019c0f58494807b00f4039407780ee04c4084827503f607dc3ad8082826307ec1398130825f0c7432a407780ee07ec097826104e6019c093807e825f079c03b81fb04fe1cf40108681025d079e13d86c483bb194c327865707f60d1c28441d983f604bc03980210ed5030606380c1007106c614d80d08343031c01c418188fe14b4298825f048e06041d34193818e0b9c1cb4187831e)))) (q (q (q (ReplayFast.packedGroup 6 0x27425282330a3a070434b816b077216fa020c2330b62165c2ba875904da1ab42ed8697008202642c04029813a099c00084ff099a1464226855f0036137c25283df07a6182c0f38629046600a422a84570e521472014c23309be027425280f2800302741338657027618dc1d4860b00020184028865300520d84049806b0c5208cc2e7875901fa114c1e985a705fa0e6c2cc86d90d4e176c0c8852080d702741e981e6805304ec31b8657043a01841d4860b09e602742668267038e193c47b827b005202a40d482a30b8e04fa030c09d012601841d4860b11d616ac36b85a70db2000425284cf0e5a0df4063864b0c5208cc2e781210a410006000809300c306141d4860b0cae04ec31b84f3013a133428c826700520d840288417080207d42388469058e0d3c15d833100c203bc07b833f0bbe085c1db81e703d205da030c4a109e622ac3c284970cda0edc10b40298a32099418a827b0692034c05440018126146409d86370cae13cc1d4860b0942000420b841108460af404e865307a60e6c02185df00c218a4119832504be0fcc25287591192169c2d485ad01c61b642c5857d046a11642b684310ad2162401440618736043c3b88449066e05ec12a82168003195c25083a90c16027400080510ca60f4c36f80df1192021c3144001813a13341d4860b0cae04ec31b84f3094a146413380d3035a143419e80bb11d61bfc2d485af061e0c4434d85cd00d60e0c314835b0466167c356806101c600020e3c3a50125064617c864a8277027426682670412090432b851901a6027432b805106ca182c049809d099a099c10482410e8608b409d86030b6209ac0c883d306a904ee3058093013a1334133820904821d0c11684eb094a208428e880f104a10ac1aa810f032218a413581c70b4e16642d08517013604ec17c82368327151c32c418386ce19620c0c1b50aba064a0bec45b07cd05b603a85dc828f0694140811d888205f41e34007800e017c32a411185d2172a07cc67b05b1036e35e85ed118503561d788bd0d0901b636686de800f051c31f82db0cb20f7c1eb80070ca61574172854f0b6e0b0c028865709be0b94252833d0f921f8c18785f1072e1b641a9832d0a360af42158320800f0f5c16d839b0cb212941ef811b01b6195c329855503ae1c0420b84a10f0a01b410d829101f2037c00380d50d361b2c2f1872d0c95036e16d83df07ae196426f839b0236194c0c081110c5200c432584c705321b2c385838f0d22036c11282390c6e03fc0b682110432039c0b041118dba0444215811d0c95060632986590236060431488d906220194325418183aa00c42c6864a823b137c25282290e5902d618880b480cb1dc414c80650e26121417888bd0239051e1d48658827307e41c5412d8e9e11ba095c1470305027e305803d0c5101463a0805106960b0c3a0805106960ef4139407783de07c4089809e80a3014432c818104c601dc3a083bd027202a203bc0510cb2004c0c082310e820a941de84a1082e02a41eb860b073a0b14095812d03460c7c03b42a580a219640c0826284e7014432c8263812618fa0c0c0130caa060415f874104c6128439882d302720af2131c181041f004c466420b879e0f5c308418187ee1d040c041398e8204e207cc0f90759064e06487d8830306d41624173890e124c28640518e8201441618193015101462768741063e083c028834d05c21ed43b38173018101460288193057905ce221817308d90146107831f09da1d041b1834b072a01440c0820a841f083c122c0130ca9083e10783cf082e193a107c41d032613b43a082730f05067e1e7864e832713b43a08013087610340c9852d0a660ed4245847f07e21c24107819f071a11b41af8240833f10ec3a081930a6609140cf8726848b1d04206843b09da064c2968533076a122c1f8820f0026090632a801b0c7d064e21d876306d61034276874107120bac1058039090611fc35d40238a8e0b940f5846f0046110c0c9423b847609bc23d885683c71954314865703c6192a11dc4a30d8d08c604e86468457048c30b420d8d4e18320ffc2a9055e083400741f781060a9403f41f38e9e05320f6c4cd074a23320f5c2e503d502ce2cd85990be6169c05941e98632009c38384c705320b3c156405f80be1964266809d0cae154431f41a7834e087c144405f86461964266809d0c7e017c2ad888c8247004c329405f80be1964266809d111a18fa02fc4ff0cb2004c1bd820503d2048c24f878f00be07da091c4cd013a222400c84df0c9e21cc2f886d9079a081439584850906009c369864b108610ac091871883d313fc009837b040a182c0f4864f0dee182c32c84cd013a0f5444441e98cb2133404e83db111106c62d585f70a9902f600c84cf0bd6165c2d881c103a6216c18b80bc810f1dc404382f7063e009c0d8861483771a6c0f641a1870a18da0cfc0cb06b9023625484050119035e3a484df0a3a11ac19380d6829713b40a5416785f61b7a07ac1a701e9055625284df0856110428e82250341052e20082ff0461045e25c854309a9017e37c870d09ad015608b81c90f25012e07781070265012611587fb02ce07cc437403580be055200ec01d0d1606e4122401386ae1334009823a803b0a0c05f868a8027004c16e82e90972150428c84cd0e660c8c16f84d10e3e) (ReplayFast.packedGroup 6 0x56410e802d0cae00ec0238199009609ba00fc0210caa000c00680170c520f5c305801b0b62165c47586a910b61ab40c2822f01be007c1e986530d320bec1ac803b004e171c19586c302b1007e44d8186802f008432a8003057e006c0b7801b00421954001800d00021964262865f002e08940638311024d005e06382f7053607ec3bf81f100c6007c004400d8042195400b80010cb2003427c800307a6194c2a3831f01f60b9401181fd0535005e30580210caa0f5c001400d8006008432a80010cb2099c120854706f1000e006801b0006008432a84a10cae000432c80430ca600d41ef80290c1618dc04780170c5100d60218653001a006c00184a10cae000432c85e3065206ec01a8628805300a401086550086194c00d800d000600642508657090a121c01f839b000219641ef84cf0c160c3c36d804d002e009c0608629038206c42ce80810252017402b832b0bb608940a8404d89820a6423b4029804219540218653001a006c00184a10cae000432c84c10052182c00b8629065222bc04b864a8087006c00680030032128432b80210caa00fc1d280010cb2113437382fb120a0a5411f8547068e02ec18882ef115e0bcc3e485e909c2173416082b4806b005c305400d8036008432a80010cb2099c0068637048200d430583df01ce194c48285ef0a8d00d600d80030942195c01086550c6e023c3148267048200042938658801b006c00086590982003430580970036000c006860b0942000432c81e70c520704013839b0db6006432b8021007e099c32581e301820c7c0218653009e013401a81b10d461ab406f80e3010204cc02e81bd0bb603a401d822f0b06040a027c1c1003204a4026c59d0361012e0e080190b4e166409440438a8e0764172827d0f05003600d8003003212840108655007e0e6c000865907be194c482843f0dea003431481e3038207641128498801b063426086510a8e0c4446f40038042195400d80010cb2099c02c864b0096194c2948657000618dc12084e50a8e22bc2f785e301be17cc03640038096194c00d803f0736000432c84c100060bec0b3804f0e2e03c433081008007000432c801b00b2008402586530a52195c1cd88a9007e130400182bd0cc2010c305818d009a0a4435c83ab001a00441f9823b0162016c1b183330392078a02dc43f09821e0c231824c809b000432c84c100360e6c01f80210096194c4548003057a198402c8529087e177c00483330dba1e0c0f1854680870e6c02187950011000e00086590036012c329852900b6000a025c0210caa012c026404f80f21b840ed82bc8097006c01f839b000219642608043009e01cc15e804b0e6e002417a82ed010d01ce00d807304f60332039c01b00021964222810f0c52016432580210caa016c09e80850a79016e00d839b0086000432c84c1088a1cdc004810f0c521b6c02c80210caa195c0f1808f01820c7c31b802703a206cc02d8080809f0164010801b0d821b8414683130592009c15880d103c60c7a025c0010cb2130400d80730e220e6c02186db089a016432580210caa006401f82670126177c24d833305ea0cbc24780090762073c14f82a1053a012c0de804f07260c4405d81be8127000432c84c1003601cc38884450736010c36d802100b2192c13386370482021c24780090dbe0ec4150804b030a024c31487dd01ba05140a94093804219540008659011e23bc32b85ab0a7a024636b88ae810f008413382410c6e01643258655007e006c1cd80010cb2130417a849b039a021c314407380021964222801b0736010c02c864b0042195401f84c104ce0efc083810d001218a403982bd05ea126c0e886370482021e04786570a7a0d54042c311017901ce1cd86e1051a0b2409283b080b3006c01f839b0002196426080210caa099c17b82990dea24140f083df0c16010c09a80090d62126c0e880590482149438a404d87be182a01fc0010cb213e400d87310cae13d427b82bd0c6e12041cd86e1051a0fcc1d886a101be0a5a010c0010cb2133401086cf09721e8400d40218042182c00986530002196425c801b0f4223c4014c195037616a2010c01b0002196425c83230cd1006e01484cd119a067c03986290042006c3278657080a12ac13380910ca61334075862503121a6c14585e3099e07a4013830f03c6013200dc0910ca6000432c843f09da14ec381801b007e091c3ab84ac80e7024432980010cb2067c339810d092e07ec185402180520084035c4cd119900863278029079e0082030c4c300720dcc126404180a2195a010c64f008200a200bc4c103f6043408f815d0066008400b80ed001101060008659004e010431481fb021a047c0d48136808317d425580010cb2099c0d581eb029607a432b864b0e5a0c442f585e303be165c2f986ad0682100c072856c8053193c00086590caa004c25c8653079a0f6c3058207010a1e2c39981750a4e18a4329864f03ba02542fc40018126027401486530a32001c30583a50002010431480c703f60bdc030822504e20a6c013806b01f5018604e800109be00a43298519000e182c1d280410c5201842d881fb018e01cc135826d030a02c444b800900c6009c084806b816a0cd2030c0c705ee07ec04e84a50bd6180c457819704d1010626f809d094a08cc02085f90c06141406b80b309be)) (q (ReplayFast.packedGroup 6 0xb941cb400f8326003c02d801d065a007a00ec00f08ba0b940c987d4801f064c168800f00160072007c011001e064c196807905ca01b4096400f80520b940c9802b08de003c0dc874f002a01dc03c400f87da003c01783d7048900be0c9830507da09141f9833d00a2011c040822507ba19dc32184b10e71003e1228193005e003c0f68610805f091414d80fb041500ae16882bc80530b4445d401d830600d40434017805e015a00ac06d00c600e2007c047010e02041c480af0389002e021803f0579001e00280470aaa1e6402c808100da1d3c03184ad007100162aa80050436087c00588ff000e003c3b886dd057a0e840a08016801f014400982bd0e0e02a2003c00b000e025c002821f0436155415d80150e9e12b401c801d00a2004c007810b079602a2007c051002602a4263829905e20f1c07e80bb00520d4c3768303061e003a014c64f0c6e0f743318604803b044c36e824b02550056278800700a2004c00e801505e2019c054401d80660144009802905e2007439e80a8805313c400380a700560076005805100260074014402b86de1c52014c0a90ee20f0c24b87c4803b004c01b800b00a20a640548771003a125c1e281e504ea07da00ec01300a21f140544015815a0292005c0130aaa0144003843900160ba416e845b088200e415e81730dca0074054806906de18aa007c019099e1a7435f400b80a2004c007870f00160a64054400b801e002c22e8005000e025c10f86c50402009c037831a801f004c0038655012e01aa005c4410872001c04b800500a21554009811102e611c401c827700160af4278850d08fe0054007801d8dca0c64054400b8aaa001410f8007022211c413c8277088200e40b9805100261ed400a801d001600ac429802906320aba014c2a700d2020a005c28f05aa002c155401d8dca02a200ac299077e0052003c555000a142c08880510026001c3608701069e0a4400e80a9063211d200ec7dd0dc9001e0038051098e0a6418c87d10f9a0d3a003c0070e1e083a002c5550672001414c8006802b22840544005800a1dc4263800780a2004c0544005800e13c415b85550a46014400980150906121c242809d078603f42158441013200741008691022a0014149817d0222144c01c8375065a02ec03a8461017200a405583110e2a192a03ac00f00fa0aaa00ec01509060f0c2208275013210ac04e80fd000e0adc2aa8523002600741448283036a118411280bb001e0c3c05e400f8552003c1574015800e13c42aa8511067a0cbc0598015014202642aa801300a204540b88147023a1104142846f01620b5c03d807500321b2432a80b50622192a050c3a30fcd005605985550a46042c0508015007102860da8555018202843ec40c18aaa15fa05ac573099d0056100801481671e3400384f10aaa148c28783c708b607fc187851106620f2424b82ff05760e8c2208143042a117421580130053006405c82250caa02d426784eb0bd6181c31d85970341001e2aa8007016600a415e82dd083a23fc3c084410672045404e850f092212241e4409d890611fc1e4402989de103446d873a800f1554291805100260e8c01480c1013a0af416e841d0f0211c40d78099000e031e0e08628800f195437681d30d36178c4578006818303641df801711fe0af2014c0290746155406083c70786036423f8017118a0af2060c19d00520e8c2aa8523002610ac21c8441057a0b7420e88c50222144c3c0848708fe0b2c3e683c905560c3c07e80d906ea09d403e8283044a02ec05ec0b509d618da014c3a30aaa148c00984810912137427984ef057a0b7420e80290f0211c423381a5085602cc0ce82a905560f2418780fd04ea01f41418225016a02ee33a86170c6e036c31940b5803214743a58600816701440098299013202a61138654813b13bc20682b28133155419c40978aaa0ef2003c0070419015e02b808081270c240568092812b016c04040938a320dda047c5190891021e2968658810b14c432c40818a5e196203cc5330cb101de1b5865880e7152c32c407184b61962036c2530cb1018e128865880c3111c32c405f8492196202ec24f0cb1016e221865880b310fc32c405784b21962027c5490cb1013629f86588097151432c404789821962021c4f70cb100fe27a8658806b130c32c402f898a1962016c4f90cb100a6287876f0a2500560db801480470ae40a440218ee201da00fc31f04ad001e0988006801b003402f401b8316017a00bc40d0ef90046000863e801b081c08b400980e2212c40a400382ae0044016400184ce008432a8003001a005c31480010c6e09041e98653080219ac32b4001802e18a40e080210002196427c8655001a000c253801b074a02ec1eb860b003e17ac2fc83d3099e22bc329830f0c96130c0118029005e037c07b80ef0d5a206c00486a3031e1f5c2d5836d06e61aa40cc865701aa14ec25784be805f009c00086590986003405d80170c52000c00d80ff101a04cc07e86c30d56089401f8443087600d408c82bd000a0c1c017816c807f12d431882bc806b130c221843b00720af403483068053130c27c81a30eae06dc12e837300c2117c2984023801a008432a80170c52000c253801f0bd6133c05d83d70c16009c18783d30ca617e400d827b05f606ac19580ff08ca03f436186ab02ae) (ReplayFast.packedGroup 5 0x6008860b0006027c0088201001a0004327802704260582001c653000a195c00880030c15008e0498302800706bc100821f05fe0d0c2aa86b500460d140d380c502f2000a019c20101150016327803107b20012018c05f0ca9004e37a80390d4e05fc04740058c9e03ac0028057001a004c27f83cf0dfa0f742f885f90ca61b642cb86ad0022157401f8605030206d4100822302aa0534067846e802700140208652800b015c002864f07ba00cc00840058026015c00280308027004c02b4005801a193c1e780050cad0076100801c8063000402b86450c9e0f3c1ee80010c1200c431381fb0ee21d4c013805500a61a54033861a80630034018803a807f15743b88339007e090c111402b8ab60c744464015809e0052006c64f00560f74015864f07b6048c341800d0022193c1e8805a805700ac00680110c9e0f3c009805b80b206bc021402180b2013c088846705ba002a00ec027003a022200bc1f9002d0036327805b07ba018c02d805d0022003432783d90042194a019c0eb003210141a382f30b9209fc11e80c6805b00b4019402180421244016806a80430164023802100da1d3c021406b80b2010c37a81b50c1a1864046860680c7016c02e8011000e004a02dc05b00bf006c008405b8056016c02f8688802f013c02c8015002e088a02fc00d068e193c202805d008e00441ed868300b2010c3a7806d00421374016850702be068202dc02b0c9e0174008800707b61a0a015c05b0c15007644082610039005600a8281017e0a0a00ac06d0056005202ec64f00ba067c1e683d10455017632783cf00b7004432a804b0e65015e091865480ab04140e588a1076500ee0f48640802717d4327400d8076004c00880550caa229c0398057010a1204006405784060054065805680ab01dc009801100e601540088013002a032c09782010fe5015e09787f280ab032413087688027004c01dc0110c9e01cc1e783d90ca6016418f803a8027195430580130ca60f6c3274017805a005a022c02d00e20252021c04f095a2304005403f83f20ce40f9822300ce1c8a01dc2e5008a003c051403987d60fa437a403784020324045403380be0202017c16308d100ae3a785fa8007000c0ad4029819215741cb400b808e0054005802180b2013c040401f80aa18f43b881f9035e007c02c804f00ba02041438493018a008200fc0130d1200f430c801907ba19dc00f88af099e053c1878138803f070c00c85e10bd6168436c8597013605a435780e10af6037c01d8167090e1b9200ec22104e9003e00782d100a20d42007c00f0aba0042007c32d001e09141f9833d0082140418780110192))) (q (q (ReplayFast.packedGroup 4 0x24432540018caa00440008009001601442ac400b800200da004c00900260044005855880270024000803900220f9401940098002004c32b85590022002400240138cae0044009865300ce01ac187801c802700042ae81b505ca0b141f9800f01460c3c3a640098c52182c0e083df01ce194c397833d05c500162ae82e5035e00c423840018caa00440098019000e1564100803904ea011c02e8001004e01fc0268063000a002403680ad0109006631480190cad002e02c804f0086014c0dc800a8033004c00c860b06ca011c02c804f00b600b429a86370d4613942fb850307e6008201cc04700c2017a00cc0190cad008e0ef85eb0bc6165c2f9804880330064000864b033622bc2f585e30b2e17cc03780668027089c02b802300ba004c01c803b0579008e02b84c700020c6414c8055090a008a02bc22705760bc402e83190dea0a6402b86c902fe01a407c808e80ab131c02e8299071e015202fc10b00bd01be0ef804880d70ffc3a64001816e0002032c0650001019e07a800080c71cc4000405f8daa000202ec39b0001015e365800080ab1b7c000405386420002020c81f000100ee20c800080630bec000400d882e0002002c4a10001000e24f80018062000c32783dd07b20002001c0030caa00ac00840038c9e0f7430580370021) (ReplayFast.packedGroup 3 0xb8c172855d0186003c3a782c48007001432b800102460814001842f0082137c43985f10db2210c32540058cae1954002860b00ce001c00084b30c96066c01188ae800f195c32a800700130afc00040078002009c0338007006a0de40008201007a00540da804f0446011401240078002080408d83d3013e194c0b081b50d3d000e00188a70096134a002c3d70003004400d8655002200040028007001500160088001000a00f400480170ab1002601e805b0ab10016000803d0012001401f8558800b001400540098002002432b800b0002019401e83470c1610f42c840098012002e01e85588013019400f88730bee)) (q (ReplayFast.packedGroup 1 0x194c0048001000600342aa8201004e06d4017878c8007000c015865500020f4c00080050536194c001831f05c60b943e6816500510016001831f0ca6) (ReplayFast.packedGroup 0 0x22006c32a8001007a0022000c00107a6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472821 : (runProg 6 (evenMask 217) (s2472821,get4 s2472821 0) p2472821).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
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
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h26 h28 h30 h52 h58 h64 h76 h100 h106
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u3 := (R (R Z3921 u42 42) u106 106)
  have u67 := (R (R Z3922 u42 42) u106 106)
  have u33 := (R (R Z4085 u42 42) u106 106)
  have u97 := (R (R Z4086 u42 42) u106 106)
  have u39 := (R (R Z4114 u42 42) u106 106)
  have u103 := (R (R Z4115 u42 42) u106 106)
  have good : Claims4 f s2472821 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),(R u76 Z1437 76),Z2769,Z3883⟩,⟨(R u76 (R Z594 u74 74) 76),Z1654,(R u121 Z2931 121),Z4161⟩,⟨Z926,Z2214,(R (R Z3179 u58 58) u64 64),Z926⟩,⟨(R u71 Z1175 71),(R Z2458 u64 64),Z3424,(R u71 Z1175 71)⟩⟩,⟨⟨(R u76 Z184 76),(R (R Z1547 u78 78) u90 90),Z2795,Z4011⟩,⟨(R u71 Z739 71),(R u100 Z1848 100),(R u121 Z2977 121),(R u71 Z739 71)⟩,⟨(R Z991 u28 28),(R u76 Z2268 76),(R Z3235 u64 64),(R Z991 u28 28)⟩,⟨Z1213,(R u121 Z2525 121),Z3589,Z1213⟩⟩,⟨⟨(R u7 Z342 7),Z1572,Z2839,Z4071⟩,⟨(R u76 Z791 76),(R u37 Z1908 37),(R u121 Z3036 121),(R u76 Z791 76)⟩,⟨(R Z1070 u69 69),(R u14 Z2333 14),Z3295,(R Z1070 u69 69)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2640,Z3689,(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u9 9) u12 12),Z1598,Z2895,Z4143⟩,⟨(R u26 Z866 26),Z2051,(R u57 Z3110 57),(R u26 Z866 26)⟩,⟨Z1129,Z2409,Z3314,Z1129⟩,⟨(R Z1365 u28 28),(R u52 (R Z2670 u36 36) 52),Z3858,(R Z1365 u28 28)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1447,Z2776,Z3984⟩,⟨(R u76 (R Z598 u74 74) 76),Z1658,(R u121 Z2935 121),Z4165⟩,⟨Z948,Z2220,(R (R (R Z3184 u30 30) u58 58) u64 64),Z948⟩,⟨Z1187,Z2463,Z3521,Z1187⟩⟩,⟨⟨(R u14 Z267 14),Z1555,Z2804,(R (R Z4041 u42 42) u106 106)⟩,⟨(R u71 Z746 71),(R (R u100 Z1865 100) u116 116),(R u57 Z3002 57),(R u71 Z746 71)⟩,⟨Z1004,(R u37 Z2285 37),Z3247,Z1004⟩,⟨Z1220,(R Z2566 u58 58),Z3615,Z1220⟩⟩,⟨⟨(R u71 Z365 71),Z1583,(R Z2856 u103 103),Z4077⟩,⟨(R u76 Z803 76),(R u101 Z1934 101),(R u121 Z3040 121),(R u76 Z803 76)⟩,⟨(R Z1075 u69 69),(R u14 Z2349 14),Z3299,(R Z1075 u69 69)⟩,⟨(R u121 Z1274 121),(R Z2644 u116 116),Z3756,(R u121 Z1274 121)⟩⟩,⟨⟨(R u76 Z526 76),Z1614,(R Z2907 u116 116),Z4147⟩,⟨(R u26 Z879 26),(R u100 Z2056 100),(R u57 Z3117 57),(R u26 Z879 26)⟩,⟨(R u7 Z1145 7),Z2415,Z3321,(R u7 Z1145 7)⟩,⟨Z1373,(R u101 Z2729 101),Z3863,Z1373⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1495,Z2784,Z3993⟩,⟨(R u14 (R u10 Z659 10) 14),(R u100 Z1754 100),(R u121 Z2939 121),(R u14 (R u10 Z659 10) 14)⟩,⟨Z958,Z2229,Z3207,Z958⟩,⟨Z1197,Z2482,Z3564,Z1197⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1559,Z2815,Z4046⟩,⟨Z758,(R (R u100 Z1870 100) u116 116),(R u57 Z3012 57),Z758⟩,⟨(R Z1018 u116 116),(R u101 Z2311 101),Z3260,(R Z1018 u116 116)⟩,⟨Z1224,(R Z2591 u116 116),Z3619,Z1224⟩⟩,⟨⟨(R u71 Z369 71),Z1588,Z2863,(R (R Z4135 u42 42) u106 106)⟩,⟨(R u1 Z817 1),(R u101 Z1939 101),(R Z3099 u116 116),(R u1 Z817 1)⟩,⟨Z1104,(R (R Z2380 u78 78) u106 106),Z3303,Z1104⟩,⟨(R u121 Z1280 121),(R u52 Z2651 52),Z3780,(R u121 Z1280 121)⟩⟩,⟨⟨(R Z545 u67 67),Z1634,(R Z2911 u116 116),Z4153⟩,⟨Z897,(R u121 Z2102 121),(R u121 Z3137 121),Z897⟩,⟨(R u71 Z1161 71),Z2424,Z3331,(R u71 Z1161 71)⟩,⟨Z1390,Z2748,Z3873,Z1390⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z1528,Z2791,Z3997⟩,⟨(R u7 Z710 7),(R u100 Z1799 100),(R u121 Z2944 121),(R u7 Z710 7)⟩,⟨(R Z969 u67 67),(R u100 (R u76 Z2258 76) 100),Z3211,(R Z969 u67 67)⟩,⟨Z1205,Z2487,Z3572,Z1205⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1566,Z2833,Z4057⟩,⟨(R u14 Z773 14),(R u101 Z1892 101),(R u121 Z3026 121),(R u14 Z773 14)⟩,⟨(R Z1022 u116 116),(R u101 Z2322 101),Z3291,(R Z1022 u116 116)⟩,⟨Z1228,(R u52 Z2601 52),Z3663,Z1228⟩⟩,⟨⟨(R u65 Z427 65),Z1592,(R Z2883 u64 64),(R (R Z4139 u42 42) u106 106)⟩,⟨(R u65 Z849 65),Z2026,(R Z3103 u116 116),(R u65 Z849 65)⟩,⟨Z1125,Z2388,Z3308,Z1125⟩,⟨Z1358,(R u52 Z2658 52),Z3824,Z1358⟩⟩,⟨⟨(R u76 Z580 76),Z1646,(R u57 Z2924 57),Z4157⟩,⟨(R Z911 u90 90),Z2177,(R u121 Z3144 121),(R Z911 u90 90)⟩,⟨(R u71 Z1169 71),(R Z2434 u103 103),Z3384,(R u71 Z1169 71)⟩,⟨(R u76 Z1426 76),Z2762,Z3879,(R u76 Z1426 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1438,Z2770,Z3886⟩,⟨(R u76 (R Z595 u74 74) 76),Z1655,(R u121 Z2932 121),Z4162⟩,⟨(R Z940 u3 3),Z2217,(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z940 u3 3)⟩,⟨Z1177,(R Z2459 u64 64),Z3501,Z1177⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R (R Z1551 u78 78) u90 90),Z2796,Z4013⟩,⟨(R u71 Z740 71),(R u100 Z1849 100),Z2999,(R u71 Z740 71)⟩,⟨Z998,(R u100 (R u76 Z2269 76) 100),(R Z3236 u64 64),Z998⟩,⟨Z1215,(R u121 Z2529 121),Z3591,Z1215⟩⟩,⟨⟨(R u7 Z343 7),Z1580,Z2841,Z4073⟩,⟨Z794,(R u37 Z1913 37),(R u121 Z3037 121),Z794⟩,⟨(R Z1072 u69 69),(R u14 Z2339 14),Z3296,(R Z1072 u69 69)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z2641 u116 116),Z3716,(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨(R u76 Z522 76),Z1600,Z2899,Z4144⟩,⟨(R u26 Z869 26),Z2053,(R u57 Z3111 57),(R u26 Z869 26)⟩,⟨(R u7 Z1132 7),Z2411,Z3315,(R u7 Z1132 7)⟩,⟨(R Z1366 u28 28),Z2700,Z3859,(R Z1366 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1469 u30 30),Z2780,(R (R Z3990 u42 42) u106 106)⟩,⟨Z644,Z1712,(R u121 Z2936 121),Z4167⟩,⟨Z950,Z2221,Z3204,Z950⟩,⟨Z1191,Z2469,Z3528,Z1191⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z1556,Z2806,Z4042⟩,⟨(R u71 Z748 71),(R (R u100 Z1867 100) u116 116),(R u57 Z3003 57),(R u71 Z748 71)⟩,⟨Z1007,(R u37 Z2291 37),Z3257,Z1007⟩,⟨Z1221,(R Z2588 u116 116),Z3616,Z1221⟩⟩,⟨⟨(R u71 Z366 71),Z1584,(R Z2858 u103 103),(R (R Z4132 u42 42) u106 106)⟩,⟨Z804,(R u101 Z1936 101),(R u121 Z3041 121),Z804⟩,⟨Z1076,Z2358,Z3300,Z1076⟩,⟨(R u121 Z1276 121),(R Z2645 u116 116),Z3760,(R u121 Z1276 121)⟩⟩,⟨⟨(R u76 Z529 76),(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2908 u116 116),Z4149⟩,⟨(R u26 Z882 26),Z2057,(R u57 Z3118 57),(R u26 Z882 26)⟩,⟨(R u7 Z1148 7),Z2418,Z3322,(R u7 Z1148 7)⟩,⟨Z1384,(R u101 Z2732 101),Z3864,Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1496,Z2786,Z3994⟩,⟨(R u14 (R u10 Z665 10) 14),(R (R Z1763 u97 97) u106 106),(R u121 Z2941 121),(R u14 (R u10 Z665 10) 14)⟩,⟨Z961,(R u100 Z2254 100),Z3208,Z961⟩,⟨Z1199,Z2483,Z3566,Z1199⟩⟩,⟨⟨(R u71 Z320 71),Z1560,Z2817,Z4047⟩,⟨(R u14 Z761 14),(R u37 Z1876 37),(R u57 Z3013 57),(R u14 Z761 14)⟩,⟨(R Z1019 u116 116),(R u101 Z2313 101),Z3261,(R Z1019 u116 116)⟩,⟨Z1225,Z2592,Z3620,Z1225⟩⟩,⟨⟨(R u71 Z370 71),Z1589,(R u52 Z2865 52),(R (R Z4136 u42 42) u106 106)⟩,⟨(R u1 Z823 1),(R u101 Z1940 101),(R Z3100 u116 116),(R u1 Z823 1)⟩,⟨Z1106,Z2382,Z3304,Z1106⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R u52 Z2652 52),Z3794,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u76 Z577 76),Z1641,(R u57 Z2919 57),Z4154⟩,⟨Z902,(R u121 Z2106 121),(R u121 Z3138 121),Z902⟩,⟨(R u71 Z1163 71),Z2427,Z3333,(R u71 Z1163 71)⟩,⟨Z1391,Z2753,Z3874,Z1391⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z1530,Z2792,Z3998⟩,⟨(R u7 Z720 7),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u121 Z2945 121),(R u7 Z720 7)⟩,⟨Z970,(R u76 Z2259 76),(R Z3232 u64 64),Z970⟩,⟨Z1209,(R u121 Z2516 121),Z3574,Z1209⟩⟩,⟨⟨Z334,Z1568,Z2834,Z4059⟩,⟨(R u14 Z774 14),(R u101 Z1901 101),(R u121 Z3027 121),(R u14 Z774 14)⟩,⟨(R Z1049 u5 5),Z2325,Z3292,(R Z1049 u5 5)⟩,⟨Z1229,Z2613,Z3665,Z1229⟩⟩,⟨⟨(R u65 Z428 65),Z1594,Z2888,Z4140⟩,⟨(R u65 Z851 65),(R (R Z2034 u36 36) u39 39),(R Z3104 u116 116),(R u65 Z851 65)⟩,⟨Z1126,Z2392,Z3309,Z1126⟩,⟨(R Z1362 u28 28),(R u52 Z2660 52),Z3829,(R Z1362 u28 28)⟩⟩,⟨⟨(R u76 Z591 76),Z1647,(R u57 Z2925 57),Z4158⟩,⟨(R Z915 u90 90),Z2191,(R u121 Z3149 121),(R Z915 u90 90)⟩,⟨(R u71 Z1171 71),Z2435,Z3385,(R u71 Z1171 71)⟩,⟨(R u76 Z1428 76),Z2764,Z3880,(R u76 Z1428 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u76 Z1439 76),Z2771,Z3982⟩,⟨(R u76 (R Z596 u74 74) 76),Z1656,(R u121 Z2933 121),Z4163⟩,⟨Z945,Z2218,(R (R (R Z3181 u30 30) u58 58) u64 64),Z945⟩,⟨Z1182,(R Z2460 u64 64),Z3505,Z1182⟩⟩,⟨⟨(R u100 Z186 100),Z1553,Z2797,Z4034⟩,⟨(R u71 Z742 71),(R u100 Z1853 100),(R u57 Z3000 57),(R u71 Z742 71)⟩,⟨Z999,Z2276,Z3245,Z999⟩,⟨Z1217,Z2541,Z3596,Z1217⟩⟩,⟨⟨(R u7 Z344 7),Z1581,Z2843,Z4075⟩,⟨(R u76 Z801 76),(R u101 Z1932 101),(R u121 Z3038 121),(R u76 Z801 76)⟩,⟨(R Z1073 u69 69),Z2343,Z3297,(R Z1073 u69 69)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z2642 u116 116),Z3718,(R u57 (R u26 Z1244 26) 57)⟩⟩,⟨⟨(R u76 Z523 76),Z1603,Z2900,Z4145⟩,⟨(R u26 Z873 26),(R u100 Z2054 100),(R u57 Z3112 57),(R u26 Z873 26)⟩,⟨(R u7 Z1135 7),Z2412,Z3319,(R u7 Z1135 7)⟩,⟨Z1369,(R u37 Z2703 37),Z3860,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1470 u30 30),Z2781,Z3991⟩,⟨(R u14 (R u10 Z653 10) 14),(R u100 Z1750 100),(R u121 Z2937 121),(R u14 (R u10 Z653 10) 14)⟩,⟨Z952,Z2222,Z3205,Z952⟩,⟨Z1193,Z2472,Z3545,Z1193⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z1557,Z2808,Z4043⟩,⟨(R u71 Z749 71),(R (R u100 Z1868 100) u116 116),(R u57 Z3010 57),(R u71 Z749 71)⟩,⟨Z1008,(R u101 Z2304 101),Z3258,Z1008⟩,⟨Z1222,(R Z2589 u116 116),Z3617,Z1222⟩⟩,⟨⟨(R u71 Z367 71),Z1585,Z2859,(R (R Z4133 u42 42) u106 106)⟩,⟨(R Z808 u78 78),(R u101 Z1937 101),Z3052,(R Z808 u78 78)⟩,⟨Z1080,Z2369,Z3301,Z1080⟩,⟨(R u121 Z1277 121),(R u52 Z2648 52),Z3762,(R u121 Z1277 121)⟩⟩,⟨⟨Z535,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2909,Z4151⟩,⟨Z891,(R Z2061 u103 103),(R u121 Z3132 121),Z891⟩,⟨(R u7 Z1149 7),Z2420,Z3327,(R u7 Z1149 7)⟩,⟨Z1388,(R u101 Z2734 101),Z3866,Z1388⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1498,Z2788,Z3995⟩,⟨Z705,Z1765,(R u121 Z2942 121),Z705⟩,⟨(R Z964 u67 67),(R u76 Z2256 76),Z3209,(R Z964 u67 67)⟩,⟨Z1200,Z2484,Z3568,Z1200⟩⟩,⟨⟨(R u71 Z321 71),Z1562,Z2824,Z4048⟩,⟨Z768,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z3014 57),Z768⟩,⟨(R Z1020 u116 116),(R u101 Z2316 101),Z3262,(R Z1020 u116 116)⟩,⟨Z1226,(R Z2593 u116 116),Z3644,Z1226⟩⟩,⟨⟨Z386,Z1590,(R u52 Z2866 52),(R (R Z4137 u42 42) u106 106)⟩,⟨(R u65 Z840 65),Z1957,Z3101,(R u65 Z840 65)⟩,⟨Z1113,Z2383,Z3305,Z1113⟩,⟨Z1341,(R u52 Z2654 52),Z3816,Z1341⟩⟩,⟨⟨(R u76 Z578 76),Z1642,(R u57 Z2922 57),Z4155⟩,⟨Z903,(R u121 Z2109 121),(R u121 Z3142 121),Z903⟩,⟨(R u71 Z1165 71),(R Z2430 u103 103),Z3339,(R u71 Z1165 71)⟩,⟨Z1392,Z2755,Z3875,Z1392⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z1535,Z2793,Z4002⟩,⟨(R u7 Z723 7),(R u100 Z1845 100),(R u121 Z2973 121),(R u7 Z723 7)⟩,⟨Z971,(R u100 Z2266 100),(R Z3233 u64 64),Z971⟩,⟨Z1210,(R u121 Z2519 121),Z3575,Z1210⟩⟩,⟨⟨(R u7 Z339 7),Z1569,Z2836,Z4063⟩,⟨Z778,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z3028 121),Z778⟩,⟨Z1054,Z2329,Z3293,Z1054⟩,⟨Z1232,Z2636,Z3668,Z1232⟩⟩,⟨⟨Z493,Z1595,Z2889,Z4141⟩,⟨Z859,(R u100 Z2049 100),Z3105,Z859⟩,⟨Z1127,Z2394,Z3310,Z1127⟩,⟨(R Z1363 u28 28),(R u52 Z2662 52),Z3830,(R Z1363 u28 28)⟩⟩,⟨⟨(R u76 Z592 76),Z1651,(R u57 Z2928 57),Z4159⟩,⟨Z917,Z2193,(R u121 Z3150 121),Z917⟩,⟨(R u71 Z1172 71),Z2440,Z3388,(R u71 Z1172 71)⟩,⟨Z1429,Z2767,Z3881,Z1429⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u76 Z1440 76),Z2773,Z3983⟩,⟨(R u76 Z597 76),Z1657,(R u121 Z2934 121),Z4164⟩,⟨Z947,Z2219,(R (R Z3183 u30 30) u58 58),Z947⟩,⟨Z1184,(R Z2461 u64 64),Z3515,Z1184⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z1554,Z2798,Z4035⟩,⟨(R u71 Z745 71),(R u100 Z1859 100),(R u57 Z3001 57),(R u71 Z745 71)⟩,⟨Z1002,(R u37 Z2278 37),Z3246,Z1002⟩,⟨Z1219,(R u52 Z2554 52),Z3614,Z1219⟩⟩,⟨⟨(R u71 Z362 71),Z1582,Z2850,Z4076⟩,⟨(R u76 Z802 76),(R u101 Z1933 101),(R u121 Z3039 121),(R u76 Z802 76)⟩,⟨(R Z1074 u69 69),(R u14 Z2345 14),Z3298,(R Z1074 u69 69)⟩,⟨(R u57 Z1248 57),(R Z2643 u116 116),Z3755,(R u57 Z1248 57)⟩⟩,⟨⟨(R u76 Z525 76),Z1606,(R Z2906 u116 116),Z4146⟩,⟨(R u26 Z875 26),(R u100 Z2055 100),(R u57 Z3116 57),(R u26 Z875 26)⟩,⟨(R u7 Z1139 7),Z2414,Z3320,(R u7 Z1139 7)⟩,⟨Z1372,(R u37 Z2710 37),Z3861,Z1372⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1475,Z2783,Z3992⟩,⟨(R u14 Z656 14),(R u100 Z1751 100),(R u121 Z2938 121),(R u14 Z656 14)⟩,⟨Z956,Z2223,Z3206,Z956⟩,⟨Z1196,Z2481,Z3563,Z1196⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1558,Z2811,Z4044⟩,⟨(R u71 Z751 71),(R (R u100 Z1869 100) u116 116),(R u57 Z3011 57),(R u71 Z751 71)⟩,⟨Z1017,(R u101 Z2307 101),Z3259,Z1017⟩,⟨Z1223,(R Z2590 u116 116),Z3618,Z1223⟩⟩,⟨⟨(R u71 Z368 71),Z1586,(R u52 Z2860 52),(R (R Z4134 u42 42) u106 106)⟩,⟨(R u1 Z814 1),(R u101 Z1938 101),(R (R (R Z3075 u28 28) u58 58) u64 64),(R u1 Z814 1)⟩,⟨(R Z1100 u30 30),(R (R Z2377 u78 78) u106 106),Z3302,(R Z1100 u30 30)⟩,⟨(R u121 Z1279 121),(R u52 Z2649 52),Z3763,(R u121 Z1279 121)⟩⟩,⟨⟨Z538,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2910 u116 116),Z4152⟩,⟨Z894,(R u57 Z2076 57),(R u121 Z3136 121),Z894⟩,⟨(R u71 Z1158 71),Z2421,Z3328,(R u71 Z1158 71)⟩,⟨Z1389,(R u101 Z2742 101),Z3868,Z1389⟩⟩⟩,⟨⟨⟨Z179,Z1499,Z2790,Z3996⟩,⟨(R u7 Z707 7),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),(R u121 Z2943 121),(R u7 Z707 7)⟩,⟨(R Z966 u67 67),(R u100 Z2257 100),Z3210,(R Z966 u67 67)⟩,⟨Z1202,Z2486,Z3570,Z1202⟩⟩,⟨⟨(R u71 Z330 71),Z1563,(R Z2829 u39 39),(R (R Z4056 u42 42) u106 106)⟩,⟨(R u14 Z772 14),(R u101 Z1891 101),(R u57 Z3015 57),(R u14 Z772 14)⟩,⟨(R Z1021 u116 116),(R u101 Z2320 101),Z3263,(R Z1021 u116 116)⟩,⟨Z1227,Z2594,Z3645,Z1227⟩⟩,⟨⟨(R u65 Z424 65),Z1591,(R u52 Z2872 52),(R (R Z4138 u42 42) u106 106)⟩,⟨(R u65 Z843 65),Z2011,(R Z3102 u116 116),(R u65 Z843 65)⟩,⟨Z1124,Z2385,Z3307,Z1124⟩,⟨Z1353,(R u52 Z2656 52),Z3820,Z1353⟩⟩,⟨⟨(R u76 Z579 76),Z1643,(R u57 Z2923 57),Z4156⟩,⟨Z906,Z2170,(R u121 Z3143 121),Z906⟩,⟨(R u71 Z1167 71),(R Z2432 u103 103),Z3382,(R u71 Z1167 71)⟩,⟨Z1425,Z2758,Z3876,Z1425⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z1541,Z2794,(R (R Z4008 u42 42) u106 106)⟩,⟨(R u71 Z736 71),(R u100 Z1846 100),(R u121 Z2974 121),(R u71 Z736 71)⟩,⟨(R u52 Z977 52),(R u100 (R u76 Z2267 76) 100),(R Z3234 u64 64),(R u52 Z977 52)⟩,⟨Z1212,(R u121 Z2523 121),Z3579,Z1212⟩⟩,⟨⟨(R u7 Z341 7),Z1571,Z2837,(R (R Z4070 u42 42) u106 106)⟩,⟨(R u76 Z790 76),(R u37 Z1907 37),(R u121 Z3029 121),(R u76 Z790 76)⟩,⟨Z1058,Z2332,Z3294,Z1058⟩,⟨Z1235,Z2639,Z3670,Z1235⟩⟩,⟨⟨Z512,Z1597,Z2894,Z4142⟩,⟨Z864,(R u100 Z2050 100),(R u57 Z3106 57),Z864⟩,⟨Z1128,(R Z2404 u39 39),Z3312,Z1128⟩,⟨(R Z1364 u28 28),(R u52 Z2665 52),Z3854,(R Z1364 u28 28)⟩⟩,⟨⟨(R u76 (R Z593 u74 74) 76),Z1653,(R u121 Z2930 121),Z4160⟩,⟨Z922,Z2195,Z3158,Z922⟩,⟨(R u71 Z1174 71),(R Z2456 u64 64),Z3390,(R u71 Z1174 71)⟩,⟨(R u76 Z1430 76),Z2768,Z3882,(R u76 Z1430 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472821 ok2472821)
