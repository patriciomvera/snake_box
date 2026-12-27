import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1321364 : Store4 := (node (node (node (node (node (lf 155653) (lf 62125695688749) (lf 66527500755017) (lf 136349911810076)) (node (lf 29138736029701) (lf 1116992775226982552) (lf 17249018089) (lf 136353669906516)) (node (lf 8117414157133615939724) (lf 128107668971721) (lf 3457315) (lf 8117414157133615939724)) (node (lf 12148088997) (lf 123709622395033) (lf 3490135) (lf 12148088997))) (node (node (lf 13745036271621) (lf 7084346957107568115856) (lf 16712081641) (lf 116559775957036)) (node (lf 117110136316053) (lf 12684992669) (lf 17248952513) (lf 117110136316053)) (node (lf 14966841503) (lf 1513262256791027728) (lf 3473717) (lf 14966841503)) (node (lf 10847144912193109426215) (lf 1843421) (lf 3457383) (lf 10847144912193109426215))) (node (node (lf 11611119757) (lf 103915996881045) (lf 7584211047) (lf 105565330604086)) (node (lf 118209782161559) (lf 1441187618913386528) (lf 3547567) (lf 118209782161559)) (node (lf 53330676293649) (lf 121510599237829) (lf 3350935) (lf 53330676293649)) (node (lf 10920940892388331913224) (lf 53332689952801) (lf 3506553) (lf 10920940892388331913224))) (node (node (lf 11879456909) (lf 16711688375) (lf 141303419314353) (lf 109964048269376)) (node (lf 14563942553) (lf 179227241136199) (lf 3211543) (lf 14563942553)) (node (lf 11476967587) (lf 122060220711062) (lf 3457353) (lf 11476967587)) (node (lf 846773498580074636) (lf 1605796) (lf 109961363914776) (lf 846773498580074636)))) (node (node (node (lf 1335429) (lf 35737416605737) (lf 66528037642281) (lf 109962437656616)) (node (lf 46732801187861) (lf 35738221977645) (lf 2105533) (lf 136354475212896)) (node (lf 4228128799) (lf 8560262142083443769480) (lf 3309863) (lf 4228128799)) (node (lf 12148056197) (lf 9150593986187843141784) (lf 3195229) (lf 12148056197))) (node (node (lf 22541666230281) (lf 3557187603) (lf 16712016041) (lf 136350985551916)) (node (lf 7822230218758660702340) (lf 4362592311) (lf 3187075) (lf 7822230218758660702340)) (node (lf 35736342749209) (lf 132506252353737) (lf 3408183) (lf 35736342749209)) (node (lf 100617059360931) (lf 14832803997) (lf 3441009) (lf 100617059360931))) (node (node (lf 1302673) (lf 1396149973036711974) (lf 7449927727) (lf 123157516910646)) (node (lf 13745439023113) (lf 17248559265) (lf 3260681) (lf 13745439023113)) (node (lf 88521223381137) (lf 120960574849172) (lf 3473729) (lf 88521223381137)) (node (lf 58826892337187) (lf 1585320401323032608) (lf 3416479) (lf 58826892337187))) (node (node (lf 1543675923) (lf 12953493673) (lf 1153054011328954544) (lf 126456722931776)) (node (lf 1270064574955216914) (lf 15436792007) (lf 3375385) (lf 1270064574955216914)) (node (lf 29139809902627) (lf 136904298930391) (lf 3195211) (lf 29139809902627)) (node (lf 4228243495) (lf 13208364209916567371814) (lf 131951596797976) (lf 4228243495)))) (node (node (node (lf 2483101701) (lf 35737416572945) (lf 16712016103) (lf 126455112319016)) (node (lf 117108257235091) (lf 1423172670715232300) (lf 25636487262) (lf 117108257235091)) (node (lf 6375858207) (lf 1810629) (lf 3522857) (lf 6375858207)) (node (lf 56627600613411) (lf 1810525) (lf 3375457) (lf 56627600613411))) (node (node (lf 110511187370117) (lf 33538661720085) (lf 136904835670185) (lf 109963242962996)) (node (lf 30238650343447) (lf 4228309023) (lf 3260675) (lf 30238650343447)) (node (lf 35736342732825) (lf 6107619411) (lf 3522871) (lf 35736342732825)) (node (lf 1384489) (lf 6510338139) (lf 3539313) (lf 1384489))) (node (node (lf 1187857) (lf 12282290327) (lf 62129856913489) (lf 1572928)) (node (lf 1261025489527685128) (lf 178125716103172) (lf 3211535) (lf 1261025489527685128)) (node (lf 8265006124671624773784) (lf 1540282755446358086) (lf 3178821) (lf 8265006124671624773784)) (node (lf 59927477755949) (lf 9445746396616225063072) (lf 3473791) (lf 59927477755949))) (node (node (lf 84672462880915) (lf 16711590057) (lf 203416228479026) (lf 123158724870216)) (node (lf 33537319477269) (lf 44535120437257) (lf 3490073) (lf 33537319477269)) (node (lf 29140078338053) (lf 136903762043033) (lf 3211601) (lf 29140078338053)) (node (lf 12819243183) (lf 130857454854310) (lf 98966515908636) (lf 12819243183)))) (node (node (node (lf 13221568645) (lf 91882494582086001678942224) (lf 132506789404873) (lf 100067101294636)) (node (lf 86321931657349) (lf 12953559213) (lf 17249018097) (lf 86321931657349)) (node (lf 10671579287) (lf 62128917192777) (lf 3309873) (lf 10671579287)) (node (lf 30239724199971) (lf 53332555767837) (lf 3514795) (lf 30239724199971))) (node (node (lf 1206980094371930116) (lf 11363464594523139899412) (lf 1957999) (lf 126455917625396)) (node (lf 47832447049751) (lf 35738356260897) (lf 3416479) (lf 47832447049751)) (node (lf 53330676293661) (lf 1531274456545771588) (lf 3277117) (lf 53330676293661)) (node (lf 10920688686960707141640) (lf 15034212510) (lf 3408249) (lf 10920688686960707141640))) (node (node (lf 3288604689) (lf 12282405017) (lf 13577312605488510992464) (lf 1835104)) (node (lf 119307817394327) (lf 1630279) (lf 3326223) (lf 119307817394327)) (node (lf 2617548835) (lf 122060287959238) (lf 3227975) (lf 2617548835)) (node (lf 6936768500368374268044) (lf 15637979301) (lf 92369177608216) (lf 6936768500368374268044))) (node (node (lf 29139004465171) (lf 16711688345) (lf 3080313) (lf 117661971955796)) (node (lf 103914386137229) (lf 12101532530700077023240) (lf 3522845) (lf 103914386137229)) (node (lf 11611185315) (lf 136903762026697) (lf 3490133) (lf 11611185315)) (node (lf 16040452263) (lf 1908841) (lf 116558702215196) (lf 16040452263))))) (node (node (node (node (lf 286739) (lf 35737416622121) (lf 66527500754985) (lf 98967321215016)) (node (lf 46730922074117) (lf 1116998272919339160) (lf 17249018073) (lf 126458199326806)) (node (lf 8117414155484147122316) (lf 8560262142083443769540) (lf 3260709) (lf 8117414155484147122316)) (node (lf 11342749829) (lf 136904298930329) (lf 3539287) (lf 11342749829))) (node (node (lf 22541129293829) (lf 8855301943827497287824) (lf 16175145161) (lf 117659287601196)) (node (lf 99516339626117) (lf 864795044384964764) (lf 17248821441) (lf 99516339626117)) (node (lf 1318945) (lf 1513271052884049936) (lf 3506485) (lf 1318945)) (node (lf 10847144912193109418018) (lf 15101304989) (lf 3539303) (lf 10847144912193109418018))) (node (node (lf 253969) (lf 103366241058964) (lf 7584210991) (lf 109963377180726)) (node (lf 118209782145171) (lf 12953559217) (lf 3383707) (lf 118209782145171)) (node (lf 87046200935750735069642768) (lf 120960776315076) (lf 3375425) (lf 87046200935750735069642768)) (node (lf 11342766245) (lf 1585320401457348688) (lf 3539321) (lf 11342766245))) (node (node (lf 10805715081) (lf 12282306713) (lf 1153054011731804368) (lf 116561118134336)) (node (lf 14563877001) (lf 127008023060679) (lf 3227927) (lf 14563877001)) (node (lf 11476983971) (lf 119311441764553) (lf 3490121) (lf 11476983971)) (node (lf 3288719399) (lf 1892455) (lf 116558433779736) (lf 3288719399)))) (node (node (node (lf 1335443) (lf 62125695672361) (lf 62129453998121) (lf 116559507521576)) (node (lf 46732801122309) (lf 35738221977629) (lf 1810621) (lf 131956831289446)) (node (lf 6375612447) (lf 8560262142083443753096) (lf 3408169) (lf 6375612447)) (node (lf 6641602578041397330052) (lf 9150593986187708924056) (lf 3277151) (lf 6641602578041397330052))) (node (node (lf 40133852274697) (lf 3691405347) (lf 15638012073) (lf 100067638165556)) (node (lf 1237015) (lf 4362592303) (lf 3195139) (lf 1237015)) (node (lf 53328528793625) (lf 5839167571) (lf 3424567) (lf 53328528793625)) (node (lf 127005875298467) (lf 1810589) (lf 3457393) (lf 127005875298467))) (node (node (lf 1433745) (lf 1396149973036711958) (lf 16108085422) (lf 126456051843126)) (node (lf 18143619751945) (lf 9445602264933595480224) (lf 3178765) (lf 18143619751945)) (node (lf 106113677893785) (lf 990910679573102740) (lf 3506497) (lf 106113677893785)) (node (lf 11678343330) (lf 8302034753247350751392) (lf 3359103) (lf 11678343330))) (node (node (lf 3422740499) (lf 12953493657) (lf 811091) (lf 131954281152576)) (node (lf 87421711769747) (lf 1646665) (lf 3408153) (lf 87421711769747)) (node (lf 29140078338083) (lf 123709622509721) (lf 3244363) (lf 29140078338083)) (node (lf 7449468967) (lf 13208337187768711561254) (lf 136349643374616) (lf 7449468967)))) (node (node (node (lf 4630585349) (lf 62126769446953) (lf 15638257865) (lf 131952670539816)) (node (lf 99516339626131) (lf 1423172670715166748) (lf 25636487230) (lf 99516339626131)) (node (lf 86441664369572614550798358) (lf 1613965) (lf 3522861) (lf 86441664369572614550798358)) (node (lf 30239724216359) (lf 53332555817045) (lf 3408225) (lf 30239724216359))) (node (node (lf 110511187435657) (lf 1387141674136125476) (lf 9150666052579047833768) (lf 116560312827956)) (node (lf 47830836387863) (lf 11732417495893667069982) (lf 3293443) (lf 47830836387863)) (node (lf 53328528777241) (lf 1744981) (lf 3178813) (lf 53328528777241)) (node (lf 26940786663461) (lf 6510338135) (lf 3359091) (lf 26940786663461))) (node (node (lf 2214731785) (lf 104465886920854) (lf 62129856913457) (lf 1638472)) (node (lf 1261025489527668744) (lf 1646789) (lf 3244303) (lf 1261025489527668744)) (node (lf 8265006124671624741008) (lf 1540282755446358038) (lf 3195205) (lf 8265006124671624741008)) (node (lf 90673421184014633310388236) (lf 7181492323) (lf 3506559) (lf 90673421184014633310388236))) (node (node (lf 1220629) (lf 16711590041) (lf 2039929) (lf 126457259802696)) (node (lf 51131384602653) (lf 57729796874249) (lf 3522841) (lf 51131384602653)) (node (lf 10773096719422698307588) (lf 123709622493385) (lf 3342673) (lf 10773096719422698307588)) (node (lf 16040468655) (lf 1071984270166769830) (lf 100066027552796) (lf 16040468655)))) (node (node (node (lf 11074183301) (lf 106114751766697) (lf 136904835915977) (lf 1409068)) (node (lf 99516339658901) (lf 12953559197) (lf 17249018081) (lf 99516339658901)) (node (lf 12819095707) (lf 53331750363153) (lf 3375413) (lf 12819095707)) (node (lf 56628540137507) (lf 1567305453124927516) (lf 3539297) (lf 56628540137507))) (node (node (lf 1206988891270258692) (lf 1387141674136010772) (lf 62129856929895) (lf 131953475846196)) (node (lf 10256632915856673923090) (lf 1441187619047702576) (lf 3449251) (lf 10256632915856673923090)) (node (lf 35736342700049) (lf 1531274456545771540) (lf 3309885) (lf 35736342700049)) (node (lf 10920940892388331929636) (lf 1843297) (lf 3424633) (lf 10920940892388331929636))) (node (node (lf 5436088337) (lf 16711606453) (lf 13577312605488510992432) (lf 1884262)) (node (lf 14563877015) (lf 56630687899719) (lf 3440913) (lf 14563877015)) (node (lf 3422871587) (lf 999917878962077846) (lf 3260743) (lf 3422871587)) (node (lf 846773498580123812) (lf 1900740) (lf 98966247473176) (lf 846773498580123812))) (node (node (lf 46732801122323) (lf 16711491737) (lf 25233924200) (lf 123159530176596)) (node (lf 121506572181645) (lf 12101532530700077006856) (lf 3440927) (lf 121506572181645)) (node (lf 12148056227) (lf 119311307448473) (lf 3359063) (lf 12148056227)) (node (lf 16040583343) (lf 66528037642343) (lf 117658213859356) (lf 16040583343))))) (node (node (node (node (lf 141839281831940) (lf 62125695688745) (lf 57731273269289) (lf 100066832859176)) (node (lf 46732801155093) (lf 1116998272785121432) (lf 140754200363224) (lf 136353804124246)) (node (lf 8117414157133615890572) (lf 7969930299079227113608) (lf 3227943) (lf 8117414157133615890572)) (node (lf 12148121765) (lf 136903761928345) (lf 3359067) (lf 12148121765))) (node (node (lf 22541666164741) (lf 3691421747) (lf 16175145129) (lf 123156845821996)) (node (lf 117108525670533) (lf 1564735) (lf 1157561459784024256) (lf 117108525670533)) (node (lf 35736342749213) (lf 15101206729) (lf 3522869) (lf 35736342749213)) (node (lf 127004935774371) (lf 1810645) (lf 3285391) (lf 127004935774371))) (node (node (lf 385055) (lf 1499191) (lf 7449960551) (lf 116560447045686)) (node (lf 1253401) (lf 12953559201) (lf 3178761) (lf 1253401)) (node (lf 88521357631641) (lf 120960776315028) (lf 3408193) (lf 88521357631641)) (node (lf 15637749925) (lf 1585320401457348640) (lf 3187075) (lf 15637749925))) (node (node (lf 11879587985) (lf 16711606441) (lf 1085498367650955440) (lf 117660629778496)) (node (lf 7969714099905612644488) (lf 14362935495) (lf 3277079) (lf 7969714099905612644488)) (node (lf 93469629776035) (lf 136903762043093) (lf 3539273) (lf 93469629776035)) (node (lf 4228259887) (lf 61029808136231) (lf 117657945423896) (lf 4228259887)))) (node (node (node (lf 10872832132) (lf 35737416605713) (lf 66527500509225) (lf 117659019165736)) (node (lf 83418980732527781374738436) (lf 35738221912093) (lf 17181671612) (lf 136354877866086)) (node (lf 4228112407) (lf 22146793562) (lf 3424553) (lf 4228112407)) (node (lf 1368103) (lf 6376104027) (lf 3318163) (lf 1368103))) (node (node (lf 40134926082057) (lf 3691405331) (lf 136905372803273) (lf 1474612)) (node (lf 30238247673875) (lf 4362592287) (lf 3227907) (lf 30238247673875)) (node (lf 53330676293663) (lf 6107603027) (lf 3473719) (lf 53330676293663)) (node (lf 127005875364007) (lf 1826911) (lf 3482023) (lf 127005875364007))) (node (node (lf 1433759) (lf 1396146124410372118) (lf 16040902830) (lf 131953610063926)) (node (lf 1261025489527685140) (lf 1613893) (lf 3260685) (lf 1261025489527685140)) (node (lf 123705863938201) (lf 1761367) (lf 3522881) (lf 123705863938201)) (node (lf 1417261) (lf 9445746397716005126304) (lf 3383707) (lf 1417261))) (node (node (lf 5570224147) (lf 16711688373) (lf 811059) (lf 116561655005256)) (node (lf 10604470418) (lf 40136939708425) (lf 3424537) (lf 10604470418)) (node (lf 29140078370853) (lf 136903762043081) (lf 3342667) (lf 29140078370853)) (node (lf 7449600047) (lf 13208364209916567142438) (lf 92369446043676) (lf 7449600047)))) (node (node (node (lf 2483200005) (lf 62125695639569) (lf 15638257833) (lf 136350717116456)) (node (lf 117108525670547) (lf 1423171020843745308) (lf 25636356158) (lf 117108525670547)) (node (lf 12819112095) (lf 120960239304844) (lf 3178801) (lf 12819112095)) (node (lf 56628003282983) (lf 53332555816989) (lf 3440993) (lf 56628003282983))) (node (node (lf 756688309946753156) (lf 1387141674136125460) (lf 7449960547) (lf 117659824472116)) (node (lf 47832447000599) (lf 1581121) (lf 3326211) (lf 47832447000599)) (node (lf 35736342732817) (lf 51132995624981) (lf 3195197) (lf 35736342732817)) (node (lf 26940786663433) (lf 6510338079) (lf 3252619) (lf 26940786663433))) (node (node (lf 3288473609) (lf 12953510069) (lf 62129856716849) (lf 1736788)) (node (lf 10268893333) (lf 14295834821) (lf 3260687) (lf 10268893333)) (node (lf 8265006124671490523280) (lf 1540278906820018198) (lf 3227973) (lf 8265006124671490523280)) (node (lf 103915728511141) (lf 6913024035) (lf 3539327) (lf 103915728511141))) (node (node (lf 29138736029715) (lf 12953395353) (lf 25233924200) (lf 131954818023496)) (node (lf 85837127663781805736280084) (lf 12101532530700077023300) (lf 3277083) (lf 85837127663781805736280084)) (node (lf 11342749859) (lf 136904298930389) (lf 3391829) (lf 11342749859)) (node (lf 12819226795) (lf 127558852591782) (lf 1277980) (lf 12819226795)))) (node (node (node (lf 13221798021) (lf 132503030833321) (lf 136904835915945) (lf 105564659515436)) (node (lf 117108525703317) (lf 12685058221) (lf 17249018049) (lf 117108525703317)) (node (lf 14966579355) (lf 62127843385361) (lf 3391797) (lf 14966579355)) (node (lf 56628540203047) (lf 1567303803656110108) (lf 3359079) (lf 56628540203047))) (node (node (lf 95118293049477) (lf 12685058213) (lf 7584211051) (lf 136351522422836)) (node (lf 10256777031044749778962) (lf 1441187619047702560) (lf 3482023) (lf 10256777031044749778962)) (node (lf 53328528744465) (lf 1531270608053633044) (lf 3326269) (lf 53328528744465)) (node (lf 10920940888539839889416) (lf 53332690051153) (lf 3449251) (lf 10920940888539839889416))) (node (node (lf 5436219409) (lf 12953510057) (lf 13577312605488242360368) (lf 1966192)) (node (lf 10805780629) (lf 179226167279687) (lf 3490065) (lf 10805780629)) (node (lf 87650737709102135901454371) (lf 122060287959190) (lf 3342663) (lf 87650737709102135901454371)) (node (lf 846773498580123788) (lf 1900708) (lf 100065759117336) (lf 846773498580123788))) (node (node (lf 29139004497941) (lf 864791196094234776) (lf 25233924200) (lf 126458065109076)) (node (lf 8117288054694580748428) (lf 110514274869385) (lf 3178785) (lf 8117288054694580748428)) (node (lf 99517413531813) (lf 136903762026649) (lf 3408215) (lf 99517413531813)) (node (lf 1450033) (lf 62129454243913) (lf 123155772080156) (lf 1450033))))) (node (node (node (node (lf 1204357) (lf 62126769446959) (lf 66528037642313) (lf 1376296)) (node (lf 29139004465157) (lf 1548349) (lf 2105565) (lf 126458870415456)) (node (lf 2214846487) (lf 8560262138234951729288) (lf 3260711) (lf 2214846487)) (node (lf 11611185285) (lf 9150593986187843240136) (lf 3178845) (lf 11611185285))) (node (node (lf 40134925950981) (lf 3557187619) (lf 16712016073) (lf 131952938975276)) (node (lf 6641530511650192507012) (lf 35738356211743) (lf 3162371) (lf 6641530511650192507012)) (node (lf 53328528793629) (lf 16175079633) (lf 3359031) (lf 53328528793629)) (node (lf 127005875314855) (lf 14832803997) (lf 3375473) (lf 127005875314855))) (node (node (lf 148437157003280) (lf 34638307581975) (lf 7449960495) (lf 117659958689846)) (node (lf 18143619768341) (lf 17248559281) (lf 3211529) (lf 18143619768341)) (node (lf 123705863954589) (lf 118761551593620) (lf 3440961) (lf 123705863954589)) (node (lf 8560081976655523119240) (lf 1585320401457250336) (lf 3219847) (lf 8560081976655523119240))) (node (node (lf 1204243) (lf 16711606425) (lf 1153054011731607728) (lf 123158187999296)) (node (lf 1269787) (lf 15436677319) (lf 3326231) (lf 1269787)) (node (lf 1351717) (lf 119311441764505) (lf 3162443) (lf 1351717)) (node (lf 7449485359) (lf 13208364209916567371846) (lf 126454038577176) (lf 7449485359)))) (node (node (node (lf 1409359877) (lf 62126769446957) (lf 16175145191) (lf 123156577386536)) (node (lf 86321931657363) (lf 33538661785629) (lf 7449862207) (lf 136355548954736)) (node (lf 6375596055) (lf 1712325) (lf 3457321) (lf 6375596055)) (node (lf 30239321546787) (lf 12765570287955625000986) (lf 3342687) (lf 30239321546787))) (node (node (lf 9740205152083120300036) (lf 1482805) (lf 136905372803241) (lf 105565196386356)) (node (lf 47830433718291) (lf 4228309039) (lf 3252619) (lf 47830433718291)) (node (lf 18143888220177) (lf 5704933395) (lf 3506487) (lf 18143888220177)) (node (lf 819750800968704162) (lf 53332690034775) (lf 3506545) (lf 819750800968704162))) (node (node (lf 11678236816) (lf 1396149973036613654) (lf 1974385) (lf 136351656640566)) (node (lf 1261021641035644936) (lf 46734143692805) (lf 3162383) (lf 1261021641035644936)) (node (lf 123705863938193) (lf 52232641372183) (lf 3547567) (lf 123705863938193)) (node (lf 33538393350181) (lf 9445746397715736690848) (lf 3441023) (lf 33538393350181))) (node (node (lf 10403111059) (lf 12148088985) (lf 679987) (lf 117661166649416)) (node (lf 1286173) (lf 44535120453641) (lf 3473689) (lf 1286173)) (node (lf 29139809902597) (lf 119311441666201) (lf 3178833) (lf 29139809902597)) (node (lf 11879702695) (lf 130857454854342) (lf 94568469331996) (lf 11879702695)))) (node (node (node (lf 4630814725) (lf 62126769446929) (lf 136905372803303) (lf 98967589650476)) (node (lf 117110136283283) (lf 12953559221) (lf 210014103650366) (lf 117110136283283)) (node (lf 14966595743) (lf 1712209) (lf 3260721) (lf 14966595743)) (node (lf 56628540153895) (lf 51133398294557) (lf 3490145) (lf 56628540153895))) (node (node (lf 1155085) (lf 1387137825643986964) (lf 62129722712109) (lf 123157382692916)) (node (lf 47832446984211) (lf 35738356260913) (lf 3350935) (lf 47832446984211)) (node (lf 53328528777233) (lf 51132995510293) (lf 3244349) (lf 53328528777233)) (node (lf 26940786647049) (lf 12913153249393756520478) (lf 3375481) (lf 26940786647049))) (node (node (lf 5435957257) (lf 12282405033) (lf 62129454063665) (lf 1753174)) (node (lf 119307280507029) (lf 1745093) (lf 3293455) (lf 119307280507029)) (node (lf 1335331) (lf 1540282755446259734) (lf 3211591) (lf 1335331)) (node (lf 103915460010125) (lf 7181459491) (lf 85772107743256) (lf 103915460010125))) (node (node (lf 46730922074131) (lf 16711688361) (lf 25233924200) (lf 136352864600136)) (node (lf 88521223348365) (lf 12101532526851584983048) (lf 3490077) (lf 88521223348365)) (node (lf 99517413499043) (lf 123709622493337) (lf 3424597) (lf 99517413499043)) (node (lf 12819226791) (lf 130857387475110) (lf 105563585773596) (lf 12819226791)))) (node (node (node (lf 1122313) (lf 132504104607913) (lf 128108608430249) (lf 109962706092076)) (node (lf 117108257235077) (lf 12685058205) (lf 17248952545) (lf 117108257235077)) (node (lf 14966579351) (lf 62128917192721) (lf 3424565) (lf 14966579351)) (node (lf 10846928735012546469922) (lf 15101305045) (lf 3424615) (lf 10846928735012546469922))) (node (node (lf 10537246853) (lf 12685058197) (lf 62129856929839) (lf 1490998)) (node (lf 10256777044239291965458) (lf 1441187619047604256) (lf 3514795) (lf 10256777044239291965458)) (node (lf 53330676293657) (lf 1531274456545656852) (lf 3309887) (lf 53330676293657)) (node (lf 10920940892388331929608) (lf 53332690051105) (lf 3473785) (lf 10920940892388331929608))) (node (node (lf 82209907429036952849055752) (lf 12953510041) (lf 141303419314385) (lf 2031736)) (node (lf 14563877013) (lf 179227241021511) (lf 3178773) (lf 14563877013)) (node (lf 11208532131) (lf 118761685827734) (lf 3424585) (lf 11208532131)) (node (lf 846771849111306380) (lf 15570862244) (lf 1245208) (lf 846771849111306380))) (node (node (lf 46731190542357) (lf 1116998272919437480) (lf 141303956185305) (lf 131955623329876)) (node (lf 8117414157133615939732) (lf 114912455614601) (lf 3277089) (lf 8117414157133615939732)) (node (lf 11611218085) (lf 136904298930377) (lf 3424599) (lf 11611218085)) (node (lf 35737416622125) (lf 62129454243881) (lf 131951865233436) (lf 35737416622125))))))
set_option maxRecDepth 524288 in
private def p1321364 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1616055871c8b0308942b082350d3614a22b1c227045212b22b0c225049515062068746896b150425a453d8a8214f2273c54109cd011e2c68046800b163400244b18b4a12c2281c5a50a0513362d284cc8993169426445058b6a1412271c5b509c515662da85588973171c25c44ab8b8e12aa2a9c5c70b11153e2e385528a6b171c29a44cf8b8a133a288c54f0a21144e2a785128abf16f42af44d38b32134a280c5990b0113ee2cc856282bb16b40ae44dd8b5a16aa26dc5ad0b41135e2d68560871f17342c2838e82bb14040ae411389f6044a02fc4db00bd134e26e805e808f135c02344cf899e011a259c4d3008d00162598004896312c400244b5896a00123b8c40b0ee11dbe205876e8977101c25d47b787561d4238ec36d0e391e2617183ee8b930cac05a83528aeb139426ac4d5008d12ae2558004822b02ac1af406580ca0452238c5cd08e1145e36d85b689ff145c2d284fe8a4b170c2dc854f0b9214942ba87118f1208d21b5c36b06b9147604287110a3913f602384cf0b8a13f23dac4410cb51ece00f80e489ab169426a434f869e0faa3d8c167038d1ebe112873c8f5b19641d986568f570a9416547a986560cea3d3c43909251e963d2840d080218423d2c609080619ca3d1c32b06a91e8621183da8f3f02ac3cec3ad06b91e6e1958752875f0cc41d78350894f171425380048aab16d42aa479986d20d722d9c2350b660cea2b6c4790b7217242ba80890f121cea186c56d06191e5e0c682528f2b1d1416047938d8208d2355c6ab08f116ee152825289770c6423e84bb0b751e462ca83c88f1f021406943d587a60f5434f478d816202b4257451d8a3a15d43c5c2370f1311bc19d470b875a0d82287c70b0a1d1e1e05a824a8a2b145402344f382660f22276c5bd09d9130626084f289a313440234785861e11a239bc73708f51e0e1a180df06911e062a3852b0e791c7e38f850e897b12f4287477f808e15bc2e284ce8efb04e42a646fb865611ec37d833a8e4306ec390850e8a1b16f4286477b830a090a3bcc31307c11c6e104871a8eef103c1ee471b8e3615a23bac07f0ec51a9e18c813f05f60afc353855e8ee70c641e4456b8ad60c323b8c13f0edf084c01681c101a6143c2d684ee8edb03041af476b877e03323b4c18d03751d9e0428119827e0332037c06f02311d9609f875c8ec704cc3ae476186fe1d7e21384848ebb00b4069475b85321d6624e848c8eaf052c082475582ce08da3a9c08506791d4614d848c8e771cec23c474f8e7611f23a6c2d707c11d2e02081e0823304640764747805a11f43a380ce8e9311f406687478b8213c62cc84f08e8b1a9c276474388ba0bd421c82d907ed1d06205831905f11cfe171841307e91cf60cb82488e771a7411a46b1844a0a243584739832e10140de47378d3a08ca2bdc0850475137e2e6857a811b001404684a70b8a137a39ac4130e01159e15482ba895312a42b3830c8e6711041d984968e630ba420f82e482ab0aa422083ff0d3105460a8804902a91c5602a8053057d047608e83b88c5f0cac1a945cb810a08d42bbc46f067915a6206847c89ef16f42bb4023888a1242010c0230042181a22cc44108b112e62b4830c804312e401085de897f12fc27b44b984de12e42e5862e84731b0c11c45cb8b960044007826304ea1c5432044b9801e004402980550c5a098c31f870f0a3a12e42a282a9057d1cbe1d984948b9709ec32f44c38986172c24a434b87520b541a54325864a0f42396c3a3029a0ca41c083d08e570a2430d472985aa0ea41a14727813a1c961d483448e3308ec38c851c8e4713942adc5a50ab51c8623b871f897a16fa38ec2e306bd1c6e35482c08e3312e42a282c08e2f1c1c160454d8a9a0b0238ac70f0e271474388c4b90b7211e235dc2250d7608da387c225046d1c361128248822b07c408a804e8e1712f429044f9898213e225dc3c909761652384c32b06791c1e2a384bb0b7611e235cc2bf0a9b1ae42a6470582fe0f72381c69b0a891c0616a83de8dff0e6419f46fd867a1bee35085b88c5f09bc13a862e8df309bc31646f787f611da37ac2d507b51bce21583da8de318bc24e863c8ddf0e141b786848a0f169428346ed88221212375c4910dd31b6c2c846e786221232372c0cd0a4f149c2e684e88dc7011c18684d10b8e15a2370c42109091ac615486b10575165e2cc85968b4f1b6c2d346c58d8a172a2cfc5bd0b3d14c626085308dbf0a2c09c82bc8dbb0e6409c83c48db717342e546d98b3e16f42e746d78b7a16ea36ac41507e11b4e1d983c48da30824367c13105811b362e7852b8b7a14aa365c5cf0aff16f42bf46c985ae0f6a363c13f057d1b162e685428d87130429246c18a3a172427545b38af2148a238c5b308e11afe0b383dc898b011c01784cf0b8a131226cc55d096f011c25b84d88d7b05b411946bb8a4a1ae623d84c10b851ade0c283dc8d6b04fc15e4579897e15e2359c1e103ba05840e5459d8b9a1672358c2490d5f150c356c5cd0a4d1aae15e86a98b761a9e2de8546895f001402384ab0b8e1342256c005095e12b2352c22504691a8e260854c8d4317242ba469f800a0c3425685b50ad5147e25d851e8d3b16e434dc5c90a39145626785c50a291a660cb83e90d2f11b41244695872a0ebc1e2469385aa0d0a348c20f0575) (q (ReplayFast.packedGroup 6 0x5dc3a547e7837600440df443f895612b4268843f0ad5032e0e080cb057d1f960b382428fc7079c24947d587260f122fbc297053e17da35cc29d053e17ba29dc40904261ae21dbc0050a7507ae10285bf09ba170c288802d063206fc0f5845c8737009400b81c0871b0e3426784d50b0e162c1db832b07360cea2a0c495071a0eda269c41308950b8620484790b721a8428585b70b8213ec26884b30f4212ac2ac802d0a820c6417c832f015e0b8426984708f9704a408780cc871b0cb41c6833a842b04f410a438f865a0e4c1d8838e8f43133c2688551095616d619785b48f330424085849489a70f4c25c42158052085418f84d28b93082c2e48437097117262e4845a8f0b110c24940a38146181a3adc0b507661e62051c0a30cbd19ae22084908c3b0b1c0f0450f878e115424b450b865a0e4c19d42c385a61e820e5c2d308260f6a030c18d035a06ac0dd81cb02ce076c0ef8061044503f63d383f0815306ec0c683f08147195405185df0f961f54287850b015203f4210861c81fb108433540a98b3208bc05482610c9a12341ed82c30f0902a6335848d05460f741ed801d06260c3c0c5846308d2002c0f982210152012407680fc8c3b0984326450b8bbe143c3ea85990a16082c30e450b8a1605b430e450b8eb6109c04286530f76142c34d823b050e12323f0c18d0156094a3adc61d041605b424682870af60f6c29082d3097a1eec3ad461d8c3a098430c475b8cc2098432145998eb61942287c50f0fbe1662360c57b0d821d723efc4210cb916663ea85988f230cac3c845998b3207f41ed87850cb91f7623487d9861e0f6a2ccc0850fb204fc09886590bea1f6c242872b0c360da41ed816d0cae0b342bd832b0af3148c2bc87528a1f1f543ee83f9042602142138653005a143c24687db050e17d409885988fbb084c3ea80850fb204fc09886590bea12141bf8653005a102c3ed850f8e56186c0b6857b0a1e07023edc2a109191f6624682870d7e1c623eac4990cba12743ea86508faf0d4424882d908720fba2d0c4f10b2e0db42d080cc8fab126c04282130cb204fc38e87708f7f04fc14382a10f7d1b1636282be8fa71b6c27a47d18ab2158c16e823707ce136c290471d87f2109c20886530cb6110438e47cf876a02fa3e6c2ab055a12ca3b8c3db07ba059c16987710ca51dae109813f0ed60afa3e5c0a30f9318fc12d862c8f7f0b042fa85450d421e423ccc32b02320d4c26f84e88e3b0c6422e85b10b5216bc260871c8f2301fc1cc833a8ed7152c2cb85470abe13b43c8425185c60fd4128835e8ed306341fa444b85c61cfc1f781f908951b2e24886cb06a11d7e3b483f48eb30e4c18646c58d8a13d22e6c31b0f89172621e84b885eb135c26e845d08720f6c1f782cd05b20bd227ac441092512fe259855905bd0f3605a832b0a36148c26f84f10af217243b5833a848f0db43af40a38146194432f86550bbe12743e385cd0c360894042816d046e146c291852109be13c425f8597097a1e6424e87c70c360ac41578759050e0a6c2fa80e90cb2091c32e8327079a0f441d683690f7d091e1058761048e194c07ac02d019d03a63e181330732135406683c501ea13d405683b101d1091e05a82470cae06e40dd802d07f21b4c3294799893a1f1c30d816d044a021411b852309f613c428d86db0d5a1cf432d87870cae092c124858501560634329802d0eba125424983ad08720d843cc83f105b219641fc83c105f11f1e14c848c8f8b0ec41da86e28f8700a409e80d28f7700b420581c08b1b0cbc19d40a38b1a091415a82828127028c049800c8b1b1eec2c647c18d3615142b347bf8b92195a3dec5450d361af23ddc245056a08bc13e4747810a08d220dc41b0da70db424246a7805a084c20586a68b1b163436982a10caa177c246849b0932196432e813f0552084c3a346d38b1a0914369471d8abe165c3a2458d8e3a16323dcc7ad09291e4609f87448e3b177c38e849b0932186c32a86590cba082409f82a90e8f0afc2a185470a961ab42ce86db09da157c2cb81550cb61d14329841b092a124c3d684390f1116163c3824b0b0a195a3a2c02d08160c643ae82fb066e0f2238ec2b5048a09f414f848c8b1b09142c645c582660e642e287748da70ad436982830c5a0a74241848c8da70ad432a82830bbe17d4316807f02620a74246849b0932196432e83990552084c15f85430a8a151c2a586ad0b3a1a84276859702aa0cfc3b180d307920f1432d82cd0ca6007c18b87ad05c60c122d0c79f07891636303861b0c7e16342ef86550da6197c2d285a106da17d4104807f02620b042a384ed019a02d432b45a18b4a16842fa458d8b1a1b4e32f85cd8ca2171e136862c8b8b0c6427687908b7b1364170458d8caa16942c686190c9e18142ee85f3041204c4160854b0b2e151c276807f019a034c01686430b7a1d7c24d864907321b4a2dec0ab0c8e1d7c24d864907321e741e2458d8b1a16962d585f48b1b16942fa86070bbe186c154807f02620824160854709da03340698029004a151435085430d5a16f4115858c8b7b02b403f82eb0f1a129c0c98551049211bc2dac2d1067916962d285f48b5b10441ee45a58b4a16ae146861a8b4b181c2ef85a180fe04c430d86530412166601682c10e8a034a2c6c18f0491162624c84170909) (ReplayFast.packedGroup 6 0x181c016849d04c218fc0cb80f50cb209b4316822506960ad4042837f015a0b84278877501a617d4091829b0706146c29086ad097a1cf435481be870702143a3823702da05a40b783b705250b8629182e10ff10dfe1268527019d0da616d80b5049a14b429784d709e2140417c80d107820d5a1a5c3690696171a1b4c3690cb60dfc329434b86961274130863f044a03d432c82790bbe0e0c1bc836d0caa195c1e68747050e1fe21c1c49d09090d2e03983830ca609e42ef808500fa19542fa837906950e0e1b4865b06ff10141624369893a09e413685df0c5a0da403e837e86d3127413b860704da18b419282610c7e089413c85df0dda03d432c82370a4613c41b486530ec60dfe2fa829b0ff10da620d83790cae0f3432a432582ce16b2162c2770c0d03d624d87f707b219541c182970c5a0a6c2fa808909360e843e3861b04f209dc13082c50bbe181c31f82e102da148c29084f1097a0c941b4837f0cae194c05a80f4864b0f4419283270ca6197410587ba89d705b435e857b09d513be16082bf05120aa43e444eb8bbe0894133863e89b3099431f442982ce0a1c11e85790c590e0e328849b0fee0a1c1ec865509d6181c21483dd0fc2060432b862d090a0e0c13285df0c7e02d404284d887b3126c1ba839f0e9a0d0c1ec848489d7126c3fb828709d6197421083dd07b61f840b382cd0cae0cac3ca862d09de099c2ef85798af215ea277c1b104fa0e0c24244eb8ca213ac2ef84ef04e618b2277c49b07061bb432d87f7050e099c31f822504260aa43c0856689d7126c32884eb0ec2194a275c0c5066606c424d87f7050e13ac2fa829f07460a84316861b010a05b43b78123006d13ae016840b042601fc09887ab0ede13ac27781670d361a8425e85ad07c206fc32d82cd032e172c3e447ff874a12323fec5c309821d8a3fdc13f042600b418c840b01a613bc27684dd0a8e165422e82bf091e0f1a3fcc6e707b51e5624d87f7053e17d414e861b052e194414387610ca609cc2ef879504e2181a3cac13104121e543d547f78742123208fc11f07711fd61fa865a8fe710941ee42a7854e1fb609682bc8f4713742a4458186ca0d62263c13f015a12ac2638581057e151c2a584ed0b2e034c1e38057063200ba2c0c1e3042e1e322b2c36506b20eb406687ed078d1366154858085ef0894154824a815f13ac35084e909be130403f82db0f521c243d18397059e02bc1ea82f6887f0fa41f3819509b20b721f5c09d06890c760cb873d07da136c29640b3816602bc257422b845608b425542f785b600b42b285830b460bdc17c87a307d60f9c167831d015e02cc0c8843e8fdb13b42ca47d7876612420fcc4df0db61f5a0d7c3f507de07e40d747e186d212123d5c07f02621d723bfc5010a5d1b3e10986ce8d9b1cbc36687868e931b3427a470f8e7e194a368c5170929043e083810f07891aa60fe87aa8bef080c15582ba8b9307b43714447888e124a29fc21102760b021cdc39b05a110ee20983dc86ab00dc30342b388f21aa415d42b1852e1232148c43b07cd0a0626f8354842b04ec259412f825e03420f5c1c102b206fa0d1c1a3037d04be3f081be82271dfc1904037806e1952051c6d708f900de2ef8037014611e42e185b90d861a8424687f1050e044c31680850e9e15ec23781670ea604ae16683e082270a1c14b829d053e194430d85f5041204c42a640e9805204bc06940618052070201bc0a30bbe018432884a30942196432e840908f216dc2e185c10dae1ab436d851101d201cc042807f00ee020c31685f50bee095408280ff0c7e00dc073821503d612ac1028785040a1e3426883b50256044a102c2b1055e13420f5c073031e08ac12680c90fca06f2074c5df00c21944250865d0946196407482910bbe11e42e1862d09821f0c20484730da207ac1028047050214fc12282b285c30a1c14c857b02da186a0f5c4790b86144420482e103d607a432981bb02ce0b4c1f042e188121b4423c85c309821f0c36180470a7e0acc387822502d205bc17040e98ca2128c32c84a10cba03a4148c4790b8613043e185b70db6124c221829089f30ed424a4291892612540bbc43d0f8903a632884a30cb211e42dc86a10a16170c26087c30b7e13742e0859709f2128432e84090da2194407482af04aa18fa074c651052e08bc250865d0946196426880470a6a172429f861b05220acc07485f5008205dc04981048da304ac086874880c311cc15a80610509032e113822902de1fb2030c5df08f2170c3518061050e0a7414f861b0da217d2030c5df08f2170c28886a308e60184039807f0bea041407f80cb0fe3103420181cb0ca5032e15a80730486059c2ef806f0506010430d8209019606ec3f7c2a50f2d1fb625687cc80c311e42e184c100c2197424f87ed0cb1072e0e5865a8fdb04fc3ae86530fd70b0c32e406188f2170c26087e90b721a842db86db056a11cc22784a50776018429d8129026216ae24a849308860e32030c2130812113c23c85c309821fa42df84dd0b721a8428885b70db60ad415282a905560ab43e6863f096e15542b987eb026215343a4875d0b5602ac190825308ba01843da47eb89a210241c68491087a12e4196833d059a0e6c16883e102ce1eea3f4c0290276034a163c167037505de14b82c702ed177612a85dc82ef))) (q (q (ReplayFast.packedGroup 6 0xd403182d506a90c1e184830f060d113628684ed01a608c40e044318bbe151c2a584ed0a1a165c1e383c5062e0e441848303003e006406880b50c7e099430380350382018c0b3870106a90f6630d820f04f609cc13386070c5a18fc112872b07b110be2c8859b0db61a8c24b8453057d10a621486e305be10f4365442d88821f5a214c55d0ab212dc3e68443092d1076195835088371f5c32b441782fe16b2202c2ab040e0afa1fac06b01750de62b1823686db110432c86570f5a1ccc16d85d30ba2140426d835108d60f9a13bc31f0dc5091e05a878708de0d4a057c2770bbe02bc32e80ad0ca203d432c8247085e09c4132862d0c7e1014112848505521ad42a185450d5a1a6c3c387470cae0d9432a424786da096c31684050c0e02b432880f50cb209dc2ef813f015e19741fa865b082e16243fc83250b5a0f6c16682470ca60de416b865486f302143604247848e0de432b8655065610a21fac0af0cba0f8c21083db061e11a423181f308990fae1d485f486db02b413b827d015e197421087f9047a0f7213bc0af0cba09dc329842d06d909de057865d05d609dc32d858906e209ec13382e5082e0f362d6838387ea057c0d74277815e197413b865506fa1b8213bc27704f6181a13bc0af0cba10843fc82730c5a02b432882670c7e089413b851b0d5a0aa439e4277850e13ac11a861b01120a842fa40af81ea196413b8653063202b43288383041e186c057860704f609c413285df0c5a18fc09f8405044a0f3432a87470a46165c1e4839107321f6c2fa43cd815a19441c1820f0c3602bc303827b0bbe09c431682650c7e03d432c82770ca60f3432b813f06320d943ff8485054210742fa82e700fa0d7c0558564879b089420280ad0ca203d432c813f016a0f3432a87ff054217d403e879301990f361128085079a1d1a1c1c0af0c0e0e0c138862c870702bc303838304f6177a1c1c0f50cb209dc3298319015e181c0568651027e0fac1c183f9083a1ed422e4405815a0b16162865087d702b432880f50cb216c42d786a30b2e0fac16043838706195c056865101ea196413b8653027e0c640578607090a0d9413286550c7e021411282a9057e15142a5869b0b2e08d41f5c3c907830a1c1c8848c870702bc30384d901ea19640568651027e02d41548369857e1abc2b04277815e181c056865101ea1964218827b0da6177c32b82710c5a12141bc82650caa18fc042875a815f03d432c80ad0ca2084c057863f06d20a1c13b8655070618b411283c10bea0a8430d83d98f821af21e8c319081611721e0c13901120b041dbc70304690e0e13b865506d20a1c0568651042603d432c829f0bea0e6409c82c10a8a152c350859707061dcc32943838cb2109c36982730cae1e442ef427786d20a1c0568651015e18fc10980f50cb209dc14e82a10c5a17d411281390582150c2a286ad0b3a1a6c119832502aa196a13bc3a5015e18fc1b48287015a194410980f50cb20e0c2b385df05ae151c2a483db0a1a157c26e83f904ed0e0e1be8345013a0284151437f827e04e42ef85f506fa0faa1b6c38509090da60568651015e18fc10980f50cb2123417083910bea0aa409c82bf0a86152c36d85970926125421e84430f8a0c7c1e440af815a194410980f50cb202bc1fc83ff0816096c242865b0ca618b4133832506f2177c32a813f010a1c64162c28705160b842fa426d8d420cea057c0af015a194410980f50cb204fc13685b10b5216bc35184c10abe165c16082870ffe12341708655072217d43a283c500fe194c2d087ac84db02b432880f50cb204fc109826d050e0b042a285470a921a6c286855f04ee096c242862d058a194c1bc82470caa195c275832b0f7e186a162c319005a117417a81bf0e820f9432d4277884e1044329865b063200b422e81bf07ca1d02136c0ad0ca203d432c813f04261ffc246865506221c741ed40af84ce177a056c49d04ee1ffc162865506d2197413b82790bbe02b432b826d07f2127407a8659084e104417086530cb617d403f8133015e1d721b4c42104d909de13687df01ea196413684110cb60da418c827686d309e42ef80f50cb20a6c2fa8133015a19643d684410dd60f1a1a5c3e70b3e09862e787d6815b02b413c85de815b0b1405682610c7d0b861d5848c815b171c056807300fa02142fa865506ca1c92056c26d015a09de2138652815b03d432c826d0822196c0cb822507f2127415a802d06fe02b413b8237046a05b40b4816f050e129c21087ff0a66197432a85c5052509de1128197005a0dfc28d85230a421ab427884bd0e7a1f0c39c81bf02d205bc0f2878c84db127407a865904c218fc136862d044a0b8432d848504f209dc2ef86070696195c1b683650ca619540428325046e148c27887f90eea0a6c2fa434b893a0b8432d82770c0e09e42ef848504da18b4130863f069a02d41a5865506f2194c172802d06d201f42fa829b0ffd0da6112876906fd0d2e11280f50cb202141e68325046d0b8624e82e10da6195c16282e104f2177c136862d01ea0ad424e82610c7e0d2c32a8085032e089432c80b5079a093411b852902da1a8430d87a9072216621a5c37909090b8624e82610c7e09b43168225069603d432c865304f209dc2ef8607032e00b41b4865705c219541b2848485c3194c13c85df04ee) (ReplayFast.packedGroup 6 0xb0203ac4d1096612ac2b1807504690456221843d0dc503d618c83fd08b103262b187cc815f09b42c940ad80d202ea054c179030e003201ac1ab04a5006607a8659015a194405784990cba120c00c811f0c7e0aa401a862d04e209cc30385df0ed61a9c32a82cd0ff601cc1a34035815e02b4328811f0c7e0aa407a84990cba120400c8659063202a42ef827b0c0e084c20580350156158429684dd07a2110417a865a806b006405784990cba02a42ef827b0c0e102c05686510426047c31f8225055203d4240803505d6120c32c835f06ba0b9c1d680c908720fc40c682490a5a12f419281ba8153047c31f8225045e02bc0568651055203d424c865d0902006401a86590906031409f827d0152055439581af022a1b942b041af80320bac20b82e682ef1b6c3d34155876e1ad2054c0af090602a208fc0f5015a194405784990cba0064241865904ca096c13386070c5a177c3fd80a980e6021403e86550e4a17d201ac6590632195c3d680a90c0e084c20580350c7e096c133862d0bbe04fc01683c70b361654351844d058100d632c83190cae1eb405486070816084c17582e5055200d41b6852b0afe196c12385df04e618b4386818d07e610e4064c4970b4e0f42054c27b04e209942ef862d0c7e04fc05a82a9078e1584298859a803302bc24c865d015a194407a865900320324303827b04e209942ef862d0c7e04fc15480a90cae1eb405a842f078e115c1b440a9815e02b432880c90c0e099431f82a901ea196413d85df027e09c431686530932197408f865b02aa085c10380a90baa13d20aac0af09321974056865104ca18fc15480f50cb209ec2ef813f0d89047e064860704ca18fc138862d0ca602bc24c865d015a194420b873f0c36063410786b08193006432980af0902126432e83ff0cb6032422580ad0ca202bc24c865d042606c4241848101ea196432b82610a3e14ac27b811f0baa1a8c0aa8123027e177c139826707b218b431f83250552089421d83db0ac208dc0bc80ab00e606bc17e80e482ab02bc24080ad0ca20afc27782a90c3618fc35b826707b618b42ef82cd05aa1e6c32a411f81ea106c32c40c9815e126432e801907fe196c3298481015a194407a86590872110c22883ef05b20b8c32b87ad07b60b3416a865506560d442be84df0afe1a842c885cf06720f1c1c9812d028210a200cc653015e120424c865d015a194407a865900320324316827104e6096c30385df0c7e084c09f82a9057e150c356859d02aa09da064c0190ca602bc2418481015a194408f82a90c7e0324128865a819302b432880af0932197432980190192084c07a8659023e0aa431f82670bbe04fc18185470582173c2d482ab055a0d34220845d063e05dc25985a30d8614441838309037607040c88025095a01d43e84309815a194405784810932197407a83090cb10c0e056865101ea1964057811f055218fc13385df027e0aac15684990cba194c00c80c904260d34286859f0606196c220831d0582150c2a486db09ba05dc22e431d815e194c00c80c9015a194408f82a90c7e1434181865b09321974220859f0a3e03d432c82670bbe0ab4109834d09020c1c21f802903820c261188770860f02bc240846d07ba0f6c0b382d5046e021432a417788820c7c21f83d30f8a124208fc0ad0ca202bc24c865d0ca600640648213090203d432c811f04ce177c36385430a8e1b6c2868177060702b432880af09321974109848105c60c943af411f8cba194c31f8225023e0c0c2e784f504ef112c32d411f85b20b8c32d844106390326057848309321974056865101ea1964303827b04ca177c31f813f0552089408f8655010a03242a185450a8e1ab436d869b09da1c342b08277046e034c055815900220d6c1d684c681930aa409f82bf080a085c064411f815e02b432882650c7e0aa407a865904f6177c09f84830932197408f82770baa1a8c15e828b0e5217d208fc35f023e160213bc2e302ef13d432d40c98152166c2ea850f02ee124a059c455092502a611286c3098214c438685610b0a196c0cd878d010208dc00880d28033194c05784990cba02b432880f50cae1eb400c82d90152084c303827b04e209942ef862d0c7e02d415485610efe0d5a054c65300320ba41f182d9015e195c07a87ad0932197405686510cb202a432a832b06a2160c2be857f0a221a842e7803505520ab4155863f04ca096c13383250c0e18b42ef81c1010a00a428584288153195c07a80af0f5a006417482d90902126432e80ad0ca21964199830705520ab4155863f04ca096c13386070c5a177c09f80b30a8e165416083c7078a0a2c18f84cf0b0e0e741d783310d96160c21c8511064a02a2059c13f0a3e15fc1ab8351075e11bc1848491087a09dc1e3859b0d460b042268029004a03240598169046d0c262ea85d30d46165c16083c7078a0a2c18f839d0aa61342183c0ad0ca203d432c84950baa1a8c15f813907d60dfa00cc0af0cae03d43d684830902126432e80ad0ca2196400c827b04e6099c303862d0c7e0aa401a8303855214ac2cf870d02aa06343fa40198cba19642ef80190426181c13882650c5a18fc11282a90d99018e29580358b9e1cba00cc6590bbe04fc21882bf05820aa431f826504b6181c3168307003e11342ca83c7078a0c5c1c883030032)) (q (ReplayFast.packedGroup 6 0xd84003850d06f61e9423e85b70b82137c2cb85310766102c15682ab03da18e431885f105960b6c09b8445075e1b8a0f6c7a508fa0ecc20582ad0bea0a2c3be821103d914c623e85c30d861a8c31a85fb02720a2c03c877d057a07e41fa452f89ee14ba013c5c30a221b0c351837b09de009c316452f86c2181c0038245018a11e408f861b054214ac32d86570caa100c294839101c2037c02081048a5711e42db86db0e5e195a08fc4790b6e137c316865b0f5a195c32a862f08f2170c35185b70db60a2405d806b09ca138c08f852a8a5b0834160452b8176125c15e844902821352294c5c10b2e0ab42db84df07661bec31783c5015a0504293c4e30f9913ae21183dc86c3181c1b3850d01c2037c003836f0f4a11f42e185110d861a8c173836709d60d8408e84d68a1b18b428686548a4704e415e8521896a18b2275c28709d60a84013863289cf0a2410482ba800f0964003433184120b02003c263000d07b623c85c30d8601e40fc85b70db607b42594137826e0cc2003c651000e19621fac2110f990d460928135096507e61e9808680f308a403c873a800f0cb41f18245018a001c175836f06f60d4430186350c660ecc19584790b6e170c2e084df0db61a8c2cb84ad0c5e0b7c2ab855d09ce0fd4290812d028207e42fb84be8a430f141c984b887eb1b6c3eb872f086a0ab41fa847086a3001c1a8837b0caa0cb423c85c30d4602ec2db84df06de0bac1f18245018a148430683b3095a18bc16f872300d502ee15687ec80d702b405d806b0e7514861b7832d08f216dc26f85c30d460bac1f185f70a461c5c15e8211055a1482291c12d0282148625f8657095b0ecc20e4351800e0dec32a832d08f217042cb85b70db6137c1b782eb07c6091406286570f5a0cac317835105be155c2ae84e703f20f141c984b90fae1cbc21a82ad08e208a405d4087810e08ca003c007065a18b42868607095a19542fa81390932131c32e450d84ea17d2280c4b30f9a080c15f44fd876617042cb85b70db60f140fcc2b90e5d032620781f8804f186c104816d0ca603242068026800f001c27b865489f301bc07f44f787520b5c3c14007865a001c275c287054218b430384790b861b0c27584790b861a8c36186530193186c104871b0d7a0aec0a080c889d705bc045823a800f037c19680e108e60ccc1c380c1000e00d4005811b09ad001e07084eb000e0eac08283130082062c1f044ef8e5618b2275c0e1001a00fe1d5803f0209136e167833889b304b41e240af8c1a182c2f683b3065602ba26bc3ab01fd1206145823a8187030c2408070898f0b5c0d240af811202ba17cc5bd05f100ce019804e897b0b9c3b641b985761fbc0dc43f785ae0d0a184c18d05b20c221f8c3f70e620fc225ac651095b0a2c2fa44998426126224dc2d706911266204854c86b30b9c1ac448583ca01d2241c2cd05f5120608e835c88d71b0c3aa439f873e1a4a1b1c3630d25116634686850e7e19da22bc2890d21115610b82c08147028c2e74087810e08ea229c12306a911463d1845c889b06ac268444b82da08ea08fc7cd041a047a013c0270381093e0cb824e87830f0411d4249844a0aa412442238e061a920b2c1d902ca07bc111444381aa00d221fc6ad0db60bdc218c79f09290e1603d84aa86e30dc41c282e4810f021c2b1442f80ee1632214c48d08370b241aa4417881211f438f87ba8817145c39743f389420b820f6c49503da12421f7c6a10f15046e08d80ec87d70aa431f43d989aa139405f43d382de05a425643c389fa050a01bc1b1006d0ac625082b0876f12843e3432d8032197a148c32d065e12d42ae830d05ba0a421cec3ff042606ea1cac547057d0dfe052836d812a00321b4c3fd08820b2a1a5c31b02820f22198c31b078d0c9608e8360863b0aac2248492815f04e41cc80ae861310e41f94205840a13e426840af815e0f12183c6e707c10c0e044807d0bc50bd610982ba85970b6c1d9834b08d61b2a147c47905521b420fbc1f503ee059213ec2250e6d09de1ca83b1078509d614583990ad909c6131860684cb15dc39d424d8b8611e2123c0790469069620783da827b103c35b4109821209b42dc86a10032197c09e87f10c0d04f600c865f027a197420383fb0ca6196c0d2862d0e5605fc21d41a58032197c1fd865b080e194c1fc828703021adc1ef87350b4a0b3432a824300e6024c38481a504371cfc32b413d827a18b40f4c1810fe504f6395817f0fe504261fc82870032197c32881e90c0e042432d83fb027907a61fc80190cbe102409ec65d09421fe2084c10903860fe41ee41098ca20424134862c8213194413685b7050e042430d828f0bea0b841fc84a30942196432e82710cae1eb412e82750c7e177c05a8246821305fc328821b039a09b42e184c10b6e1ab41fc8287038e097413a801f0c7e177c1128265049a092c06880cf03d20a94091810900fa0b2c14984a30a72196409e84d484cb09d42ef825d0c7e02d432b82710cba128413242718032197c203870e84db006423c865e84cb0fe43fc426180ae014c1e3425b880611da128c2250465091e35684df0db60d4c1ab87d708de0b6421c824d031a0f941f9865a840f137c1ab41b3892a1ba41e241af80e6034a0d5c077010612aa0aac2250d461b0c29882bb049206cc119411f8282) (ReplayFast.packedGroup 6 0x2243524031865a01c40d482a908f2170c2fa86a302720afc104861b01be06a41548139057a0a1c3bd80308373037c3bd403183520aa40dc86810c7a180409c8030837306a415480d48353001c32786450be611e409c82750b8218ac2cb86dd0766191c1b786430322037c0038197823a18620c8c28d0e3501c627b807082df10441e6412185121ef427340fd8b6e1b6c07e40018b82165c00040fd8e1a063417084a5081e03f208bc1170cb500061a5810f09a212cc06c84e3000202f2038c0710cb1016e02d83c281b7167435681970806130c1278697069d01c600c8070815f0ecc147407180e2001c057827e81b316e435085b70d5a12ac115832f049601a419d40af853e038406f83ab020a123418981a5094901c6328800700e20fac06c832c80e3001c06d80710d1a19a4341864b08f20dbc15485b705ce02ba038c00700e20484330836f0cc90486062812106de1bbc323860d029311e40a2c4030552045a090c6430c1219dc15484790f4a045a038c0db01be0bac1c382e7000e01c413f411d853a1dea038c29f00e1045e2e185110b6e1b6c2ce86ad032e1cf41278699045a125422483b5017a1384272822b09aa08443f34071848606240bd800d064a01c207dc2090ef618a200ac01502b20232064c17907c1001e1318006813f1f4c2db40358a2e19aa003c267000e1962013c0a1074a0d12003c0070ca1007635186c30159001e196860704b211e40038027003a03142e186a30d8618b4064809d015a17d2003c027003a001c04e809f0122003401a80d588f203062e185f50d46148a01ac2a50886196a00fc5c308ed001e0608027003a001c23c85b70db6143404c808f001a196c01a82a5003d009e303847904b2170c36186a3004e03bc09c8521058202ec2fb82110c5a035425940278bea009c316801d000e031439280c98b6e137c32a85c30d46091406480bb0bee03943d6865709aa18bc272806a81cb08440a087168193195432d87ad0cae0cac14385b709fa0e4424680c90949009e00387270c5a170c28680070182009c30d82a106ba04741dc814509ad009e14485110d46009a00ec01d0cb102b614580ad01ab07e41148246815b17dc1a882bd07ea0b02011c2090c350076328832d003a0964011862d0c0e01cc32a809d096a02b42fa402384b218b400e800701aa030432a8725096a008a06ac01d07c6001c32a8725096a0354011c5f50046195a06ac35f05ce0d741a382fd0772045c07240c3851a0cc2011c139076611e438b85b70b86170436d86a30b2e02ec15e83c70d2a008a056c25b0b861a8c09c82bd0d8608ec201873b04521df410883d30f99009e104816d061606e409187b2803b1944196801d01aa09641998007018a143404c808f001a18b40ab84790b7e13742dc86a10b86144436185b70db601cc12286070806009c32b801f054a0ab41558253031a057c0b180ad01861974220839d042611741e8816f063e1e82061c2a103b6077c07d848d08c20f72056c61b09de112a00ec01d0ca1007e3ce8494803b00741d9832b003e02ac1a984df0b6e09b200fc01f0659009e23c85b709be12b41d9862f0b82165c2e185110db6102c20182ad055614a40138393015a09840f640ad88060ecc0df83e50921007e00e82590c5a181c062824508f216dc26f84ad076618bc2e08597069a16e435085c30a220f8c17480070816100c15282ad0186009c00f80e502460f1c38b8317060a0b34384808b00f608c4056872109c20644255401f803e1e5c0df4027855a084415b80270f99030e16d8652803b195c00e806584b218b2019c3b10fa9007612c801d065a0ccc2864031851602241cc82bd01ae151200ec00707c612f416582d9003a00c43b682fd07bd00c600e80070186030412c80e5028a05240278031001a06a40fb825280630cb4027812308f2170c351803104a607bc303830b0c3600f415081e08063048c152806503ea0af414384ef007a076200ec00707c612f406180c1003a00c4019800d02be094c090835c806700c4060800706be00cc17f800d0352094c0f881fb065a11e42db86070806081c232865c803b0f8c25e80c3018209640728123028a052400e832c86170a24198401d809e11e42e185c10d46165c00e800d0352094c15282bd02f213ba00ec01d06160c5c3ce83c685b30b643b642cb800e0f8c25e80c106be0b6419683f908f216dc10384230cb9081e220859d0db60fb40c685bb09e9001e131800683db1b8c22287d680470aac02e80230dc503661d980d8815f1b6c057411f89260c7422287c481b31b4423c400784b2001a06bc69b0d421c42003c007065902be3858494804f138c03540078ca2196401382cb018202ac00380d70c22180c30680af07660dec23c86090b6e0b6c10340d785960304055800701ae001c16580c1004e14341bd87a503da14c2013c0270c0d035e31c863508060ecc23e85b709be0d5c31782db0c660dec318402788f20b2c06080ab004e0a8408f82cb01b2035c1d484f8823f16dc26f86570f5a18bc32a402788f2001c12280c5004e047c30d42cb859619621d7c2890412139c0b683310bee0ab41b0c1c100a7014c1e142cb86c2001c29783af0c22180c2f6860d015e04e414583b308f20dec2e185c10f4a18243518597026e0b2c05d82bd0d2a11142e443af8a5e)))) (q (q (ReplayFast.packedGroup 6 0xaa406c4043844a0a1c15480b30086018c05c80af008a18a2021c287008e010c3144047844a1cec0458140804f009c3164031857e011c1e4402780e20aa4000803101fa1804013868500c602dc05c80e3008b0ecc15481550d5a137c36d80c3049212b424b83e5082a1a32013c03100e20aa407e8601008a0004062802701c7038c31440d7876a1362023c1e3008d009e144834d00860e44013851b0182059c12840438512089415480b30086150c15381548087089414480b305521ab436d82f70492043c2a2854b01ae165c0458042821f0aec153820d03fe15d405e4043831a043c021814503360d2c22c40b380f602ca0a2c043017a06642ba403180e2051403884790b6e0aa4022803082830aa423c85b70db61ab412482f70b82165c2dc86a10b861a8c0c7810f017a010c272819909aa04b60a082bf00ba0f22046c26f0c690116022808c81b31aac1df828e811b1be400040458caa02343284043896212ac27280bd008a010c102408d811a01c411780010552036407e860101c705fc07140d981b2051403840fd827203f206cc0d90659038e15083ab018103661a68071011a000406284790b6e1ab412482f70b861a8c15481cd044a06c40bf80e302b2036439d82a7011601ec05e81730a06139206cc5c10b2e16e43508287046203041c8818f021e0cfc05e801701b21382071c5b70d5a092417b82a90b82165c2e186c30d461b6c11281b104a208dc143808b00f603041c8810f017a13842728385033213540a082bf008e0f22060c3dd091a1094252408d80e2089406280c10cc61a0431082a9051211e439d85b70b861ab435186c305ee036c128806902d605c404640c180e2000430d86510552038c1c380c108f21bbc1d98063017202dc0aa86ad09be1b6c0618249095a125c20f812c82ab0a2428d85430d4a094415d808b02d608340ff84ae81870ecc15486ad09be1b6c0618249095a125c096c3e50d19030615480c081c70aa41b780e30cee030423c40e385120aa406280e3025a05dc0aa84790d1e1a3422b84150a8a1a6c0c1415585120aa42e181550d46105422b868a82ef0aa4212815508f21a343bb81670386094436a81770a35055615485b70b861ab435186c304920aec128818d03fa1ec2096c34d05520554096868f08ae0c641fe820f08821142096c2890552089423c86ab0e7616dc096814100f61ab417b8249017a06742ba4155869a0a24212815503071afc128415585120aa428d851f0d5a151c17b8249054e0aec0c6819d03fa083425981c709c6060c0ba80bd00ce00320a4c26f0c55036e09c828d0579030614485c30d4602ec2db86db05760af40ff820d0966134406083bf092903062e186c30a4a022c1c280ad8ac605ac11940a185520552000c65900021942018c6ad0db610c42b04027855210fa000c019065a01c4154800108f216dc36d87b8800300040da80310142009c30140a1800200c40da80a1004e18f2050c007000206d401880a10552031406d80c10ad2009c31c80ad0c610306393802701810286393862b0be602841a3813905aa190c0c8819681b70aa40a4825b01b616da0dac007045e09fa031c0630ac1030e35684df0db6030a0c9c1150925063e03d858c82ab11041ff84f50e921b6434c412b853e0a8430b40c38e1a12b418484968003006400040b3865e16ca000c651000e000409c80c30c0a182c30a82a9073211e42db85c30b821b6c3518597057e0af436e83c9051a0ed43f1804780ba011c05985190431030e061832c81fb1a0431e828b0112088c15e40c3831e00040388007018a04ac0aa82a902720d3407e80ad0cda15a429d85c30cfe1a8c09e80c30c4104ae0008071055204e423c85c30d460af414385b90d42063c0c9877b030a01cc09586fe8327000423c81390b861a8c061861a831f000403882a901de0352000c5f5000201c408bc14506590006303832d0002195207ec1490cf9000603880fd000e03141a68149022e0a7c1a6809b018a1dec32984790b8213ec2e186a302920aa4206828f076a06fc0c9818f00020efc1de82bf042206d417c40018b6e1ab42e085970b721a841a5800109a2092c115846f09b506fe2e185110c36090c10482c681fb03f41964155855211e42db86db0e5e19e207ec07101fa0516154852a824316dc36d872f0d0503f63038071055203f414382a1024211e42e186a302aa0aec1048616824318f43148225024103f6038832d018a0d3423c8145000e03f408bc0ad0cb503f61a68479028a16dc35682a9037e103408b80fd0c5906fe2db86ad055218c407e867282df015c1e440ad85c6104c269838309d501c6003863e8063001c038803106fa0dec0b786490c1e199c2fe86890ce2103423e85c30d461b0c05686370142199c344847d0b861a8c36180ad0c6e0aa40df8625093606141a083e082df1944018837d06ce001c0b786050c2a02bc30641b985161aaa0b7c00700620df41b3837b0c7e06e4154865702de0cb20dcc677015e19ba0b7c40b0ad100c603880070062199c2fe81b90c920aa41b8816f04e618da0b7c60f0c9219ec14580890d4a146c356816f0f5e1a1a0dcc0310c1e01c40dc85fc83b3084409a82be8373199c00386490d1211e42e182a90d4606fc312801d0c6e0a740dc41bf84120a3415d40318ca2181c00c80308353) (q (ReplayFast.packedGroup 6 0x15c38b80d301a2020c05f84e109ca153c25c81ab0a0e156c0e483d705ba0b4419c846f02ba04240e083e7034100ae09f84790b82165c1e2848f07660f242dc86a1085e170c26085b70b3a16fc15582ad05521f3426884e30a0a02fc08c80d1010606ac01c8209098a0bc42e682ef05e60ce40e483d7005500e609f84790b82165c15682ab09a216e435085c3098210bc1e283b305521f3427180bf023206ac041807f01a2133c26584b70ae6141424783c90a2616dc2ce85bf0f8a00e40e483d703a610dc191802d05e20bbc179833900570f9c23781a102b9008619680b9016e01741c8848d094a113c1cc8027027e0aac156808d08f2170c26080d500d2008402a80d300e6186c121817d0c0d00860468027027e02dc15682ab00ba0e6405c8391091a129422784790b82165c06a80690b721a842e184c10b6e1b6c26f86d705521c5c14a85370aaa138c01d80cd01a600ac1308021076616d405f403b811a0e6414a8539099a14dc27185590a7a0e4424684a50002020c03b803b01ae0f1c02f83ad076600ac07140d7877a015c18d849101a202fc3ac84ad088a0b7a034c4d500d214e414a871681ab11e42e18511004e0354108802901ca04240e040d5804e04fc05b82ad055611e43e684e30aaa16e435085c309820aa406a8025819a034c3ae802481ab009c09f808d00ba0e6405b82ad055611e42e0859709aa14e414a8717042602e400080730486035c1e380d5075a0ecc0c280e30c4d035e19a8479096e15cc26885c30a2216dc36d8393077a0c8c06b8491081a06f437181ab086a056c238405d804e02dc046832d001f0ab4154813f08f2170c2dc85c109821a842cb842f078a0f241d9800f00fe033406980bf00ae149a007c13f08f217042cb83c507660f242dc86a1085e170c26082ad0552003c02b805d01a21c5c05f82950a6a1382007c13f08f217042cb83c507660f242dc86a1085e170c26082ab055a0aa43e684d509c614e405f829501a21c5c06b813f0932003a06bc4b70ae601a4016832281870bc4022810e816f0cb40618027027e023435584790b6e170c2e086db0d46165c15f80d701fa02dc146820f0bfd03f6019839900c617fa05bc13f08f217042cb80330b6e1b6c2e186a300c602da06bc027027e11e42e186a3057e1aac06180b901ae0a3410481e90bd9035e22780270002030c0a880b9011a02dc1c881e906a902de09f84790b82165c01985b70db616e435085c309821a8c05b80d7079204b403f86ff01a60bc408740c38186129417040b788f217042cb813f01ae170c351812d057e16dc36d86ab0926079c05b40c3817207a406140d98fc601a2061c607004e04fc06185910b361b6c35182bf0412036405c8001092a0eb41d980e281b3009c09f80c30b36165436b84790b221b6c26080d88187009c06185430a8e1b6c27686d708f203f4161867681f719dc24a83b30d0a124c08f843901f5043e19185710ade12e422384ce81fb04fc06cc00105d600b41c580d1015612541d683b306ba1a12061c027027e03bc04686b5057e08241018211018603641da80b681f71a3420c878881c70b0c1c5861f0cde04f41ac40d9889e0f1c19185710a6a0a52061c08d004e02e406c8391018503560168479081a170c2e084c109f61d9419b82fa81870004175838b005a04fc15f80d5091a1254061845f0fb1036609f82bf0422080c10486b501de035c05b40c3876604fc15f8211041207f406a80c30d0a188c23c811f027a048206ac13f0baa173c26086d701a611e403980fa81870eb409f84930872119420782e706b602ac06884f10b8211e408f868c801f0ab4154813f08f2170c35184050b82165c2dc86a109820f141e4842f09760ecc18f87cd09c602fc06880cd001e1312031c2bf042e018a060c287066204aa05cc08d0c5902de26a8539052902ce2438036815f04542484025804a000a046c0150ca1011624980450929000e3d08003017e0b443844071804a034a034c5150431018e15f8193076a143a022c3b50229005600c801480871a6c1f7402f80220214014802d02d21e8200ac32d0cb200540178654806301540088074805f009c23c85c10b2e16e435085c309821b0c35185b709be04fc3c786b50e8e1d9c154802e804f00042ef4015802a009c1c882870c0e1cac0bf80c0805f11bc11382290ea6004c25584a709c2154416882f105da0f1c25687ce804f0054144800108f2170c2e085970d4616dc36d86ad004e0aa4124802f027e177a017c0d70061009e00084790b82165c06b80150b721a842e184c10bbe1954084813f0f1e1d9c042842f0a3a1bec1e4801100ae0cfc05f82f109ca13240174015800208bc0d88284800319640008650800f10541ef4001800209ec02180070002009c00a804500c618ac31e82a900d217c409c82bd0a8e1b5c038863105aa1bca038c47d080e100431d84c70c7101a601380450e4d018e13787270a41011e0778520808b00041378027000200541b3800702920234057863c802b011403880270666031400a832c808b0114013872709690116038802706ce045a00ac2a9044a11e439d85b70b861ab435186c304920bdc36f825100d20052013c02704f60002013c6550ca2009c021c26f0001009e316802700e2000406282a900860a8406a80fd0c01010e021832d050e) (ReplayFast.packedGroup 6 0x841bc850080a7069c1294045888219ac22e80570719005e00b8048801f0cb423c800f008a013c01b85c30d46014c03981810485014e14386910d71013e12b83ea801f003c3034045865a012423c85b90d42170c26086a30b6e1b6c007860704ae0fac05a863e806f012423c85c30d4601dc2db86db0b721a8426080030776030a007c00f009206c406282b500320a0a007c0490426031419980030776003c19684790a7616dc2e185b9024604c4094813b0db61a8c35082bb006e0e8c2d285ab00e60472007c0030776012410980c506660a9415682ab008a0f8c1968479081216dc2e185bf09be130428884dd00b600b401484bf099e15bc043848f083a003c2fa83a3006e053c0a3804f035a014a02dc245025e01842828062801f1024109804908f2170c28885b90d42130415582ad048a01fc3d580b701d2003c03683d8808b0cb4022865a801f1fa419e800f0f990116024800307760112024c0490a8e1b5c13640538cb6086c329404980a6113c035805b011e012404f861a8093113c03580030bbe023c024832d08ee03542db86ad049206342b080ab0db613d424a8493075a10e4050865a81ab177c37c808e81430dac1f8408f80a6181a02dc1cd041e0aec06b84ee80a7023c00183bb089e01ac109804901420cb420484770b6e170c2e086db01aa1a8c28884fb057e1e6402d80530382059c32d843b07c2120c32940cb896a17c2047c32d0196036c383808e81b7035c023408f81960cb4227806b0576083c303861b01ae027c047862c81af177c137860681970cb42278003077601ac109840908ee16dc2e185b90db6035435186a10576076415f80f101e604940654049809218fa06ac6db0f09023e14580890092023c23b85c30d861a9430c860501aa192a065c4b70b1e1bec2a0409f87f21c12024c0cb009101a60348494811f113c035809e80930cb438385df0006113c03582b500ca035c14384b50e5605341d1804900820414080808f0235035e17a860681ab10543824069857a0aec02c806881a30cac1484047856a011a04cc49f0fed01ae154863f019601ac19680030776177c23c85f50c0e170c1d18259029a102435185110c5a0ebc30d82a500930a8415a804102020414037808f0132094c076800d0092057c0b1816480d70aa431f832d00ca01ac068827080d70a2c0358217026a1c5a035c0d10bb2022414582ad05560aa43e684e301aa0fec20385e7097e17840d3847900d61cec39f85b708de0a042f240d5811211dc2e185b90d861a8411a805f0aed0346204801d003d032e13185de810f0c8422e406580ca177a02fc08700be08d2061c4950f9616aa038c1310371005e04284790b721a842e186c30d461cec2bd846f00e2005c19e40bf810a11e42e184c10d861a8c06680cf057202fa060c08508f2170c26086c30d4604c4145878f017f1cec2bd801100e102e6115824a816b01dc00183bb026201fc05b8405016a02c426a858b0a8102de098807f0199027e04f847680e3089c03840778276085c15f404588820ffc109825b0b7e137422e85b90d42170c28884c10d4616dc36d802b0cd60c74156803b008a07ac0b38077050e0ae40d7824280ef14fc367844d07190096094802480e3158c03a806308a901a608583c280c704a410a406183d6068a02ec6a300b9017e00b856280bb1b0c29f8747019615ea022c3ff04260e740e08195007700a4016811280730ab41e14033884a0f6a015c4f50a2e1bda012c13b09a1000e32c8003056a0ccc05c400f8aaa0e6a001c003003200ec09f802b004a1f940074025801e000c01d802500e60cb423c85c30d4600cc09f86b5039e0afa019c13f0b82165c01985c30d460afc26085b70db6034c38a8063092a0ed406c4025807604fc00c8003004a00ae143829d053e1aac314802b0be9009615a8333001e000c00c803b000204fc0b3824300e601740128391072600dc0a880f70072150c2a386db09da1b5c3ae847901f601143474039827e059c35a86c703fa073c0db80d309e2170423c81e10c51009602e813f0072009406986b50d8e13a427684f1039e084c36d85950b820f1423c86290d1e047c09e868c80770ad40134003801e059c15a8333011a00042ef832d07d604fc23c82570b86181c351800300e601fc12180c10be9000e09f84790b86130401085b90d420ab415582a90eba04643e187cd0aaa138c001403980ba06dc01286c6801f0ad4199800e8043020c038400f8cb2006405c8021004e0234143829f0bea0e6414e813f001e00ac32f83eb0e2e082401d402b873201fc09f802a801f04fc314800f0d5500ae06d8039004b152c2cb813f0056009202ec13f0f86084427683948043006401040398a8e152c276859702de034a012c3c90066150c2a285470db61a84276802480570ed40d9402581a6030c19f4021816e009c05c802100560cb4012820900b9009623c813f0e2e00e4012405d80760faa01cc5c30a220fac084825700c2181a012c13f0e2e11e42dc86a10b8613042db839305560ab415487cd0aaa138c01c83eb004a00ee12b860680730ab415584d1096e0cd41f58109061a06ac1eb825708e2181c0ad87208057008401380b7065a04fc15582ad055211e42db85c30b7217042df859d098214443508597085e00cc1e283c90766123c015834b041a))) (q (q (ReplayFast.packedGroup 6 0x6c00a833300a2108c21380110046002c0bd83a507ee0d241bd8301014e00dc00b401b80360072011c011084e108c02882d707c2005419983a5001a0fdc1a48301012e0c540c581d7002f1234031800900e9005616b83db05ae07141f04009802a0b5c1ed8017006a002200ac2d707c217d414d82d7074a0d2404a809d00460f6c00b82eb00320fe400a807307ee12340108065069a0cb40b384750d76170c36184c1046e08a42ef8607015200b420b87c30c360804030402f88d6170a011c5f505ae0e941a483e102ea0dfa00ac2d7074a0d241f083db00360054212817506da17fa00ac015018a19740198022802b0b5c1ed83a506920ccc00a804f0bd202742ff400985ae08bc1ed8333002a013c00b80ef0012197416b83db07f200f2004c3a5001200bc1fb403d8bbe0cb41d2847707ee16dc2e083670db6165c01e8656806b03bc11780c5001200d4303400985ae0e94010834900120f84246801b0532062a01ac07d0ec613c42e085690659008e16b8333045e0f840358349076e006c004818a803b0e941a440178ca60b5c1d2834900e60fe4028842b08460cb4199801500ee0a1c00e401585ae0f6c01a8421084e09e42f483a50bc20fdc00b8015004500d601a80010bbe1ffc16b848b0f0500d62ef82d707b6012401a837b09161a4a01ac3a507f2123424e80210942012432a83f706c60dec2f285e90bd60ecc01a847480ef01ac062848d004211dc2db86db08360d8c32e842d0cad01d61fc82b50c660e941fb848d08fe008425086f10c76012422083630c6a028c3eb407180fe1ff423a406d84aa180a035c3a50ca901a6022848c806f0e9c01b400189420002032c3bb0711018e1dd84a4809b0eec1dc404b87961962022c3a10cb100be1bb8658804f127c32c402386ea1962010c4a30cb1004602286588003127c1968651000212d40138001005e17d2000c659004e04fc23c85c30d46000414480bb0d6a1c5c0f280110045000604683a9000211cc117861b054212342528021043a0a12010c04105420ea43a581dd0d660584025804d02a600841b68104802304fc1448717041a11e42e184c10d861a8c0088081015a01d2030c0d3019e041c1ec400980160024053405f8dfa11ea02ec5c30d8616e41e08042804b082c012405b8c8217cc1f9864c80b30e0c32d4057834a196a02ac7430cb5014e20a865a80a3104c32d404f881e196a024c3e3086500160018004807b0c6413b83b3078e04dc09380ae80730b4c3794033875212843a84011846a089c11d813f019a034c15e8717021a01540088484802704cc03f84790b6e170c2dc85c10db61304350859701a6033437f850b00620bc402b80b100260b442a884cf09520abc2234031873213ca010c03d004100be098807d08f201c439d87170b860ab415582270d86130411d803101a5007616a86f507c20fe40b3801c804b05b40dd401f89420c1a00ec4770d3a08ea00bc3650685003e112863e8007005c19684790b861b0c007801d00061974316857b02ce1fca001c017065a11e42e186a3003a00bc02782bb001e000c2db86db03620af402c8129077603640ff85b90d421ab4012801f018e020c05c82570c7d00be00e8017065a11e42e186a30262013c15e40238f9a018c296401f871a125200ec017065a11e42e186a30006003c1998023003e00bc2fa801d0cb900be00b832d08f2170c3518131057a18b402e86068047031401186070bea186c1d184530661008e09882c10046181a00fc29d0132197200ec3a3093e1f6a00bc00300da001e007865c800b003c32e8005065a007c24f84790b6e170c36d86a309260aec21c81fd064e119a002c017000a001c03283ea800f0cb400e824c800b005c2ef800f007200cc309802f00d60cb423c85b90d42170c36185b70db616740078613011215b403c81a900c2017c132873b072e059c2b582cd059e11b41138007000a1a2c2848401063a11140cf83e88067005c077801f056a181c24f81e90066109438282a30dcd00e600b800f003e197407782b5093e0ca421184690ff20f740ea823d0545005e007865d003e005c2fa849f07461f6c30d40178bea014c104801f093e00e419683bb0746123414f82b304120cb4329862d081a05b400b4039801e197402981b10bbe0cb400f83bb056a127c194804908461fe4231846908f213ac0ea81f30b6e170c2f782210db61a8c198805100b617dc01c40538bbe0cb4007801f077611e4034807700a501a619684790b861a8c2db86db0bbe007c1dd8077057607fc034407784e20faa02fc08900be0992036c2870131014e2db85c30db61a8c029406b84de18ea030c0890901016e1948381093e0aec15e81fd02460f3c1d684970872119a029c49305760af40f380590f32086427f81428093127c396401f856a000400185e2802f0cb400b801e808b0dcc1cf403785ae0c5407c8348805f19b4007867480430294082401785560ab43518511003a0d84160401586d21792007c049002a003c042832d00e200da007c00f0c590056007804906660ad415282ad05560fac316832d010a005400b8479018202fc1dd82b7057204242db85c30b7216fc05586db09821a8426e878f008a196c01080530c0d008619682ad0556003c31680170572012423c85c309821e3c2dc86a10d861a8c04287e9005e) (ReplayFast.packedGroup 5 0x14dc21e829304160f42015c08504be177a014c00b0c5a072c01280110012002c00a832d0caa004e010800f0362059c23c85b70b8616fc36184dd046e01cc042807b011600742ef83ab0f6e052c0098001007e03fc020865d0316039c30d8157071e082c34f843d07a2194a012c32d001618b414d8009002a059c1438713003a08ea008c6070016004401c832d091200a4012862c8053109410f87dc804b0a6c143801502ce002412e8653004a101c32e4025801e11d413e85c3006608e2008c00b0c0e0cb400486550c5a11e400a8009002202140e283db06260c44009c073003a1d5c2ef4011802209740074011805e0052005c0150012060414b802507f2002c014832d002209ac2ec80130c2611d42e0859700420c6401885ed0756106c3db4021804201a2009c015030209ac2ec822f09420ac43db806d008a17b4009860480230cb4014800b004a0fe400a818502ce186c13585df005a004423a865d0b86013c288873907f2177414b82b504aa193402d84a100e201a200dc01b0f6d00a6012832d002a060430380150052108c329402984d606140b3865d0bbe0fe423e85b70db6194c028802b0cd6044430d844108fa16fc26e85c30a22082c39081c108b611740ca8029086e1f1401d4025852e00540c0800907b609ac1888428802b0054196402384be006e16480b2802b005400d862c803f097c2ed401b8036008c143801f0ef20f841ee82cd05a60c4424680210c3a0fe4329861b0cba11d418c85c30b8216fc28884fb09ba009418c844101ea074422e402587f2014c30380250416063402a402387ba0fe41f082cd0012008c3a7803588de017c32a402380360024011829b003900ce2f980890c89008e03983e106221de400d8009091a0b24082801d8caa02242fa401b8ca2002400a801707ba19540028287008e13bc18380cb08c21d2a00bc0070ca9005600a82430012195414b8287000a194200ac3e10622002411f848d002a09a4135841a802b0f741fc83e1062208fc246800b08ee16dc36d830f0ef20024328823f08e6000c00285df04b2037c04d80dd07d6169424a81e1075a1184031804a80171954004c2d707c200541968607074a005c24682d700360d2401180730016005400e8009004200cc006837f012217c42ed87fd0ad100ce16b801b074a0d240118015003a002400b848d094218ec0b3800b0192185c10584170f06176a011c17b012e003200ec3a50d920fe416b83490ca211f42e186c300e6059c316823b09de12d404a80a8802f0b5c1d2834900e61b240b383f9050e0904196847d0b861b0c11d862c8023082c20b400b85ae0f6c32982d707c2)) (q (ReplayFast.packedGroup 4 0x2c002800102f605e400140058016005400481870312000e32884ef002500060058651001600340338015001200040078011002e061432a832d000a000c00382870b4a177c12d83ab04b216dc24683eb0d5a1b6c013849509261cbc1da83b1088a15ac27180bd049e18fa00bc00b000218b2007c0170c66003c30140178302181a008c0090c5a00441438013800a1952008c009002e013c3fc8487002a06140d881cb0012013c02b80270626195400280030b4a177c049825902060414070805900de03ac172804d06b900060048000801f00140bf84ee8003005c0008655058a0012005c01f004a0044004801502ce0084011800b0036003c18185d7010a17e2007c32d080611dc2dc86550bea0e64021400b80460094010801f002206c4004800b002a059c12f800f065a100c23b85b70b861674361823700e600741d5814b0052041401f80e7008219541c7818b002601ec04583d502ae0bac23880d10fd500a61d5814b01fd008e005862c803f00940088009001600a401081cb005618f4318801f004617c200fc0090c661034038801e8057072c01280290022002400a816700560cb2011c0230f6d00ae32a8021056a11e42e185b90b7e1b0c35084dd0ca61034015823700ba010c11d850b044e08a401a800107320b3c32e85630d3e) (ReplayFast.packedGroup 0 0xc80150012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1321364 : (runProg 5 (evenMask 217) (s1321364,get4 s1321364 0) p1321364).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h28 h29 h44 h50 h58 h59 h64 h92 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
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
  have u3 := (R (R Z3907 u29 29) u93 93)
  have u67 := (R (R Z3908 u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u39 := (R (R Z4054 u29 29) u93 93)
  have u103 := (R (R Z4055 u29 29) u93 93)
  have u114 := (R (R (R Z4059 u29 29) u50 50) u93 93)
  have u63 := (R (R (R Z4064 u29 29) u93 93) u127 127)
  have u102 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109) u117 117)
  have u38 := (R u102 Z1905 102)
  have u118 := (R u126 (R u114 (R u102 Z2796 102) 114) 126)
  have good : Claims4 f s1321364 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1186,Z2655,Z3977⟩,⟨Z454,(R u92 Z1444 92),(R u92 Z3096 92),Z4137⟩,⟨Z702,Z1861,Z3483,Z702⟩,⟨(R u114 Z905 114),Z2267,Z3722,(R u114 Z905 114)⟩⟩,⟨⟨Z152,Z1229,(R u114 Z2684 114),Z4008⟩,⟨Z482,(R u126 Z1546 126),(R u126 Z3305 126),Z482⟩,⟨(R u71 Z751 71),(R (R Z2033 u38 38) u39 39),Z3568,(R u71 Z751 71)⟩,⟨(R Z942 u3 3),(R u126 (R u102 Z2369 102) 126),Z3789,(R Z942 u3 3)⟩⟩,⟨⟨(R u102 Z293 102),Z1331,(R u63 Z2811 63),Z4035⟩,⟨Z529,(R (R Z1632 u28 28) u64 64),Z3339,Z529⟩,⟨Z778,Z2154,Z3613,Z778⟩,⟨(R Z996 u28 28),Z2444,Z3863,(R Z996 u28 28)⟩⟩,⟨⟨(R u71 Z363 71),(R u92 Z1427 92),Z2903,Z4067⟩,⟨(R u92 Z591 92),(R (R (R Z1791 u3 3) u33 33) u39 39),Z3424,(R u92 Z591 92)⟩,⟨(R u65 Z843 65),(R (R Z2222 u105 105) u123 123),Z3656,(R u65 Z843 65)⟩,⟨(R Z1128 u118 118),(R (R (R u114 (R Z2592 u113 113) 114) u118 118) u122 122),Z3948,(R Z1128 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1193,Z2665,Z3987⟩,⟨Z459,Z1511,(R u126 (R u125 Z3188 125) 126),Z4150⟩,⟨(R u7 Z713 7),Z1869,Z3505,(R u7 Z713 7)⟩,⟨(R u114 Z910 114),Z2274,Z3743,(R u114 Z910 114)⟩⟩,⟨⟨Z158,(R u57 Z1245 57),(R u114 Z2688 114),Z4014⟩,⟨Z490,(R u63 Z1560 63),Z3318,Z490⟩,⟨Z764,Z2054,Z3574,Z764⟩,⟨Z954,(R u126 Z2374 126),Z3828,Z954⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1363 u28 28) u59 59),(R u63 Z2824 63),Z4043⟩,⟨Z548,(R u92 Z1651 92),Z3355,Z548⟩,⟨Z795,(R (R Z2168 u105 105) u122 122),Z3617,Z795⟩,⟨Z1030,(R (R Z2461 u44 44) u64 64),Z3875,Z1030⟩⟩,⟨⟨(R u1 Z389 1),(R u92 Z1431 92),(R Z2911 u118 118),Z4074⟩,⟨(R (R Z625 u5 5) u29 29),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3432,(R (R Z625 u5 5) u29 29)⟩,⟨Z866,Z2255,Z3663,Z866⟩,⟨(R u7 Z1146 7),(R Z2616 u59 59),Z3956,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1199,(R u114 Z2675 114),Z3994⟩,⟨Z470,(R (R Z1522 u29 29) u62 62),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z470⟩,⟨(R u7 Z725 7),(R u102 (R u101 Z1936 101) 102),Z3515,(R u7 Z725 7)⟩,⟨Z921,Z2329,Z3758,Z921⟩⟩,⟨⟨Z182,Z1305,Z2693,Z4022⟩,⟨Z499,(R u63 Z1572 63),Z3323,Z499⟩,⟨Z770,(R u57 Z2076 57),Z3579,Z770⟩,⟨Z970,(R u63 Z2385 63),Z3832,Z970⟩⟩,⟨⟨Z334,(R u92 Z1375 92),Z2865,(R (R Z4050 u29 29) u93 93)⟩,⟨(R (R Z571 u28 28) u44 44),(R (R (R Z1735 u33 33) u38 38) u50 50),Z3384,(R (R Z571 u28 28) u44 44)⟩,⟨Z807,(R (R Z2191 u44 44) u59 59),Z3632,Z807⟩,⟨Z1091,Z2487,Z3884,Z1091⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R u92 Z1435 92),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4107⟩,⟨Z664,Z1831,Z3437,Z664⟩,⟨Z881,Z2259,Z3690,Z881⟩,⟨(R u71 Z1163 71),(R (R Z2642 u113 113) u123 123),Z3962,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1205,Z2679,Z4000⟩,⟨Z477,(R u126 Z1541 126),(R u126 Z3301 126),Z477⟩,⟨(R u71 Z742 71),Z2028,Z3550,(R u71 Z742 71)⟩,⟨Z928,Z2342,Z3763,Z928⟩⟩,⟨⟨(R (R Z269 u5 5) u38 38),(R Z1313 u58 58),Z2806,Z4029⟩,⟨Z512,Z1609,Z3331,Z512⟩,⟨Z774,(R (R Z2138 u44 44) u58 58),Z3602,Z774⟩,⟨(R Z991 u28 28),(R (R (R Z2432 u103 103) u109 109) u127 127),Z3859,(R Z991 u28 28)⟩⟩,⟨⟨(R u7 Z342 7),(R u92 Z1423 92),(R Z2880 u64 64),(R (R Z4058 u29 29) u93 93)⟩,⟨Z579,Z1765,Z3390,Z579⟩,⟨(R u1 Z814 1),(R (R Z2217 u105 105) u123 123),Z3645,(R u1 Z814 1)⟩,⟨Z1123,(R u114 Z2583 114),Z3940,Z1123⟩⟩,⟨⟨Z446,(R u92 Z1439 92),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4132⟩,⟨Z695,(R Z1843 u44 44),Z3458,Z695⟩,⟨(R u114 Z897 114),Z2263,Z3713,(R u114 Z897 114)⟩,⟨(R u71 Z1174 71),Z2647,Z3971,(R u71 Z1174 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1187,Z2656,Z3981⟩,⟨Z455,(R u92 Z1445 92),(R u92 Z3097 92),Z4142⟩,⟨Z703,Z1865,Z3493,Z703⟩,⟨(R u114 Z906 114),Z2268,Z3724,(R u114 Z906 114)⟩⟩,⟨⟨Z153,Z1233,(R u114 Z2685 114),Z4009⟩,⟨Z483,(R Z1547 u93 93),(R u126 Z3306 126),Z483⟩,⟨Z758,(R (R Z2034 u38 38) u39 39),Z3569,Z758⟩,⟨(R Z943 u3 3),(R u126 Z2371 126),Z3792,(R Z943 u3 3)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1339 u89 89) u122 122),(R u63 Z2815 63),Z4038⟩,⟨Z535,(R u92 Z1643 92),Z3341,Z535⟩,⟨Z780,(R (R Z2164 u105 105) u122 122),Z3614,Z780⟩,⟨(R u92 Z998 92),(R (R Z2456 u44 44) u64 64),Z3864,(R u92 Z998 92)⟩⟩,⟨⟨(R u71 Z365 71),(R u92 Z1428 92),(R Z2906 u118 118),Z4070⟩,⟨(R u92 Z592 92),Z1799,Z3425,(R u92 Z592 92)⟩,⟨(R u65 Z849 65),Z2251,Z3658,(R u65 Z849 65)⟩,⟨(R u7 Z1135 7),Z2594,Z3951,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1195,Z2666,Z3990⟩,⟨Z460,Z1512,(R u126 (R u125 Z3194 125) 126),Z4158⟩,⟨(R u7 Z714 7),Z1870,Z3509,(R u7 Z714 7)⟩,⟨Z911,Z2275,Z3754,Z911⟩⟩,⟨⟨Z159,(R u57 Z1250 57),(R u114 Z2689 114),Z4017⟩,⟨Z493,(R u63 Z1562 63),Z3319,Z493⟩,⟨Z765,(R u57 Z2067 57),Z3575,Z765⟩,⟨Z958,(R u126 (R u102 Z2375 102) 126),Z3829,Z958⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1364 u28 28) u59 59),(R (R (R Z2856 u103 103) u117 117) u127 127),Z4045⟩,⟨Z557,Z1656,Z3372,Z557⟩,⟨Z796,(R Z2169 u122 122),Z3618,Z796⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z2483,Z3880,(R (R (R Z1075 u69 69) u93 93) u117 117)⟩⟩,⟨⟨(R u1 Z401 1),(R u92 Z1432 92),(R u57 Z2926 57),Z4075⟩,⟨Z626,Z1818,Z3433,Z626⟩,⟨Z869,Z2256,Z3665,Z869⟩,⟨(R u7 Z1148 7),(R Z2618 u59 59),Z3957,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1200,(R u114 Z2676 114),Z3995⟩,⟨Z472,(R (R Z1524 u29 29) u62 62),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z472⟩,⟨Z728,(R u102 (R u101 Z1938 101) 102),Z3534,Z728⟩,⟨Z922,Z2330,Z3759,Z922⟩⟩,⟨⟨Z185,(R (R Z1310 u28 28) u58 58),Z2698,Z4025⟩,⟨Z500,(R Z1574 u29 29),Z3325,Z500⟩,⟨Z771,Z2117,Z3598,Z771⟩,⟨Z971,(R u63 Z2388 63),Z3833,Z971⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1393 u89 89) u123 123),Z2866,(R (R Z4053 u29 29) u93 93)⟩,⟨(R (R Z572 u28 28) u44 44),(R u114 (R u102 Z1750 102) 114),Z3385,(R (R Z572 u28 28) u44 44)⟩,⟨Z809,(R (R Z2193 u44 44) u59 59),Z3633,Z809⟩,⟨Z1099,(R u57 Z2499 57),Z3885,Z1099⟩⟩,⟨⟨Z440,(R u92 Z1436 92),Z3052,Z4109⟩,⟨Z668,Z1837,Z3439,Z668⟩,⟨(R Z887 u50 50),Z2260,Z3696,(R Z887 u50 50)⟩,⟨(R u71 Z1165 71),(R Z2643 u113 113),Z3963,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1219,Z2681,(R (R Z4001 u29 29) u93 93)⟩,⟨Z478,(R u126 Z1542 126),(R u126 Z3302 126),Z478⟩,⟨(R u71 Z745 71),Z2029,Z3563,(R u71 Z745 71)⟩,⟨Z932,(R (R Z2353 u38 38) u62 62),Z3764,Z932⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z1314 u28 28) u58 58),Z2807,Z4030⟩,⟨(R Z514 u3 3),(R (R Z1628 u28 28) u64 64),Z3333,(R Z514 u3 3)⟩,⟨Z775,(R (R Z2140 u44 44) u58 58),Z3603,Z775⟩,⟨(R Z992 u28 28),Z2435,Z3860,(R Z992 u28 28)⟩⟩,⟨⟨(R u7 Z343 7),(R u92 Z1424 92),(R Z2881 u64 64),(R (R Z4060 u29 29) u93 93)⟩,⟨(R u92 Z582 92),Z1773,Z3394,(R u92 Z582 92)⟩,⟨(R u1 Z825 1),(R Z2218 u105 105),Z3647,(R u1 Z825 1)⟩,⟨(R Z1124 u118 118),(R (R (R u114 (R Z2588 u113 113) 114) u118 118) u122 122),Z3942,(R Z1124 u118 118)⟩⟩,⟨⟨Z450,(R u92 Z1440 92),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4133⟩,⟨Z696,(R Z1844 u44 44),Z3463,Z696⟩,⟨(R u114 Z899 114),Z2264,Z3716,(R u114 Z899 114)⟩,⟨(R u71 Z1175 71),Z2652,Z3972,(R u71 Z1175 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1189,Z2657,Z3982⟩,⟨Z456,(R u92 Z1446 92),(R (R Z3099 u122 122) u123 123),Z4144⟩,⟨Z704,Z1866,Z3501,Z704⟩,⟨(R u114 Z908 114),Z2269,Z3733,(R u114 Z908 114)⟩⟩,⟨⟨Z155,(R u57 Z1239 57),(R u114 Z2686 114),Z4010⟩,⟨Z484,Z1553,(R Z3315 u127 127),Z484⟩,⟨Z761,(R u102 Z2048 102),Z3570,Z761⟩,⟨Z947,(R u126 (R u102 Z2372 102) 126),Z3823,Z947⟩⟩,⟨⟨(R u7 Z314 7),Z1341,(R u63 Z2817 63),Z4041⟩,⟨Z546,(R u92 Z1644 92),Z3351,Z546⟩,⟨Z785,(R (R Z2166 u105 105) u122 122),Z3615,Z785⟩,⟨(R u92 Z1011 92),(R (R Z2458 u44 44) u64 64),Z3866,(R u92 Z1011 92)⟩⟩,⟨⟨(R u71 Z368 71),(R u92 Z1429 92),(R Z2908 u118 118),Z4071⟩,⟨Z594,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3427,Z594⟩,⟨(R (R Z859 u89 89) u113 113),Z2252,Z3660,(R (R Z859 u89 89) u113 113)⟩,⟨(R u7 Z1137 7),Z2613,Z3952,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1196,Z2667,Z3991⟩,⟨Z462,Z1514,(R u126 (R (R Z3210 u118 118) u122 122) 126),Z4159⟩,⟨(R u7 Z722 7),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),Z3510,(R u7 Z722 7)⟩,⟨Z917,(R u37 Z2278 37),Z3756,Z917⟩⟩,⟨⟨Z161,(R u57 Z1251 57),Z2690,(R (R Z4018 u29 29) u93 93)⟩,⟨Z496,(R u63 Z1563 63),Z3321,Z496⟩,⟨Z768,(R u57 Z2070 57),Z3577,Z768⟩,⟨Z961,Z2382,Z3830,Z961⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1365 u28 28) u59 59),(R (R (R Z2858 u103 103) u117 117) u127 127),Z4046⟩,⟨(R (R Z569 u28 28) u44 44),Z1712,Z3376,(R (R Z569 u28 28) u44 44)⟩,⟨Z797,Z2170,Z3619,Z797⟩,⟨Z1076,Z2485,Z3881,Z1076⟩⟩,⟨⟨(R u1 Z402 1),(R u92 Z1433 92),(R u57 Z2927 57),Z4105⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z1822,Z3434,(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨Z875,Z2257,Z3670,Z875⟩,⟨(R u7 Z1149 7),(R Z2619 u59 59),Z3960,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1201,(R u114 Z2677 114),Z3996⟩,⟨Z473,(R (R Z1525 u29 29) u62 62),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z473⟩,⟨(R u71 Z739 71),(R (R u102 Z1957 102) u118 118),Z3545,(R u71 Z739 71)⟩,⟨Z924,Z2333,Z3760,Z924⟩⟩,⟨⟨(R Z188 u67 67),(R (R Z1311 u28 28) u58 58),(R u37 Z2712 37),Z4026⟩,⟨Z503,Z1606,Z3327,Z503⟩,⟨Z772,Z2124,Z3599,Z772⟩,⟨Z976,(R u63 Z2392 63),Z3854,Z976⟩⟩,⟨⟨(R u7 Z340 7),(R u92 Z1421 92),Z2869,(R (R Z4056 u29 29) u93 93)⟩,⟨(R u92 Z575 92),(R u114 Z1752 114),Z3386,(R u92 Z575 92)⟩,⟨Z810,(R (R Z2194 u44 44) u59 59),Z3635,Z810⟩,⟨Z1113,(R u57 Z2503 57),Z3886,Z1113⟩⟩,⟨⟨Z443,(R u92 Z1437 92),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4110⟩,⟨Z675,(R Z1839 u44 44),Z3446,Z675⟩,⟨(R u114 Z894 114),Z2261,Z3708,(R u114 Z894 114)⟩,⟨(R u71 Z1169 71),(R (R Z2644 u113 113) u123 123),(R (R Z3964 u29 29) u93 93),(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1221,Z2682,Z4002⟩,⟨Z479,(R u126 Z1544 126),(R u126 Z3303 126),Z479⟩,⟨(R u71 Z746 71),Z2030,Z3564,(R u71 Z746 71)⟩,⟨Z935,(R (R Z2354 u38 38) u62 62),Z3784,Z935⟩⟩,⟨⟨Z290,(R u92 Z1325 92),(R u63 Z2808 63),Z4031⟩,⟨(R Z515 u3 3),(R (R Z1629 u28 28) u64 64),Z3335,(R Z515 u3 3)⟩,⟨Z776,(R (R Z2141 u44 44) u58 58),Z3604,Z776⟩,⟨(R Z994 u28 28),Z2437,Z3861,(R Z994 u28 28)⟩⟩,⟨⟨(R u7 Z344 7),(R u92 Z1425 92),(R Z2884 u64 64),(R (R Z4061 u29 29) u93 93)⟩,⟨(R u92 Z584 92),(R (R (R Z1787 u3 3) u33 33) u39 39),Z3397,(R u92 Z584 92)⟩,⟨Z833,(R (R Z2219 u105 105) u123 123),Z3651,Z833⟩,⟨(R Z1126 u118 118),(R (R (R u114 (R Z2589 u113 113) 114) u118 118) u122 122),Z3943,(R Z1126 u118 118)⟩⟩,⟨⟨Z452,(R u92 Z1441 92),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4135⟩,⟨Z700,Z1848,Z3469,Z700⟩,⟨Z901,Z2265,Z3718,Z901⟩,⟨Z1182,Z2653,Z3973,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1191,Z2664,(R (R Z3983 u29 29) u93 93)⟩,⟨Z457,Z1500,(R u126 (R u125 Z3187 125) 126),Z4148⟩,⟨(R u7 Z710 7),Z1868,Z3503,(R u7 Z710 7)⟩,⟨(R u114 Z909 114),Z2270,Z3742,(R u114 Z909 114)⟩⟩,⟨⟨Z157,(R u57 Z1244 57),(R u114 Z2687 114),Z4013⟩,⟨Z487,Z1559,Z3317,Z487⟩,⟨Z762,(R u102 Z2051 102),Z3572,Z762⟩,⟨Z952,(R u102 Z2373 102),Z3826,Z952⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1358,(R u63 Z2821 63),Z4042⟩,⟨Z547,(R u92 Z1650 92),Z3352,Z547⟩,⟨Z788,(R (R Z2167 u105 105) u122 122),Z3616,Z788⟩,⟨Z1019,(R (R Z2460 u44 44) u64 64),Z3868,Z1019⟩⟩,⟨⟨Z387,(R u92 Z1430 92),(R Z2909 u118 118),Z4072⟩,⟨Z599,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3430,Z599⟩,⟨Z864,Z2253,Z3661,Z864⟩,⟨(R u7 Z1139 7),(R Z2615 u59 59),Z3955,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1197,(R u114 Z2674 114),Z3992⟩,⟨Z467,Z1517,(R u63 Z3231 63),Z4162⟩,⟨(R u7 Z723 7),(R u102 (R u101 Z1932 101) 102),Z3512,(R u7 Z723 7)⟩,⟨Z919,(R Z2299 u61 61),Z3757,Z919⟩⟩,⟨⟨(R Z164 u3 3),Z1288,Z2691,Z4019⟩,⟨Z497,(R u63 Z1571 63),Z3322,Z497⟩,⟨Z769,(R u57 Z2074 57),Z3578,Z769⟩,⟨(R Z964 u67 67),Z2383,Z3831,(R Z964 u67 67)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z1366 u28 28) u59 59),Z2859,Z4047⟩,⟨(R (R Z570 u28 28) u44 44),Z1727,Z3382,(R (R Z570 u28 28) u44 44)⟩,⟨Z799,Z2188,Z3620,Z799⟩,⟨Z1087,Z2486,Z3883,Z1087⟩⟩,⟨⟨(R u65 Z424 65),(R u92 Z1434 92),(R u57 Z2928 57),Z4106⟩,⟨Z652,Z1825,Z3436,Z652⟩,⟨Z878,Z2258,Z3689,Z878⟩,⟨(R u71 Z1161 71),(R (R Z2641 u113 113) u123 123),Z3961,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1202,Z2678,Z3999⟩,⟨Z476,(R u126 Z1539 126),(R (R u63 (R Z3235 u61 61) 63) u64 64),Z476⟩,⟨(R u71 Z740 71),Z2011,Z3548,(R u71 Z740 71)⟩,⟨Z926,Z2336,Z3762,Z926⟩⟩,⟨⟨Z247,(R (R Z1312 u28 28) u58 58),Z2757,Z4027⟩,⟨Z509,Z1608,Z3328,Z509⟩,⟨Z773,Z2135,Z3601,Z773⟩,⟨Z982,(R Z2404 u39 39),Z3858,Z982⟩⟩,⟨⟨(R u7 Z341 7),(R u92 Z1422 92),Z2878,(R (R Z4057 u29 29) u93 93)⟩,⟨Z576,(R u114 (R u102 Z1755 102) 114),Z3388,Z576⟩,⟨Z811,(R (R Z2195 u44 44) u59 59),Z3644,Z811⟩,⟨Z1119,(R u57 Z2506 57),Z3939,Z1119⟩⟩,⟨⟨Z444,(R u92 Z1438 92),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z4111⟩,⟨Z689,(R Z1842 u44 44),Z3456,Z689⟩,⟨Z895,Z2262,Z3710,Z895⟩,⟨(R u71 Z1172 71),(R (R Z2646 u113 113) u123 123),Z3965,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨Z141,Z1226,Z2683,Z4005⟩,⟨Z481,(R u126 Z1545 126),(R u126 Z3304 126),Z481⟩,⟨(R u71 Z749 71),Z2031,Z3566,(R u71 Z749 71)⟩,⟨(R Z938 u3 3),(R u126 Z2367 126),Z3787,(R Z938 u3 3)⟩⟩,⟨⟨(R u102 Z291 102),(R u92 Z1326 92),Z2810,(R (R Z4034 u29 29) u93 93)⟩,⟨(R Z519 u3 3),(R (R Z1631 u28 28) u64 64),Z3337,(R Z519 u3 3)⟩,⟨Z777,(R (R Z2143 u44 44) u58 58),Z3611,Z777⟩,⟨(R Z995 u28 28),Z2439,Z3862,(R Z995 u28 28)⟩⟩,⟨⟨Z360,(R u92 Z1426 92),Z2902,(R (R Z4062 u29 29) u93 93)⟩,⟨(R u92 Z588 92),(R (R (R Z1788 u3 3) u33 33) u39 39),Z3412,(R u92 Z588 92)⟩,⟨(R u65 Z840 65),(R (R Z2220 u105 105) u123 123),Z3654,(R u65 Z840 65)⟩,⟨(R Z1127 u118 118),(R (R u114 (R Z2591 u113 113) 114) u122 122),(R (R Z3944 u29 29) u93 93),(R Z1127 u118 118)⟩⟩,⟨⟨Z453,(R u92 Z1442 92),Z3095,Z4136⟩,⟨Z701,Z1851,Z3472,Z701⟩,⟨(R u114 Z903 114),Z2266,Z3719,(R u114 Z903 114)⟩,⟨Z1184,Z2654,Z3976,Z1184⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1321364 ok1321364)
