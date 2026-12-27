import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 3422855189) (lf 62129722712165) (lf 139648446742556)) (node (lf 5704425477) (lf 69823350956091) (lf 8523849851) (lf 15034024032)) (node (lf 106113677910173) (lf 13758931085) (lf 3457325) (lf 106113677910173)) (node (lf 129205167038635) (lf 139103322218653) (lf 3219847) (lf 129205167038635))) (node (node (lf 11074183301) (lf 450585) (lf 132507057627309) (lf 139649252048936)) (node (lf 88520954929289) (lf 105015911309471) (lf 16846250171) (lf 138552693194836)) (node (lf 11476967587) (lf 132506252353741) (lf 3227975) (lf 11476967587)) (node (lf 3288719399) (lf 1843297) (lf 10201653272) (lf 3288719399))) (node (node (lf 95117487743109) (lf 138001260044443) (lf 140203773452463) (lf 138550679928886)) (node (lf 85837127663781805736230924) (lf 565315) (lf 69826438225983) (lf 85837127663781805736230924)) (node (lf 125905692565637) (lf 14967038103) (lf 3424599) (lf 125905692565637)) (node (lf 62125695688749) (lf 1603340847750594628) (lf 15435874311) (lf 62125695688749))) (node (node (lf 11879456909) (lf 4094009373) (lf 1007715) (lf 126456722931776)) (node (lf 10805829783) (lf 7896134315035445444742) (lf 3326211) (lf 10805829783)) (node (lf 127005875364007) (lf 14967070875) (lf 3408231) (lf 127005875364007)) (node (lf 132504104607917) (lf 1892521) (lf 117657945423896) (lf 132504104607917)))) (node (node (node (lf 1597573) (lf 1387141673934684180) (lf 62129722662989) (lf 105564391079976)) (node (lf 954846693886673028) (lf 69823216705567) (lf 8523833451) (lf 16913072252)) (node (lf 106113677893785) (lf 8707854109071898083468) (lf 3375413) (lf 106113677893785)) (node (lf 90673421238059478307651620) (lf 139103053652125) (lf 3441021) (lf 90673421238059478307651620))) (node (node (lf 319495) (lf 335897) (lf 139104127393965) (lf 138550008840236)) (node (lf 1269787) (lf 140200551833775) (lf 1711436586065690684) (lf 139652339056726)) (node (lf 8338730055520019054755) (lf 5839151123) (lf 3244363) (lf 8338730055520019054755)) (node (lf 7449600047) (lf 15101321377) (lf 12214255623) (lf 7449600047))) (node (node (lf 112711552966797) (lf 9224227824150619963546) (lf 9372026984762097385646) (lf 13423296570)) (node (lf 6936696433977169445004) (lf 1614019) (lf 14093884496544365527102) (lf 6936696433977169445004)) (node (lf 1026915284316102788) (lf 1761433) (lf 3375457) (lf 1026915284316102788)) (node (lf 62125695672337) (lf 1062975421309026468) (lf 85772107743256) (lf 62125695672337))) (node (node (lf 7674638256168252833928) (lf 106115557187757) (lf 811059) (lf 1638467)) (node (lf 12819095707) (lf 1925325) (lf 3547567) (lf 12819095707)) (node (lf 8486322024707295297670) (lf 53332555767885) (lf 3375473) (lf 8486322024707295297670)) (node (lf 8855234388183685070992) (lf 1974473) (lf 131951596797976) (lf 8855234388183685070992)))) (node (node (node (lf 1597587) (lf 105015642742935) (lf 59930162339885) (lf 13892911144)) (node (lf 100615582834835) (lf 106115691405471) (lf 8255135803) (lf 14362001487)) (node (lf 123708011454617) (lf 909391) (lf 3522869) (lf 123708011454617)) (node (lf 130303739125925) (lf 69825498701915) (lf 3359103) (lf 130303739125925))) (node (node (lf 1368199) (lf 105016045559987) (lf 69826572574827) (lf 13087719478)) (node (lf 102815008792731) (lf 9371806279240076607646) (lf 139105067180221) (lf 138554572243056)) (node (lf 3020234789) (lf 1531274456545771588) (lf 3342673) (lf 3020234789)) (node (lf 11745452199) (lf 7181475939) (lf 1597575) (lf 11745452199))) (node (node (lf 1433745) (lf 4094124077) (lf 1657386792662171696) (lf 138550948364346)) (node (lf 8117414157133615890572) (lf 1613893) (lf 140204511707358) (lf 8117414157133615890572)) (node (lf 56628540203047) (lf 1843401) (lf 3514795) (lf 56628540203047)) (node (lf 97318524526761) (lf 13208400242012121219110) (lf 102264782405656) (lf 97318524526761))) (node (node (lf 10403094675) (lf 139100906021037) (lf 2056371) (lf 15435874371)) (node (lf 14966841503) (lf 1679437) (lf 3211535) (lf 14966841503)) (node (lf 11879653543) (lf 68725987057693) (lf 3482023) (lf 11879653543)) (node (lf 483379) (lf 7449960547) (lf 13087506460) (lf 483379)))) (node (node (node (lf 1409392645) (lf 100617260679318) (lf 139104127639725) (lf 125355600674856)) (node (lf 7895918115861830975622) (lf 140200686117047) (lf 16980598971) (lf 16913129596)) (node (lf 8265006124671624741008) (lf 62128917192781) (lf 3350935) (lf 8265006124671624741008)) (node (lf 8707655931444491223180) (lf 69825364418591) (lf 3473791) (lf 8707655931444491223180))) (node (node (lf 7379454317793297612932) (lf 105015911276699) (lf 140203907735783) (lf 117659958689846)) (node (lf 981871590655615122) (lf 106115624304800) (lf 1139548160517701820) (lf 981871590655615122)) (node (lf 6778298373) (lf 1761367) (lf 3473749) (lf 6778298373)) (node (lf 16040452263) (lf 15504007331) (lf 14227767303) (lf 16040452263))) (node (node (lf 5435957261) (lf 68723570860077) (lf 16175194289) (lf 116561118134336)) (node (lf 6375596059) (lf 8412670172896167502018) (lf 1148555359906676926) (lf 6375596059)) (node (lf 100617059377319) (lf 104576584825608357357961242) (lf 3457381) (lf 100617059377319)) (node (lf 132504104607919) (lf 1071983720075411622) (lf 13423018008) (lf 132504104607919))) (node (node (lf 1946361877) (lf 139100905906333) (lf 7986798679) (lf 1638479)) (node (lf 53328528777233) (lf 14832771277) (lf 3522845) (lf 53328528777233)) (node (lf 32438747504683) (lf 139103053766813) (lf 3424627) (lf 32438747504683)) (node (lf 12282388627) (lf 16846282987) (lf 125354795368476) (lf 12282388627))))) (node (node (node (node (lf 1106053) (lf 499749) (lf 68727060930667) (lf 94569274638376)) (node (lf 86321931657363) (lf 69823350956087) (lf 8389615723) (lf 15302459492)) (node (lf 106113677910169) (lf 15906611405) (lf 3522861) (lf 106113677910169)) (node (lf 1053937981860438178) (lf 139103053717709) (lf 3375485) (lf 1053937981860438178))) (node (node (lf 13221798021) (lf 3691323417) (lf 139104127590605) (lf 102266124582956)) (node (lf 10805780631) (lf 140200551866551) (lf 16846119099) (lf 125358687682646)) (node (lf 15235063971) (lf 5839167571) (lf 3342663) (lf 15235063971)) (node (lf 4228259887) (lf 1585320401457348688) (lf 10470088732) (lf 4228259887))) (node (node (lf 95118293082253) (lf 7010609527555859234970) (lf 9372026984762366017742) (lf 139650191573046)) (node (lf 88521223397525) (lf 581699) (lf 14093884496544902529118) (lf 88521223397525)) (node (lf 774711505958748292) (lf 1761493) (lf 3490135) (lf 774711505958748292)) (node (lf 62125695688745) (lf 1603340847750594596) (lf 15436144742) (lf 62125695688745))) (node (node (lf 10805715081) (lf 8389107757) (lf 1007699) (lf 131954281152576)) (node (lf 12819112095) (lf 12175328519692063703106) (lf 3350935) (lf 12819112095)) (node (lf 6715398561535624495238) (lf 1810525) (lf 3424615) (lf 6715398561535624495238)) (node (lf 132503030833297) (lf 1974501) (lf 123155503644696) (lf 132503030833297)))) (node (node (node (lf 1204359) (lf 1499191) (lf 62129722662957) (lf 13087604776)) (node (lf 1237015) (lf 96111964126363120197550110) (lf 8523833435) (lf 17047289982)) (node (lf 106113677893777) (lf 663631) (lf 3424565) (lf 106113677893777)) (node (lf 90673421238059478307602444) (lf 9298167940976811344076) (lf 3473789) (lf 90673421238059478307602444))) (node (node (lf 581639) (lf 1531963) (lf 8855504637150434525356) (lf 102266795671606)) (node (lf 32437673631771) (lf 140200551833759) (lf 1711436586065559612) (lf 126458870415456)) (node (lf 1351717) (lf 14430150867) (lf 3342667) (lf 1351717)) (node (lf 11879702695) (lf 15101304993) (lf 12214919222) (lf 11879702695))) (node (node (lf 385031) (lf 9224218816401005428890) (lf 1974385) (lf 13893058618)) (node (lf 8117288054694580748428) (lf 1630403) (lf 14093884494345342271550) (lf 8117288054694580748428)) (node (lf 1368103) (lf 1843413) (lf 3408225) (lf 1368103)) (node (lf 62126769446953) (lf 1892455) (lf 92369177608216) (lf 62126769446953))) (node (node (lf 1543675923) (lf 106115557187741) (lf 13651140118577370775602) (lf 1638595)) (node (lf 14966579355) (lf 1794243) (lf 3178765) (lf 14966579355)) (node (lf 1384489) (lf 68725987057749) (lf 3408241) (lf 1384489)) (node (lf 8855301943827497287824) (lf 1974441) (lf 138548666662936) (lf 8855301943827497287824)))) (node (node (node (lf 1597603) (lf 855784546461073558) (lf 132507057873069) (lf 116559507521576)) (node (lf 100615985504407) (lf 140200686117051) (lf 17114833147) (lf 15301640271)) (node (lf 123708011454609) (lf 1695943) (lf 3359035) (lf 123708011454609)) (node (lf 130304007577765) (lf 69825498701911) (lf 3383707) (lf 130304007577765))) (node (node (lf 1630343) (lf 138001528627387) (lf 69826572574823) (lf 13423263798)) (node (lf 102814874558611) (lf 1581121) (lf 139105000063196) (lf 139654889193596)) (node (lf 55528357437477) (lf 1531274456545771540) (lf 3375445) (lf 55528357437477)) (node (lf 12819226795) (lf 6778806307) (lf 1638407) (lf 12819226795))) (node (node (lf 1433759) (lf 4094124061) (lf 1657386792661942320) (lf 13087801408)) (node (lf 2214846487) (lf 55531042086981) (lf 140204511707326) (lf 2214846487)) (node (lf 88858040197222780681601030) (lf 1843353) (lf 3375461) (lf 88858040197222780681601030)) (node (lf 106114751783085) (lf 13208400238163494748198) (lf 105563317338136) (lf 106114751783085))) (node (node (lf 10403111059) (lf 106115557073053) (lf 137454121795762) (lf 15436636262)) (node (lf 1318945) (lf 5436448837) (lf 3244303) (lf 1318945)) (node (lf 11342766217) (lf 68725718556701) (lf 3506545) (lf 11342766217)) (node (lf 3959840787) (lf 7181459499) (lf 13423050780) (lf 3959840787)))) (node (node (node (lf 4630618117) (lf 104465886920854) (lf 139104396091621) (lf 126455112319016)) (node (lf 7896026205551422750854) (lf 140200686117039) (lf 17114816747) (lf 125358553464916)) (node (lf 2617548835) (lf 62128917192721) (lf 3547567) (lf 2617548835)) (node (lf 8707709976289488486540) (lf 140202833862871) (lf 3506559) (lf 8707709976289488486540))) (node (node (lf 1155085) (lf 105015911211163) (lf 140203907735727) (lf 125356540198966)) (node (lf 981886983952621714) (lf 869299194305052832) (lf 139104060407996) (lf 981886983952621714)) (node (lf 95119098552483) (lf 12618104422856248672326) (lf 3490133) (lf 95119098552483)) (node (lf 16040583343) (lf 15772442787) (lf 14228185172) (lf 16040583343))) (node (node (lf 5436088337) (lf 4362575917) (lf 1085498367919390896) (lf 117660629778496)) (node (lf 4228112407) (lf 7822338331541218279556) (lf 3195139) (lf 4228112407)) (node (lf 127005875314855) (lf 14967087323) (lf 3506533) (lf 127005875314855)) (node (lf 106114751766697) (lf 1892581) (lf 10201194520) (lf 106114751766697))) (node (node (lf 46731190542357) (lf 1135012671898730668) (lf 7986798647) (lf 1695944)) (node (lf 53330676293661) (lf 15906513101) (lf 3178785) (lf 53330676293661)) (node (lf 10994736881380318601250) (lf 139103322218709) (lf 3252619) (lf 10994736881380318601250)) (node (lf 12550824099) (lf 16040943787) (lf 126454307012636) (lf 12550824099))))) (node (node (node (node (lf 1204357) (lf 499733) (lf 59930565189677) (lf 100066832859176)) (node (lf 86321931657349) (lf 69823216705591) (lf 8389615707) (lf 15436677222)) (node (lf 123708011454623) (lf 14832738445) (lf 3178801) (lf 123708011454623)) (node (lf 1053944579064422562) (lf 121510330736797) (lf 3391869) (lf 1053944579064422562))) (node (node (lf 7231862348606289805445) (lf 532521) (lf 139104127590573) (lf 13423181868)) (node (lf 10268893321) (lf 140200551866543) (lf 2072701) (lf 126458199326806)) (node (lf 11476983971) (lf 6107603027) (lf 3162443) (lf 11476983971)) (node (lf 7449485359) (lf 1585320401457348640) (lf 11274616839) (lf 7449485359))) (node (node (lf 95118293049477) (lf 9224227824150620029098) (lf 8855513644349823500462) (lf 105565599039546)) (node (lf 121506840682651) (lf 680003) (lf 14093884496544902529086) (lf 121506840682651)) (node (lf 1026915284316102818) (lf 1843415) (lf 3539287) (lf 1026915284316102818)) (node (lf 62125695672361) (lf 1603340847750348836) (lf 16107233392) (lf 62125695672361))) (node (node (lf 11879456905) (lf 8389107741) (lf 1007667) (lf 138551351017536)) (node (lf 14966595743) (lf 1679555) (lf 3449251) (lf 14966595743)) (node (lf 8486285992611741450374) (lf 53332555817045) (lf 3457383) (lf 8486285992611741450374)) (node (lf 106114751733905) (lf 1876169) (lf 125354526933016) (lf 106114751733905)))) (node (node (node (lf 1335431) (lf 4228309031) (lf 68727060930605) (lf 13423149096)) (node (lf 47832446984211) (lf 106115691405495) (lf 8523833403) (lf 14227767375)) (node (lf 123708011454621) (lf 647239) (lf 3473717) (lf 123708011454621)) (node (lf 97318390292645) (lf 8265136760400524181660) (lf 3506557) (lf 97318390292645))) (node (node (lf 1122439) (lf 94905178124558541550665770) (lf 1957999) (lf 105565330604086)) (node (lf 32437539397651) (lf 9371810785588751483038) (lf 14020088513050138345532) (lf 131956831289446)) (node (lf 55528088969251) (lf 8043744303020015894674) (lf 3178833) (lf 55528088969251)) (node (lf 12819243183) (lf 1013431976714698912) (lf 12483354682) (lf 12819243183))) (node (node (lf 9961593105864873607174) (lf 1548349) (lf 62129856946257) (lf 116560715481146)) (node (lf 8117414157133615939724) (lf 1728707) (lf 140204578693311) (lf 8117414157133615939724)) (node (lf 56627600613411) (lf 1745097) (lf 3440993) (lf 56627600613411)) (node (lf 62125695639569) (lf 61029808365639) (lf 94568200896536) (lf 62125695639569))) (node (node (lf 1812127763) (lf 139101174472891) (lf 2056419) (lf 14228676692)) (node (lf 12819095703) (lf 1925339) (lf 3244301) (lf 12819095703)) (node (lf 11342766245) (lf 53332555767837) (lf 3441009) (lf 11342766245)) (node (lf 1466419) (lf 1646761) (lf 139648178307096) (lf 1466419)))) (node (node (node (lf 873787397950718084) (lf 104465887019174) (lf 139104127639781) (lf 117659019165736)) (node (lf 118209782161559) (lf 106115691372719) (lf 16980599019) (lf 15435874383)) (node (lf 8264866511433774596240) (lf 1827023) (lf 3522875) (lf 8264866511433774596240)) (node (lf 130303739076749) (lf 53332690001951) (lf 3408255) (lf 130303739076749))) (node (node (lf 92919001325701) (lf 103916399648923) (lf 62129856897071) (lf 13893025846)) (node (lf 120409073885339) (lf 869299194305052832) (lf 139105000063164) (lf 120409073885339)) (node (lf 6778331173) (lf 1531274456545656852) (lf 3391829) (lf 6778331173)) (node (lf 16040452267) (lf 6913024035) (lf 1638535) (lf 16040452267))) (node (node (lf 927837191354318982) (lf 8389107771) (lf 1657386792527724592) (lf 13423345728)) (node (lf 4228128799) (lf 55531042021381) (lf 140204511576254) (lf 4228128799)) (node (lf 100616656707747) (lf 1646745) (lf 3391845) (lf 100616656707747)) (node (lf 132503030849709) (lf 15504007335) (lf 10201096216) (lf 132503030849709))) (node (node (lf 1220629) (lf 139101174472877) (lf 8523800679) (lf 16107724912)) (node (lf 18144022470681) (lf 5436448781) (lf 3326223) (lf 18144022470681)) (node (lf 11342749833) (lf 139103322218715) (lf 3359091) (lf 11342749833)) (node (lf 12550856883) (lf 16040960235) (lf 116558702215196) (lf 12550856883)))) (node (node (node (lf 11074084997) (lf 532535) (lf 132507057823917) (lf 131952670539816)) (node (lf 1253401) (lf 140200686117023) (lf 17114816731) (lf 126458065109076)) (node (lf 6644129827) (lf 12396644407632502292496) (lf 3227973) (lf 6644129827)) (node (lf 8707709974640019669132) (lf 140202833862815) (lf 3539327) (lf 8707709974640019669132))) (node (node (lf 9887797112474236461060) (lf 138001528610971) (lf 140203773485287) (lf 126456051843126)) (node (lf 1286173) (lf 106115624206496) (lf 2089087) (lf 1286173)) (node (lf 125905692565667) (lf 12618104422856248672278) (lf 3539285) (lf 125905692565667)) (node (lf 8781505959783715651750) (lf 8634112179769926238370) (lf 14362001415) (lf 8781505959783715651750))) (node (node (lf 5436219409) (lf 4362575901) (lf 1007735) (lf 123158187999296)) (node (lf 6375596055) (lf 12027664488512300269574) (lf 3227907) (lf 6375596055)) (node (lf 127005338427555) (lf 14832853203) (lf 3539301) (lf 127005338427555)) (node (lf 97318390276241) (lf 1974503) (lf 13892780056) (lf 97318390276241))) (node (node (lf 5704458261) (lf 1135011022429847708) (lf 7986667575) (lf 14228717652)) (node (lf 87045020344130017658339344) (lf 14832738501) (lf 3211559) (lf 87045020344130017658339344)) (node (lf 102816082665643) (lf 139103322218701) (lf 3449251) (lf 102816082665643)) (node (lf 12550824083) (lf 9224444023324234498218) (lf 131951865233436) (lf 12550824083))))) (node (node (node (node (lf 1335429) (lf 303125) (lf 68727060930661) (lf 102265856147496)) (node (lf 117108525703317) (lf 69823216705583) (lf 8389615675) (lf 16107765872)) (node (lf 88521223381137) (lf 15906480269) (lf 3211569) (lf 88521223381137)) (node (lf 1417261) (lf 139103053717661) (lf 3416479) (lf 1417261))) (node (node (lf 188423) (lf 532505) (lf 130307497500845) (lf 116559775957036)) (node (lf 720660063086346376) (lf 140200551866527) (lf 1711436586065690716) (lf 131955757547606)) (node (lf 15235080355) (lf 5704933395) (lf 3195211) (lf 15235080355)) (node (lf 4228243495) (lf 1585320401323032608) (lf 11275395112) (lf 4228243495))) (node (node (lf 112710479093893) (lf 9224227824150620029082) (lf 9372026984762365821102) (lf 13087752250)) (node (lf 121506840682637) (lf 811075) (lf 14093884496544902398014) (lf 121506840682637)) (node (lf 1026913085091496068) (lf 1761481) (lf 3359067) (lf 1026913085091496068)) (node (lf 62126769446957) (lf 15906676901) (lf 16912539772) (lf 62126769446957))) (node (node (lf 11879587985) (lf 68723570745373) (lf 811091) (lf 139650862661696)) (node (lf 10671579287) (lf 1794253) (lf 3514795) (lf 10671579287)) (node (lf 8486322024707362447494) (lf 68725718605853) (lf 3506535) (lf 8486322024707362447494)) (node (lf 132504104607889) (lf 1876137) (lf 126454038577176) (lf 132504104607889)))) (node (node (node (lf 1335443) (lf 105015642841255) (lf 68726792429613) (lf 11274936360)) (node (lf 84022336846697872777953286) (lf 106115691405487) (lf 8255266875) (lf 14228774996)) (node (lf 106113677861009) (lf 778319) (lf 3506485) (lf 106113677861009)) (node (lf 103915460059301) (lf 53332690034775) (lf 3539325) (lf 103915460059301))) (node (node (lf 1237127) (lf 94905178124558541550665754) (lf 62129856929895) (lf 12214362166)) (node (lf 50031738724379) (lf 9371810785588483047582) (lf 1711436585126035516) (lf 139653412798566)) (node (lf 6778298403) (lf 1744981) (lf 3244369) (lf 6778298403)) (node (lf 16040468655) (lf 6913040483) (lf 12886007872) (lf 16040468655))) (node (node (lf 1302673) (lf 4362575931) (lf 1657386792662171728) (lf 126456320278586)) (node (lf 8117414155484147122316) (lf 1859779) (lf 140203773386943) (lf 8117414155484147122316)) (node (lf 56628540153895) (lf 1745049) (lf 3490145) (lf 56628540153895)) (node (lf 91880723694654925561987088) (lf 13208400242012121219142) (lf 100065759117336) (lf 91880723694654925561987088))) (node (node (lf 10134659219) (lf 103916399599773) (lf 2056403) (lf 14362894422)) (node (lf 14966579351) (lf 1053962173398220994) (lf 3162383) (lf 14966579351)) (node (lf 97318121824393) (lf 53332555702301) (lf 3457393) (lf 97318121824393)) (node (lf 450611) (lf 1080990369708572840) (lf 92369446043676) (lf 450611)))) (node (node (node (lf 1089541) (lf 104465887019158) (lf 130307900350637) (lf 123156577386536)) (node (lf 118209782210711) (lf 106115691372703) (lf 16980599003) (lf 16107823216)) (node (lf 8265006124671624773776) (lf 1958095) (lf 3326271) (lf 8265006124671624773776)) (node (lf 6936768500368374268044) (lf 69825498701855) (lf 3441023) (lf 6936768500368374268044))) (node (node (lf 92919001391241) (lf 105015911276715) (lf 69826572574767) (lf 116560447045686)) (node (lf 120409073868947) (lf 106115624304816) (lf 139104999932092) (lf 120409073868947)) (node (lf 6778363941) (lf 990909030104334484) (lf 3424597) (lf 6778363941)) (node (lf 12819226791) (lf 15772475619) (lf 1695879) (lf 12819226791))) (node (node (lf 3288473613) (lf 33539064438813) (lf 16175194349) (lf 13893107776)) (node (lf 6375612447) (lf 11953868503918561476612) (lf 140203706269886) (lf 6375612447)) (node (lf 127004935774371) (lf 1008923978503880856) (lf 3424613) (lf 127004935774371)) (node (lf 106114751783081) (lf 16040911015) (lf 13087473688) (lf 106114751783081))) (node (node (lf 5704425491) (lf 139101174472861) (lf 8523800663) (lf 16913031292)) (node (lf 53328528777241) (lf 5167947789) (lf 3211543) (lf 53328528777241)) (node (lf 792726454291169416) (lf 139103053766869) (lf 3391859) (lf 792726454291169416)) (node (lf 12282388643) (lf 15906726059) (lf 117658213859356) (lf 12282388643)))) (node (node (node (lf 11074117765) (lf 450601) (lf 139104396091565) (lf 138549740404776)) (node (lf 10268893333) (lf 105015911309487) (lf 17114816699) (lf 131955623329876)) (node (lf 11208532131) (lf 12396716465226540220432) (lf 3211591) (lf 11208532131)) (node (lf 8707709976289488437388) (lf 8265145767599913156766) (lf 10200743943) (lf 8707709976289488437388))) (node (node (lf 86321394720901) (lf 102816351084699) (lf 140203773485231) (lf 131953610063926)) (node (lf 85837127663781805736280084) (lf 106115489988768) (lf 69827243663423) (lf 85837127663781805736280084)) (node (lf 95119098552453) (lf 12618104419007622332438) (lf 3359063) (lf 95119098552453)) (node (lf 1450033) (lf 1876069) (lf 14362402902) (lf 1450033))) (node (node (lf 10805715085) (lf 8389140541) (lf 974947) (lf 125357211287616)) (node (lf 6375858207) (lf 12027736546106338197510) (lf 3252619) (lf 6375858207)) (node (lf 127005875298467) (lf 14832853147) (lf 3359079) (lf 127005875298467)) (node (lf 106114751766673) (lf 1892553) (lf 116558433779736) (lf 106114751766673))) (node (node (lf 5704491029) (lf 1564735) (lf 2056315) (lf 14362935382)) (node (lf 88521357631641) (lf 15906480325) (lf 3195179) (lf 88521357631641)) (node (lf 102815948431523) (lf 123709890863261) (lf 3187075) (lf 102815948431523)) (node (lf 837769598262853778) (lf 1941613) (lf 138548935098396) (lf 837769598262853778))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10f41db83fc8b6f0a3413482b50dd6024c22445b183b60ad22d7c17f0eda004a2d5c1fd03f60baa180c5ab0ed2066c18083368b570c0c17f83368b4702c415082428b4307d41518593893e09122c3c26903a6077c2be45818762078a2bfc619080e18722bec29100aa02c412140b786be128c05b857b83f6092a05bc4a305d602dc0fe824a816f02dc175441d802215920a3c19b032e104c20e80130012051a14fc26f053d139e24384e6802b171400a45798b8e15e22bbc5a10aed15c62d585708adf16bc2b745658b76191a2a8c5bf0ac9151e2e185508a4f168c2a345198b4e149a189c5b50a310bbe2db82ee82d300c40b44039862600e216fc30d05bd0b7618682dc85bf0b0c16f42dd85860b72177c5b105dd004e00982ee80130024177401180220bba00ac675002915e633b80148aef175c00a45718c6200522b7c6530029159633780148aa319cc00a45478be20052293c60b00291466335801485d70bac00a42cd859a0052172c2e500290b3e16780148003146400045178a32145a290c57b0a41146e2c0852689b7160426d404d8afe0132281c51b0a0511ae2be846a89df161c27745438aa2150a292c5710add13ce2b8856486b3164c1ac446b8af211aa277c57708d50d662a38358809b13bc02644e189e60132000c4e10001132e1858524853f07d414f4317862e132a224c1f5042d054623d8150842707d410941538052054a047c027011d0c7e185831e85af0b0416b42df80560b7a16ec02b05b90c76185831c888f0c5c38a42db862a1c6a164c2c905b502660178098813700bc04d4169836205a20b3c03102cd05960188164888b0c5c22241638062058a196c2cd06590b6616482d888870c5c22143bd862e111a1cfc31708910b8616783bc85970c541cf403985960b82016c02d00711d660da87588ee710cc3b8c3af07a11c3e14c82bc89ef000438784f689b7136c00045158a361452289c5930a251b8603386e089eb11a41e141e38b2613d20eac1e303aa01523b7c17f04891db625082448ed711c426a476986060c140cd44fb88e2085222dc1f509420604122424985f20c0c22d40fd809a03f4277857f09f5090e124847104851d9e02180c88ecb0c8c19946f3842e085404986f28ec70a5c14a80548ec3079436f43f989ae135418b847107f208540ad84448ebf0aa415580548ebb117c1e1475b83ca015219fc323067d1d661fd81828eaf04ec0bf81968eab05fc094451d8086041c06843f78af614721aec46f059a12dc25a835d07ed1d4e0ed82b68a570dc425542e38a560b8a3a8c2270bd91d3e112866689f3086410b81b709f11d363a3870709551d2e25081488ddb095437644ad88ca11a425687498ab20f0a3a3c36b06651d1623183328e8712b438383328e8312a436a84548e7f055407646eb83be074c02a4505839e141402645598dd6156239ec40709511cee31083ed0d1513c6278804c8e731aec1e14737875e0f3a39ac2250c411aee35d8208817703ac05d473382b60852398c2fb05f212ea294c52905c51cbe249868b09261cb61aa83ed0bda08a4310472580e61c92395c3af08160f0a394c2750975028605081768e4f055410a472581ce02ea391c09504311c861e1846109511c7e12282430946039c05c452586320c6c171803d0a4a15fc275453f8b2614fa0a4c1f5051a091a0a2c145000e05221fbc30307ee0bba38ec10f03ca0af238dc0e500ce015238cc09300a916462c885930a111c5e0f381d900a91c5603381af00a91c4e219839308b91c461d783c28e1f160426d470d86361152385c4810951139e0f882550412139c25444cb87ea111c0dd81b504891326191833c88bb132c22e84c88e13123411647078b1214de2be85368e0b1194255429f853e015405882a1048d0a7e0be829e8e0710cc22745278a4e0b8a14fc29f04891c0615282a700a91bfe0bf824a8d67126424f86b285230a3c14846fd8726131a37dc1d100a91be615182168427056414f82128def096c12786228deb0a3410b46f382b20152314c25b04be18a2362c6c504111bc615582168ddf120420784a88ddb121c25545018316140425446eb8ae2162a374c15503ee0862373c29909a50a4614880548a7315642b885388dcb0564371c29504351b860d684f981c60152274c4e909f114062c585710a011b7e0eb80548daf15ac2aac5870aa903061328371018114d636b85348cdb109425a44ff8b0213fa323c66d0029155e2be85568b5b191c2d680148dbb1b342a446db886a10bc36cc04d05c613c42c0852681db085410c80ed0131153e2a8854e8daf161c2a546d58b0a15aa369c45109861b4636685688ac715f42b146cf8122085a366c5930b211b2e1c983a48d930cf4363c5970a8315f42a0451189d214422bac46b095615d42c985828d8b061428744f58aea11aa271c04d09c613d2361c371074905a609281688d831b04319821f0d791b0626a82990caa0fac35fc2250c1914ee11385d889cf13942c4418589ce14ea090c19f033604840c245858b0e161235ec3eb0c19157e2a984ed8b26157a26fc001009a136c2c084f089bb13b400084df09b91aee28686b98ae2156235bc5870a69142e00082e309ba15ec29444e589ca142a35ac48709511416277857f0a0908ee137823b033505460a8843507a10dbe18c836f074d) (q (ReplayFast.packedGroup 6 0x1c2c36182550be6039c30347df880e1f6e1f386828faf0fe43d5420384061c2a3d5c221045218123c3c619043e18ea0c1c00f030518b631687868e7f1fa42f540ef8f561cfc3ea83eb01de1f5a3d5c73f0faa1d6e1f587de8e87127c15184d280f70c8c1b9807b0e851cfe39f87d507da1c9a3a6c32d08e51aee20581370d761c4239fc44b01de1f541fcc3ed062b088431940ef853203bc018c02f0062086a077c2990e7e0fe418a875b0e9a1eec07782bc8e7f0a6402986e50e7e11c40fc84d5068202623adc3450eb6014c372873f0ed707e404c475b85320fe418a83a9073a1d6c387474d85321dac1fc83150e991dae028805303ae1f6a3a6c29907f21d34077c1e502e20154077821a8e9b0a641fc82bd0ed6015402f87ed08e21d343d547ed85320af43b582b707f20f84373844505d20bb41fa83fb05960d0c1a0838d042e086c25981f502da066413e47e3807e03223eac3ed0bb11e1e3f185ce8e9700bc01882188e7f056415482148e4f089c32a4707880e1e1c3f2418383ee1cfa0aac1f70e4d01ce03987d481cf07d4146826b042e08540ac81550fda076c0f280550afa039c3a581828dab101c1b584510daa129a103c36b0406081c25787070e8d023e07d836d011d1fbe24084070f6911361b58393090216242a68597094e0e8c2268784850b0a1433b4799880e1e2a364c32308f20e4c3cc843302961b223a2c4070fca156c2ab81850b121d122acc4070ab21f923f6c26b0f760ad23ccc43308ee1dc43cc85630116165c10b827f0e251fae15a81bd0f751fa611086408fcf0a6c21d84d28fcb101c38847e3843a174a047c08f07491f7620384810fb91f8623a87728f671ecc29947df844e198a3eec4a70fb311d43ec462d844e18b22b7c2270add1f5e110863e8c5b1f5c31647db822a0af23ecc4330b0613b43b84799872610cc3b885670ac6150c2cb879906791f5e11085d28fab039c04c44f58aae13d410447758fa61dd430447d3844a08a42e947d18f9e182410e86048f9f08943e6c21f0c591f2e30682250ca91f262f182290c2d1f1e03f80790bbd14ae240852a8f071264251841c85df06cc0db812883ff004c008800905de07fc3c147458e8a129a3e2c299056d1f0e21983d08f8307940eb876300aa1efe049821a8e93029c03a82088ddf1d2437747bd88820a6c26941a5834a06841e847bb8216040402a47b985320ae415b876b088d1ede203870a8ab3156438546dd898e1b741d246578cae13123dac64b0866195a3d9c6cd0f091ec6366864a813703bc04d438f872a0e3c36c47af880e1e6a3d6c2990e2e1164378c6e709ae11c407786f08f5711c424d849d042e0854165809909ae003c1eb816507d611123b5c0e101ca1daa3d2c10b02021d8c3d2474d8682085a2e2c42d0b8910c621b84310db11b7e191836b0e991b0e07b86c2811f1b7c2a5406b80d6023a39bc47508661cda3d4c4330f151e9e1b584ae8ed71dac10b47a58dd60ada29ac53507491b2610a821904fe022c364845c89d70134275803c8f3f12243cf47a386460cea3d0c4330c96117424486308f3f122c36c479d8916130a2ebc31b0bad1e6e09a87108f2f102c2284623892e0ddc25b45c38b86188a36fc6b70665181e3cb86df0c0d1e5e3cb83550c911e6623187848dbf0fb432446978f321a5c3b181010dbe0ada3ccc10b03ca0afa29cc3c10a720cc23cbc2290ba11e5624984728c8b09543224793836e1e460dc84d28edf07ec3b7478f83fa02cc123478d8f1a187a37ac1f50de91c6638c878d87da1a2238cc2290c3d10163b18215042e058438c40dd880a037221fc43f09a51e2e38587898daa11423bec77d081e1e1e35c858b09511e1623b839309851df620786348db710340e2874081eb02ac07a80be8d331154228831b06321b6a34bc76305710c96057832481bb0ec431a40d381a603741d241f383e60c9c27743998a52148436c839905b91a3e14c8216858b0b141608330825b0ecc096440988021df4204851a883b1a640098009002215e220dc68f08390e9e24b84950bba00241d340158836108c34b80130012004400a45c582960f42096c12d07850e9e2ee8495092e171207cc0f9074d19ae22a866b063613c2229c30b0622114a3c1c2cd059e11ca3c0c31906d20e8a27ec4db09f90c96192836507220d6206bc0d501ae131a3bfc2c5058e078a335c45508a20c643354287891a0a1c21b84c48efb10041e282d30a35146630885188ef7181411085ca8ef311ac2cb477787fe12ca3bac2270b9514660048013002214623b6c2750be11c6e21984750985100620083b107851b4e192836506651b4621986d28caf1b44228441d801210722f8c2bf05720a5c37545318cae17c2000c0010a611c5624682810ca518d609983c280df01bc04c45718c6a004c00480110ae11bf636b84508cef12343294675891a192a339c36d066919be0d784448cd710c428d465388ee1bf2325c47508661312323c2230bd5107e13a841f097518c61c883970db1137e34782750b8e137a305c327066517c60098011001215ba2e1c64b0b8e170a2ebc3190db1171e25b84bb092a125c21480088b8b004c00885768b8712dc25d8495092e10a400980110b59137e25b84bb092a125c214841d802610720bcc17909bd16fe02781e88b7709bc0218196887b) (ReplayFast.packedGroup 6 0x12441dd8039010208940b3c15702530acc252817f025204ac06185a10fa104a613f817f03f6065c09482ef037e059c2d0806e838703a40d7c5a10f9d064e0cb8129035607aa0abc147024a055c3e8415f8a1a139435c85890e41051e1ef826f02fe00340a381fb0772057c0948193000e07340ca8039024a055c30681af044a197a0a3c12507be051c01981fb02be055c3918774828f05fc0ca826f0336003400381cd03f60ee40af8157028e16841ec8317053e06ec10a4125824a00340bf826f0b0e0afa0dec21f0c650496137800d000e07340bf858702ae06540a38039005a04940fd857f0102043408487bb051e06f43b78491085a11fc17882af0f92070c31082b581ce172a0e1c1970256066c1ff82290b3e17942f685df0baa0dac36a84a70b0616243668557080204640e1845f09850abe11e861c835f09bc006817f032a02040cd858707ba0abc0bf85a10256048c0cd82b5037e07ec18081af07b20f7c01987230fa50c062d084070942116c1fe827f085a1d3c22884810ad6195c2aa875c856b0894331415d82fe0654137819b001a001c0e6801309220c240ae42af82fe00340ca826f0336161c3e7418f843e187a040c26f001a001c0e6817f032a02042c9818f0eae065c30f811f055e102410f8640855f003400381cd0102164c1378195031e1d5c15a424b8afa1e6a0c7c00704de00340e6817f032a02042c981fb0b0e0abc30f81cb0162090c12586e1031e0bee18180cc810309bc006817f032a06740cd813b0b0e020415ac61f055f0894332429f8942127c1de41af835e0ef211ec2290bd102061378499096901ae040807709ee01aa0cac00d000e07341378049032a12420abc1570731072e006875703ba1bea08cc19b032e0ffc09583c281d31d3c240864b0f6a16540e585550fca197a061c6190c3e1874310861b09b61822016c34d005901ce10f85ce80df186430e86210fde186a016c34b005900e609e8119033900b61a7826f001a001c0e6802d09221dbc0fd834302fe090c039846f016200e410b862c80731bac18080c3056900b6137819502fe01bc0ce811f005a003437082fb01d206b42c3834303f60cdc0078039055d01be016800d032a1b8417d80e903aa06b402a81dd047a05fc00381cd04de046403785a107de07ec1dc815f053d0bee0bf800d000e073413780cd09fa0e140094119882e109a037c17f001a00b42c3862c805b06540fd817f001a001c0e6826f0b5600b40cd8197028e0f1c08f812307de0cac009838505fe046417d8051009e01a43dd806f053e0cde151862c80df07ec237849f066e0abc1a1806f043104661488701053e08f406680e302310a7e2398317053d0cae25083f508e60a7e1ec832b006506560bf800d000e073413781fb0092010c00982910e020eec27e84a101d20a7c15782ef037606541fe45ab82fe003400381cd04de07ec09d87570b76012400983bb09fa0bbc07480548b2710a420c8012828f066c2108146884f109c00944db84be15620aec1ad0b0e0aba092c11f024a05742dd84da894712d418184b6839b09bc05a84a30b561bfa0e1c1cd0386137a2bfc2930b2515f621986fc8af7103c09985008a93131c0d484c28a5b0fa431944fd894215ea270c2d9004912ae1bc84b6873307ec1dc813b0ea90cc61378246863f0b0c1cc404d86d6120425585830d9a1e1429f832308ee0e4c19d85890a6e0cc42c6854f0ca606a426480db0622009c1d283a300b6138429082df05e601342968433063d114e229869887330c3c1cc4431862210c2185c30b0bad0e3e187838e89f311d436844df861e18c226dc26b0af912460fd85ae887b1d2c27c432589220c9220ac25f0c89005620a80148613126c21e418f89421e0a0c6c12502c902e60c0824a8047106425a400580820014011801d031e06340c8824700d20c2406280b888130a340fa821486af0a3413682b88673125420a84b4864f0f2c1f7420389be189a0a4c40b05aa1b5c38140ed851a12640a440398e9603b2019c0330071052613681f5029201cc10b418384ee0e2425d40e78fae039c08d822903060f7c30d41838452060c1f28618830710cc11481830d9a0d341a386130c2a1b243c281f503e712343034183877e08a404e8775089614cc2a9858305aa180c0c1861f0afe080c3f241838c22169c13a876d0f4a0d341a385ef0c26185403c836d0ec9046e114860c81cf1f5c04e83ed0cf616d439380e70d120f9c1f086830d0a081c2f980f7023601e433e83430cfe060c1c981f30a92154c1d2836305aa189413a8729096e171c2148419092e004418942d5826e1caa0f9c3e10d0a10cc23a83e70d0613b436687710e26052c13f81f2823719ec2da82070be60f9c34183e10d0a0ebc21984750cd216cc33c83a1013a0cbc03e835706720db408d815303e618940a5813708161dc42af83c2840f09dc34b41f387ce1a0c1f08685075e08540f681f50c0e054c3128251026e102c39c415384ea1d4a08dc3af08ea09fc1468607091a19d42ca85990d6e15540f984f3066a1b4c39b82d505ba147c26d812f0811039e1f083ed01ce19fc1a1867d00fa19a42d9816b04161a143ed843306d6120420387dd0e8a1b540d0811b0272081c0a9832709f9039e24083930fbe039c3c2843307c21a12073c5b50cf616542cd85850a9e))) (q (ReplayFast.packedGroup 6 0xa0405380f30db913de1aa865489c30d54306439989320e620d8c1f5048a08540c6c1b10319136e07f80c8828b0de40a244c5801602cc3b3805487870db403f8764867f009c015833f0b79021e04383c28953097c30f4491809a1a2223ec3930cee1b1c264447987c210f222fc67f077a17ca22dc6a30bf20ef61c983bc888718540268612887b0d5432a83550d7d0eee05183ba8843020c04285788787020c0428564877b0c8c04743bb820e0752047c07f011d0e161c18146866f09d43364161853200c421041478012004c1dd414587120022052c06f02c21b8a037c10f02060152030c06f014a01841a48355070902960a38061088611ba030c45b06920ef422d80a507be0cdc1a98299028a1ef437384d507ae102410d802f013e028c04983c3057a0154165829f00c20d6c1b080cb04f90516238849d087a085402783d70596135a052c45b077a0d3c1ed83e107be0d4c19b84930f7a0a6437384d507ae086c10a802f0122027c05280a3012607dc15782bd00aa0b2c0a2806105ce1384175445b828e0f7c2ec43bd828e0ef41a48443868e17621dec14708860d5434584770cfd0eee0088576873309c425a424b8bde0ef4301406f877601bc125834901dd092e1f083ed070907ae3a5824b03d501be22d806e822f014408b406f88be01bc112839888df178423c85e688bf0d243ba445b87be1f2a21ec74b0496085410b816101260152213c78909510eee21e83bb0692051c1f0842687770f841dd44438bda11dc2f0443d8eea0d2421e866708ee196a21ec77506921cd423b8615044a196a1ddc3bb08ea11dc35244278bda11d42f3442189260f0a20bc6a104aa193220ac24f0b59104e0ac8054880b00240a143fd83ea1be21e3c01306250f0e3dc86e6828f02740a383c304520f1a1f7c29909aa0d0410b821b03ee1e4c0b243c78e7603bc306834700dd0f0e1ef83e102350ef61bc84190a310eee35784790d510ee61148612873f1ddc1e143998cb611e433043858d0a0d7623c867e866f18cc23e867e80df186c23c8614800f01bc003432b80de1d8218bc06f0b250c2603787c0840f01bc10341ff80de07fa180c06f0f590bee03787ba85e301bc2f842ef80de1012157c06f0ed900260378008802301bc008429f80de1baa009c06f00250a4603785b6851f01bc3b1428380de1b82125c06f0ebd0836037870083d701bc37941d580de10f20e6c06f06b9072e0378716838701bc148405580de01520d7c049032e1da401080d0833b181c20a824f0cc9066e1288606828f11d40cd84770d4a0d1435582290c36039c0a3419b845211dc0cd834507c218520cdc3e10452185c07383dd0c3906561f083df0c19064e22f840b0c69057624c84b882af07d410c414787d61ab2094c55505a9049613684b4824709b4204828d02e20ada07cc31b01f101be03783ed0cf501be037861081d3011406740c3881a12a2044c14f0ee50206231871a80df08a42ee83550cf5019e14c84d6807310cc01c802d0c4900e60e38624805b102c37e82d4800f055c040826f02fe048c2d0800d032a04942d180e905d2110c094815d000e073401c81cb018600340bf826f000e065409185a10b46072c09280e902ba00b41748443025201bc13f876f08da07ec007812b033a064c181806701a2022404f8448818706fc25280c3044a051a0b3c57d0e21051e32f86610cce051c331415d84de00340bf8195024a048c2d180e900de09fc0fd8197023e0852074c1d50842066a037c26f032a05fc09185a30396168409282e90102003400381cd0072110c09484a504de01bc06180e907fe066c0df82250cbe198433387ef0cc501be137812b032e01bc11282ee81d31294061822501d104a6146815c81d31984074866282470494174808104de003400381cd02fe065401c81fb0246161c2bf87570336065c1ff84210256110c0ae827f025218fc157863a8253087c094415d82fe09bc0ca800d0b0e065c08f87ea8253188430c861b0c0a18742408475075e10cc388855309da1b341e8820d0989048e092808104de003400381cd02fe065401c87cf02ba048c37087d10276072c0ce80b105f5048e0bf87570336065c3048421024604a20aec7cf024a0204252826f001a001c0e6817f032a00e43b78243093e02c40e586090c0a1884141806f0336065c210812b018501be0df81d500dd051e203824a824b09bc0068007039a05fc0ca801309220eec27e84a1016204940cd83fd0b0e07540d68167028e06bc1cf4147824a05fc137800d000e073400984fd0162051c0ae416782fe09bc0068007039a004c27e80b1032a04940cd81d50b0e072c1dd8491010200e40b38608824b09bc0ca817f001a001c0e6801309fa02c40e5849104fe020401c81fb03d60a3c0e186190c12161c2bf8125032e188430d812b053d070e137819502fe003400381cd03d600e40e182ef84de04ac0cb8587026a197a0e1c28f03d60ffc137800d000e0734248827f010205fc0ca803905de055c0e1866085df0a3c0068007039a004c137819502fe13f405881cb092209fc040803903f615fc092828d0f0e087c157c63d0c860a7e3f284810f62154a147c1eb001a001c0e68013082609bc0ca817f09fa02c40e584910cc61874146821f0c7d07ae0068007039a004c209826f032a05fc27e80b10396) (q (ReplayFast.packedGroup 6 0x29217dc00306550bc60018308840f000c10342ef80060c02175c00305f50b9600182f085b7000c17742af80060aba14fc003053d0b3e00182ce859b000c175429180060b3205bc003016d0a3e00182e484af000c148424180060a3a106c003041908ee00184468397000c0e541c380060b6a0d7c0030385015600180548157095c05540c586d21a7a002c00304de0be418180450162031414f81af033e08ec0be8241047e001402a44778a5a18fa06bc39701ae0e92237c2b30add117e21d829b09ad0f2e1e5845e888b0f2c33741b5879606d2077c73301dd06c61e581b088830f2c23740a5814a03ba1f7c3cb07dd06560ca80ee831b0f2c0c642ef85de03ba1ebc3d701dd10e622080ee82b7056c07743e187c203ba1efc3df01dd05a61e5816882cb0f2c0b243dd879611121ecc3d901dd0f6e21c80ee87ab0f5407743b7876e03ba05dc3dd01dd00361ed80ee8007003423b8003045202ea23bc3550b6902ee2d383ed0b6901c603880ba882b09b40bc82b903ca070a077c0ef0d560d4c20a40c3890e030a20ac5e70452105222dc4ad02be0822011c275004503be22d80ee88bf102437a828d03ea0a44134818d0122042438f4415882a186a22dc3550d09077e15f82b903be070a224c1310d8910561f6868481df179c20a86ad01ce08a407786ae887f126413684b6887b061c115827104f510561f4868483b309ac209810b05f6070c0ec441385720afc0f381c2803b007403440c384b2030a0ecc1d9056d0e1629b838481df03bc30d43bb8b0a155409983ba81770d8405d441180c207c424681e284cf0dc4133422f85321b3a0bcc2bf056e043c0e140ab891a08bc38480ab015a05e2207c34f07fb0fa433e43fb892612da1fbc49b087d0bde208818b05ee0f12040c4770a7e1b340404095812a0ff21f9c5910f090f4e32a83e90cc50f460778774870b15343654267881a099c257437787ee14ba144c377096d0366144822f01b2131a1bbc37707090f1e10987508433101c383815f0431005e1a98493002d0b9e17382ed0855068e261845d03461e7a1dec1f5048d0eee207872081c3038404c4369880e1a6a04fc6250852027a116c369045907be0f781f10c5506d61fd81b50889049e093800f0e990c3e249849f0ca102e6187830d0f461a42005c4a10171000e00580030aed0e7e09b840f0ddd0d961a98061002d084e0308212866b177c196c34d0bb100ae015802907a5001617380048503071414040ff88f603fa002c04f00090c7e015831e862f09bc26240e984de03a2125c3030495022623a808883ab09e40ea411784de045a092c499024900be017809700a90bfe0f8860685c3004400483c6813f189418b809e85b310a42b842c185820b1c1e04117822e12840084213844e084a164c2b30fa10b0e0e38796855b0b0c16383ce854310cc3cc421382da0d4c1094283881a1ea20b6c2b302d90a06099840b02cd084e15984bd042509263b48305049206d4090427b896e12642e14213802e084c13d865c834f069c1e8427b8ba6039c3ad87748467179c1f085ca8427089c109422d85a60cd20a3c38906f2051a10cc4650411084e00b816c83ab0e240b9c429097105b63ea8774802f13dc10e801681d302d41bc80e882bb10cc0164017802e055e1aa8632823b01dc305411783fa02cc05c801081ff053c3b840e9810a03a2067c7cd0c11027e20c801100120c4a040c0810679023e00482c88073036c19e40318162136a00bc01706aa1a2a00bc017004b0d54340401786aa10f400b809f0dd219541a783550692009404280830625005e1aa80170ca9009622f867c802f0d5423c8685002e0d3c1aa843d00da19f41c9808b06aa13242a085970e2a181c0fa83e707d61a0c3648686803f0fac343401786aa19541a78349087a11e400b81f9042e09fc00f80250d3a1a9401c85fa804b007c0fc821704fe0d3c1aa834907ce0fac018806d0cfa0e4c364808f0bf9007e0fc821902b2002c2b58173014d005e21e86e9069e0d2423c8017004a00d400f869d0d4a0ef42fd40258aa215941de8526803f005c21e80a7003e009410b81ed0c0e12341a7835506920f9c01883af00da1c542ca84ef064619f2036c34906aa19fa012c0e3022e0ab200fc43d014e005c374834f069211e40fa81570e96085c0ea827f0506017c00f80250aa2159429380398726023a012c34f06aa0d240b6802507ce0fac16c803105ce0ba417f832d05c211cc24c8233033e105401c84910d3d00c622d869a803f007c12e8526803f09341a7835502da00941f382d905fa0bfc0cf815d0c51005e21e86e9069e0d2423c82130c0e123414082a1003e170433886950d3a1a942a381f1064611f41c98715002e13f42ce859506d20d9428a84ef045e08b41f9811d00da142a00fc43d0dd20d5400f80350625007e21e86e904260a84303841306aa0d2405380f3077603fc0f6847100620ab410781ad07ce0fac0bb868306260ebc0958281091a04fc00f841507261c5436e859d0b2a0d8c28a8555045e02a4067839f04f5105635180390d4d0a8620a86f7000600d42be81d1027e05640bb4213882607d4109844905421d2c02a456b882615aa2bec035010a104c053856b81fe0152209c037020e029a018c0310826086a047c36d01f61b74231808e89fb193c2a38035091a) (ReplayFast.packedGroup 6 0xb320b6c16d0ba603b413a82770ba2081c2e487c700410d660e28796867b090415b433b861a1762194c0730b950b8e29a83c2859b0ebc3bc871a851f19f41b5868885070714141428b849a09dc13a826d0be6081c30381f1026208a42ec806d069e05c433e41a7851e0b341c54039872a00e20b4c3930d9a14fc3c281a908ba11942318169067502061c986cd09da10cc1d7871301021c6c0d481a701b6123417185170515016e2a4805b080905361da814d0f850abe1578206862f0dac25342f787da1eaa0c1c1830d1d079e26b81e709a509a6134820685e30ffc20582df8732081a152c2a504890a9e10587aa83af0a9c037829b03ae0ada16cc275040d0b5e1f685f285870364143805d08660f82153c2b9057e0a7417d4193803e05840c985ec83530e443ce41a78352069a14bc1c90e1909661a7867d06aa177c1f683b8846f0ff434f420f84520d2c2ef41cd88da0edc25a84a30855000e0e6800281d70d8407582ca80bb1144227805d0959056e22f81130049052e0a5877102b5053e0a787af0abe1f82103c2070c0608a4107422f890610bc21341a3887e049418181a2841f17341aa8624840f0fb4312401b84b21edc2c1858f0b12140c2ab801a83d70a6437384d703cf127416541778fb21eda0bac39d057905c61e1807f0d89021e04385f482ab102c38886d7058504ee1f6867e825b133c360412b8bee180402685fe823f0a5c3df402183e2079a00fc3ed003e0084048c34f0cf9007e0ba801e80430d241f680210fb5020e131804c80430fb433f8323003e0f840b583af0042020c189811f02760554204862507d60a6439d864908261a1a041c3e1075e0c8c1f681f9012208bc37a81710d16192404184110be60d2c29983c280430f841f6835d0cfe007c010813f02e2189404982fb07d61a1c16a812b0ab6081c0c285f307860d2a095c3ed0c4a1a2413183e1075e007c09582d50ab2154c34584ed053211ec15b812d04f905c6372806f014d02860f88414803f01b41a583ed003e05c405083e1069e0f9c1f6868b0cfa1b243414171814207ac14c871c82df0d6c16540a182de05c40bb80a1041e0af20b8c17105e1079e12886ba82df079c0b782f083cf028401b844683c7127c13780830f1e083415282a7020e0c5a0efc2550bd50236194808d067903f602d80fd074905a6366816905be1e1428f8489084905a625f81e302d20fc416f8521079107360eb806e80b7016c1d241698d9a14fc1c98467067611841e6878480b7016c1d1411182220af2031c26903be12640ed812302a606bc02f8063032e05dc0e6823702d20f54239419384521cea096c7430b8a102206ec5250d720f1416b845481570dd41bd841a80371b3428982590902102c09981c50db61df42bd819301ba04b417b83c50f1611a42338059050e006c06c8431092202ac056836709820d62056c0ad015e12c20d1c42b05da0e320a0c0e30281044e082811300a9060e10d81f702c9050e177870e828306cc02a413d84d2077c15b8113035d023e20c82d8802f0f9c1d683a90e5e084c00b83e50c1a068c1f181430e52023c0a0813d0e5e125c24a847f001a08a418986870bb20044219834903060dec33f85f30f660f0a0d1c495092e023c0f3872f0426068c00bc0170c11068e1f2800d07c61cbc24c86070286023c095847f0306183411481f10c4a17cc34385d904a201fc2198349069608241f9867e802f1cbc10980610452005c2e940b98172068a055c0b9015512c605c850a81fb02e407e44ad81721412250c0b90f41124605c84ea88fb02e4335444981721b62212c0b90a350b8e05c82e2884702e42714405817213c21e4c0b90a510bf608f816485a3044c1204143811e125c24a84230012004c21283e70285023e24b8495011e108c008801300120f94189408f875a0b4424b849508da0f2425d83e505fa023a168c3e7075a0ea423684b107ca0f2416883e70932181c39782130926195430682770be6101411485d8880b07c403f824d06ca101413a84490c491016339834a879f014c2df43ad87ce0f941a783ab823617621d4c3b907520f9433e43a987ca0e861a785d883cf004c20241038206079a06cc48d01b10e7e131839e822b0e8408a438d87420e321c5c3a107150b2e1d082ca804b0eb4012411382260092082c10500490dd61ba8024873b0eac0124111822200921cdc3a900490e061ce802486ff0e6c0124321864200921bec37f00490dee1be802486a70e04012435186f600921a5c35300490d161a2802486230d2c012410d821a0092186c351004902e605c83df0cf102e61e783110d260ebc030830d0ace150c1a4834f01721a321e7c5db0452183c1f6867886230c442ed822907ce183a188c3550cf10c361868311079d0cae134832a86ef04d42ac41d183ba074402a40a180de056405086e485e7059410a42d785e60b5c1bb831c85b702c402a410f821e0b6a23dc109057911e612a86b4820711e408181ca88f3079c15b829500dd05e61368178888f090415e41e785720afc0f38240882710442a982d4804b00942098680882b094c104412982521582209c5e304520fb430b43cb84ca14aa1b4c2290c390cae0ef817902060a7a001c00308290c2600183ca83bf000c0ef41d980060762180c003082505e6001817880df000c03740a58006)))) (q (q (ReplayFast.packedGroup 6 0x2ec0de404b869601c4219815b075e072c12c821301fe1224246848b0c0e0bc406d839906c6035409a8139025e02042b084ed0d6e15542b482c107821c0c22882d30636109428381cf00960474258408182b601c41098259039603fc24686070912122c17880db07320d8c06a813508c60d2404081b30c29020623a8433055a0ebc01580d5025e04e41c9853905a612c408e85330a7e023404040d588660ebc23a871102ce154c2ad855709da1b342a7856d00560ab40d2870306160c6c18c8397094203541d240db886611d416a8129005a05242a980290382072418c853f09da1b3439b82ad063e109418584a10a3e036c26482dc81ff10cc1d78475042607642ca85990b2e1adc2aa84f305aa03fc19183c308d6024c0f882790c0e09ec17883630e22080419940ff8692196c05d863901fe04ec30a41d988661e1403641cb80e20d2c0ad8199080e096424083170b1a153c2c485370b061b3429f836b06920184109809d00da0cfc06b83930786152407e416987260d642b4857302d2153c3c0419986aa1a220c1c355064d056e1aa802f0d0e056c1aa81830d060d941a5807106aa003403681e1038a005c0b58393043e18cc14582cd096a181c1ff848d09f1060e0ad825906ca0d2c1aa80710d1206341318182831b0134036418386aa1a2412a82650c0e024c0848257037905d61aa868282b70d54341835507ce18320a3c3550cf9050e1a78613027b0fb433e412d83b60b6415f40df81be0172095c2730125043e017838480e31cb4345402580e20092086c26506e601fc22d4103821a024a079c48f0b0102ee16c82af00de0a540e982b68127024c2e482d7045217ba049c3550be501f60ed813c80cf095c0fa810e805f02ec2258103012600bc096830d00fa019c2f6407d8176112c08183d3025a0d3411b830d06d60d1c252802f028601f40ad860701e609940a340f383b217dc09582e7049a03cc180415b84aa051e11483eb0885050e225810307a60d3411b830d068e02ec25280930bc201340ef82650c0e07642e4412d812617641f5811a824303b42f540bb8176024c11485eb01da01ca081c02f078e024e1f183eb07d2051c1a5809302060fa431983e9003e1832081c093005e112c1e9821307d61882049c44b0242084c1e981030c0e0fa4319828d0dea024c0e580a30579048601783a28207103c0f883e9005e112c34586830c66084c09a834907a619fc0818121049a09dc0b885f282431a2c3448255009900be1f583e9005e1f2a088c24f03e20184243836b0ae9038607685ce80bf089c2f5402f80be124c15984bd08960384088802f07d21a22088c05f093a126c18682e10c660c8414c82ef02ea0442070c3eb07d2051a02fc12108b2017c05dc3e90d79017e1f4816b028602ec070863300be088c2ec405f824204b402f40e18532017c07040bb82420f6c05d83ef0c65050e3f38113028606f20a3c21f0c1904861f486bd07d21b9c0de411182b613341cd82bc81770d241538120812f08a42f24067844200ba02fc1470222014c21d834903cd00be1e984a50a5a0fac1d1802f03d6038421d806f028500be05d8299005e1a3c10d818308e21e42017c09703961c3c3e280670876115c01782eb00be0632033c34100cd063614c83ef08e2127c10a827d031a0bf40cc40e1853207ac05d843b001e060c070814283070a640c1400f801e07e417943a387d21a2a0f5c2990de207aa1c2c1ed0c39081e0098206858b1dfc29982c485cf0e143b242078022002423785768047125401141e183c2081a0b0c161040d061e0c382e68347061c0d141cd830e0732047c08f040d078e0f1820682e705cc103413d827a081a031c063040d0e760c383ce86570cac10341d183a2081a011c023040d0e6621e820686130c241034005800a081a198c331040d002e005820683ab075410340e981d2081a1c8c1870c51045e08b8206800f001c10341198232081a0a9c153040d0b96172820686f716c4103429f853e081a1bac769040d095e12b820686d31d5c1034367830e1d621b0c51d040d0d7639482068087010c10340418082081a0e9c1d3040d06060c08206866f106410341918322081a182c18708550116022820682ff05fc103427984f2081a0edc1db040d07a60c381e88333066410340498092081a171c429040d067e0cf820684fb061c13e427184e2081a09fc13f040d07760ee820684e709cc103426f84de081a166c28d036106ee0dd83dc857709d42f44289892e12aa142c3c300d909d61aa868684930da40f6c3ed0d0d078600b8336825304a43f041b38d52084c001865a82fb05f4103417986da0e4c1714003800605e20cbc197040d051e03782bc8113051c04485e8828f03b42e783eb0243087c2e54089802e17940448207092617b43ea85cb050206e2044c499074e125421481e10bd202242e581db0e520e9c21482750932125419d8147060a1da4090805100a606cc08a82ba83c310a413a81e10492107a044c5d90676124c2f684990ba2005c2f280ed0b9e0d1c2f082850b3213cc04483de81db03b40dcc3df0bb1058613a8023051103b607683e90bb103b607681610bc905b60dc816482c30f942ec40ed8bd21f542e583bf064e0d1c1a685df02da03b411285d281db178419184410676058407685ed0ba20e4c364848d03da) (q (ReplayFast.packedGroup 6 0x155c21787070432140c2b68485031604ec22a4033819a017c0e58033019a02cc04b817500a6089c070800500c203ec22583ed069e0f841a4804500da0db403f8285064616cc31986690a6614f429b80710a2213a42a68607014202fc1b781f101e604e409780ac816b0d3c0224053806602d402981c90e5e03ba029c033039202cc22581130e5e045425b834902de014c07883dd0301044e0e4833702231cbc25a40ef894612d425b8337010a077205ac3e1019901c6397827103ea04740e680708163034c1ca84c88067072c1138033033217aa019c0cd00be072c04b80cd016600cc1f683a08067001420380450f4e162429b8033078601b40894033808a00cc303811300da0c8c08883af07c100ce225821d0226051c06d8157023a07d405a8033016203ba0ffc3ed0c650416171810483cb001c25a86230209067e0e484b5049612da0bec4a3096a067c25b40b5823a02d2067c02f0d6103360668227039502d605a8246819b033c27085ca811b08543b5821a804b06f40468025019905ce25a84a307ea0c12094c02303fd045e25181fe816707940948173005e080409380b303b20f840be82bd022e1112100c3f9040105ce0f2812902e60bec10180b303bd080e0ac83f903c908061a587d483fb07dc10b41fb86aa172a0fcc2bb021b04d4203810c83db05340c041e5834e070e186860c834f08a40ac4191812619020bfc0930b9d05d610e81ca82b30d2c19d41298252072a089c3ed0a75041619b8518819f08940e540b3824e007c082811302b21b9410a84fb03f2076406780988163051c06d81f5023a01c405882ca812704ac0f2401d8086023404980b501660e2c1ba801d02fe069a09fc12b016f042415f82b902d20a7a055c1c3056d02960a2818080c70b640318191027e02da04bc0ab012d026e16c809a812f18640ba80968147028c05241eb853e0afa0e8c1bd03a1074e17282d103a507a6084808d014e024c042872483cf042c15f41e585ca0404085829f0679074e15b82b903a6044a0f1c1e502cd067e0c380c88163051c05882468083049c0c0401d80820c0c17c801d033d077e09382bc82c7058c0c0416782d2059c02a41dd840e14c20ecc127031d075e08482be83ab06b40d184ba83a306b425d41cf83ea09b412341b5887e072a0a8c42d0866036c08e818080e3047403881b50489037e21985830b1613b4366852502a21c6c06f864a839b03ac123407181b6047403841b7836e12da0e5c1cb0caa0d543ba4183805e060a0e5c3ed0ca906ee10b8341031d04560cb81bb031d02f605e8114819302f41c640938192024a066c0cd0125032e0658092839309e404941bd86a6024a080c1010125010e0218092818f031c049410b8216024a083c107012504260848092836f0e1c04941b384d6024a0d6c27701250126024809283470e2404940b5816a024a058c0b1012502ce0598092833b12f4158407189b201c20cbc4d100e1063e26a80708303134c038417d89ae01c20b9c38100e105a614e807082cf0a6c0384163855201c20adc2ab00e1053621c8070828b0a4c0384127853201c208ec2a300e1045e24d807081b7127c038405b81ae016a035c403045d009e013806a812b007c184408188ea0532034c203008900ce04a803280bf00bc0f64045823a196201bc21300e20acc1e882b306aa0f9c3e5400b805e1a1a003c38302e50016040800500160974049825f049e096c126830f096a0cdc171820706f20fea002c00b049e096c12686070932001419b84b4800b020412d824f04ba024c005860703c600140038037028a0b3c1488794806f002c12683fa80170974049825f04b60934159819d00be002c0ad8037000a084c01986b3041a049c16d8330806f001c2108043006e0d8408381dd019201a405a82f90839002e159825b04ba024c0ce800704be0ba417681170af201140c0824d00be001400580b101b6056e11284a880bf097c02f414784de024a09dc019099504a61a582b30069049e0be82a4823b089c06ac1470bbd0346030848703e21dfa067c37f00e102ae1f686828137075c038408d81a2024a042c3790125013e1a880aa808f11c4259403f805e17a201ac21307a201c2002c1fd03f600141aa83128063140c2a24005810a03540198031000a07f40fd81f508e2134c1b3803f048609ac042803309aa1f4401a80a70692026a01fc03f006611c404280d50062135411a80b1016a01541fb8009008e0344027837c807f11c4019808501aa00c426a834b007e013e1a480ea807f11c4027808501aa00cc018834b007e1354065834902dd00c6106823104721f8a002c34f000a023419b82de800b09bc022808500620354064823f01b607d4068835f023a0d2c1c58005019d047602280db059103a60c7864081b7074409f819681ab042427b81f5043a055a046c47101d207540044081842601c2019c033009700bc13a40338396012c1aa807104b2056c1a583bf065e00bc030836506920f8401981950cfe19a40408169085a023424c826d03460734144810907b20ae40db828d02c607ec093408d80e209640ad80610396012c1a5835506ca0d2433f81950cd202040b4842d026a00cc1f083bf005e181c246825103e205c4049810904ee0ae415f81cd04fe06b41ce83d90ca607a4158859d00ca084428887488103) (ReplayFast.packedGroup 6 0x8242c582f500b200642d980dd063a01dc000401b800a000c0158481012e129401281c5026600e42058061073e098c07382c707620ecc385857b0db60eec3c5858f05ea01642a58595086e140c2d985d909be062400d834f02f60a3c27f805a805700ac0d3802480570114001800500560d3c01880e70bd500c6002800301ce0382015c0050006011401c86890cfa18cc01580030426072c01c86690b66001401281c5012e0574051806d00620d5c303403180060e4c10981cb000a00940e2809702ba028c0308133081608ac2468251007606b415c82bf04fe090403286530062165c03a8046808b087c012c02500720114306405781ce1f52022c097000a000c1318481026e1c1c1f04025804a0c440128003069e00e4002802b81ce1762012c03900ae00ac34480030426072c01c8005012e0094306867d0c660f8403f81230089015e015822102b100960018213039600142258103037a06b40e8843f096e12540128304805700e4015860c804b1cc4012404789ca13d201dc07f00c207c405085090a1a144c36683250a4a0364143847c80730c3401c8005012e000c14083de8073001400183ed01ce07ea01ac0e7000500961838024806306b408480a703d2022c01d84c90062062a015c3e1012e04dc0308003000a102c0a48433075e1c440ae831b0632154c0e0853f09da1b3439b802b055a06a4250803505ba0e4c3c280b908c600e201ac51f0a4610942118489072e1c6a016c2bf056e042c0d74007843e11da002c10f0096017a001c02d000e000c00280b3012e00d4114807904ca03dc1b8810f080e12bc2c784e9044202fc0548047024e01bc02b860701b609a41de405786e2099420384af0b1e01e407b84e9018202fc2c1806101a203d4057805680df16941f685b280af0dc420384af0b1614942c184ed056606541d78453034a015c256404785ee18ca01ac003000a008609580210572040414f82b6804304ac0b4829f004100b60168097000e000c0028035007e011c0868334808f024c0394035812e001c01a804b021a0962016c02d008e0cd40a18047808e01563ea85ca808f000c00280470656181a023c007016601fc13284870dbe01b2016c003000a04ac05b802103b6172a003c02d000e0d34344400780060014397834f02c21cbc16c8623000e011c11481e4808f0b64397819302a60514094402d805a0664019c7190bd500b60168003000a00cc02a8003000a0b643978047011e0242023c0b30006001416c872f005e04441718337008e12da02ac05500de0b64397808f824e0b940ec81ed015501be1f0877a80ab0b64037819300a9011e02380c880ab0b6402a806f8e5e00bc0888337020a011c25b405585b21cbc0ed810f08960adc0888145066e12dc08b804786b60452016c005000600b405d821f02ad00b6001800505b21cbc04d8355022200b408284b706b6065c0c7814d02d201bc0f5403d810a106a019c003000a00cc01e8191027e191a01ec72f0006001409584b5096e0214049821f011d00d6001813f000900ce0028003006a04ac019861e806b1cbc095819f0067076c010400b8c26007c31b4003812e0154005802f000600cc11485eb03f20cd2019c02f012e02741a783550cfa07e4344400380aa00cc3978005005e002c02a80030166025c1a78355069205f4136860703e2087c01a8637024e01040ec83d7023e0854165816f030e011a01ac261026e05c433f400b8006015400582290371002e0528055012e04dc00280b3069e0d5401a86070336002c20581c50d12121c273877d0a021d0416383b300320c6c18c85b30cfa00f403b84dc814b015400280b30e5e00bc0d684b702e601040cb818102d205bc1a48091845201ca038c34d0c190156001819480430adc15f810b02cd000e00180050166025c010805500e2017c16a85570b1208a413385ea80e3017c20582d50aae162411485eb08f200d4303405f805e08f202ac021000600ce10f822901c1008604b8003000a02cc01085cb021e102c16a85570b1200cc30f826304ce11e439e86070f5611fc0a28053836606c2019c0970042043c002802f0006172c397803302e606b41368052806701043d54021812e01840018005016600cc02a810f05aa154c2ab84ed0b12099c2f580790042181c39f840902a2052a02ac3ed021e102c16a85570b1200d430384790d1100d606d8145036602940c782b9056e039411d40338006001404b83ed006600bc1c2803501da048c029c079008b00843034035862a1762019c0050e5e06b40178173030205a40b382fb03cd000e001816b030500b6017832680070d540598097021e0b542ab8589005a099c344810f08960d541938005021e00b404b80030c0e008403f8258805b025c2258355016600b404882d50aae162420580330d1100b6002802d064d00ce13187a6805b04240d682b903c6075a002c1cb006a00cc04b80cd000a02d41f0807f026e087402f83ed0042055431981510c9100160e58045044e0014076862c800b00bc0e58033019a05ac1c281c70166025c2058137000a0114397817507da0f841a4863305aa00b42ae842d02a2140c0c0819702c6181c0c5815b01d605bc02a80210076041c03a80ca808b033402f81cb0066033405980970722089c3ea8137038e102c1f0835505aa055434486690aba))) (q (q (ReplayFast.packedGroup 5 0x2e01a800b0bd60154001803f086600ac24080970f5e154c36687850061002e1a78001003a042412b820b006a006c005801b0d42000c04b8237082e0dda00ec01d006a00f41968035069e00f600d86370d42006c0158003012e08dc0a78018806b00d40008092803b0004095801d007602240db403b869e007600d800100d2008c00e4035806a08cc015834f003100d600d821f005900c600d85df06861782016c637069e173a00dc02f0036012c124803e803700ac197802d003608a400182130396000401a8031017603b2018c035000200c404b802b065e00b400d81350006084c0e585eb0072181c0f8825302e201b201cc09500cd00d604b802b065e00b400d8135006201fc01a86070142143435c84010006018428486cd050e07bc129851301b2143c2a78185064a12341b682c5045a03e4224821f0b5100d6001832f0426072c000802b005a006c19580728063000c10981cb0002024c015832f005a006c114832f005600b400d821f02ae173a016c02d0452025c016802f0056000c24081f9006200fc20385d9062e16242ab87af07bd00c60018213039600b4084821f02ae000400182130396095c303802b04aa0632016c32f003200ae00080030622084c0e5802b005a1a840348023009d00b60158311000201840018213039608dc01785b9094a0314016861300fa193420b81f108f2160c2c585130d9a1494161402d8622083c015c0030426072c000834b00560cec01681d305b21c62016c7d7067500ae1a580010006084c0e58097090200b408784070056099401883ed0bb201ec1a2867e806300b40e1402b8256040c049802b0ef500b61a580010006084c0e5802f012e087c11481f902fd00ae0ed82be804b084c0e540198006006401282b5021d009600c810f00ae000a00dc0190006084c0e580010036187c30985cb004a03dc0bc8615068e1832012c023033e125c08281d50a31006e1f0810f0032006c01a85ea803b068c01e401b8006084c0e5800102a604b4071801b017a007407380ec803b0004096805102a6038c001819d07da04940da8063013d006e000812d02a609fc16c8097075e000c0ed802d0216181c0a086750b2a155408c80c7009212dc07383a6803313841f08019012e043c20380030426072c00081db090212941d7801b0b72002c06f83cb0e1604ac084841706f606bc021801d06d2021a00dc097075e101c0e5801f0002000c240836b062e1f7401480df03fd0066270813d07c2000400182130396043c04b83550d1203fc19581f28003000c00d8025000a025c0158481038a04cc01c840b073e098c23482c707661c2c2bd86db02be) (ReplayFast.packedGroup 4 0xd2c1a7802f046e002c04186a68033000c319821f00121832009c0130d11002e00580ce800f0034014834b0006005400383490072181c246868904aa0064295804b0b0610cc36687850cfd00660498007802a0024074802900120d2c00383490031001e00380290696027410f8349003500a600185d90012046a009c011000606b425b8013094602141704027801a098c1414025843607dc0b64023801a049c06d8052801700440d684b7096a0214005401d878614dc2c48265009a05ac1b887050dda05c43038131001a049c06d82690361006e006843309020184317802d0c720dac226839306461e1429b85410ac6166c19984c90102153c069802680330d3c08784430c2a184c22683230a6e08143a340178f560ca2003c007021d00060e58037000100560f0800080270ce40004011802e0002006c00d0001002e00a800080130f9c000400387ca000600d80010056006411480d480030d341a785d90452000400180610426002c0158097021e00c421980090f1a12041b8826507960a840bb84070b06162c2c6802903421b34292854f01ae0172004c003004a000416c801d0c46008c009800900220d34189403187c201c200ec003004a0004171838306b9002e0018025003a002c015800301ce043a00ec22900170074005803b01d9)) (q (ReplayFast.packedGroup 3 0x1600480050696005c00680050696004c081800b000e0024017812703be0e7404681ab001e059404c81fc80270d14002c0050025008611481208027000c0094005801a002c00380090006001403082b3094a1034131801b0032049c011860703e2030c24385830b16163429f877f0a4a153c14b8029013a0d3c08482bd0c1a06fc36d806b084e0c642d9867f0cfa0a3c21a838f016203f200fc0090006183200dc00900060d241d5400b8042001e006800300520d3c1a580070032007c1a4800b00960984219860d026219f433f8171078611943d9400b8052000c00c801f000e002c30680270025002e0148349000e) (ReplayFast.packedGroup 2 0x4001834b0051000e006834f003e00240038019024e002c00280030d1219fc33e8011002a0764130813101d605c40e782fe801b007c00c800b0041002600c800b0692002400880328013003400381270012076402081bb06820092005c01f00520d3c00c801b000a000c33f801d0cf9)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 5 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h36 h58 h64 h90 h122 h123 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u26 Z1296 26),Z2754,Z3979⟩,⟨(R u26 Z460 26),Z1557,(R u57 Z3106 57),(R Z4107 u36 36)⟩,⟨Z787,(R u101 Z1938 101),Z3531,Z787⟩,⟨Z1058,Z2371,Z3868,Z1058⟩⟩,⟨⟨(R u65 Z69 65),(R u28 (R u26 Z1397 26) 28),Z2795,Z3998⟩,⟨Z577,Z1591,(R u121 Z3149 121),Z4138⟩,⟨(R u65 Z843 65),Z2051,Z3645,(R u65 Z843 65)⟩,⟨(R u7 Z1135 7),Z2435,Z3896,(R u7 Z1135 7)⟩⟩,⟨⟨Z285,Z1493,Z2850,Z4048⟩,⟨Z678,(R u37 (R u1 Z1666 1) 37),Z3231,Z678⟩,⟨Z909,(R u108 Z2203 108),Z3719,Z909⟩,⟨Z1186,(R (R Z2562 u52 52) u58 58),Z3929,Z1186⟩⟩,⟨⟨(R u71 Z363 71),(R u26 Z1517 26),(R u57 Z2923 57),Z4074⟩,⟨(R u71 Z736 71),Z1813,Z3327,(R u71 Z736 71)⟩,⟨Z961,(R u101 Z2317 101),Z3786,Z961⟩,⟨Z1223,(R u124 (R u116 Z2682 116) 124),Z3952,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R u26 Z1313 26) u58 58),Z2765,Z3984⟩,⟨(R Z490 u90 90),Z1569,(R u57 Z3116 57),(R Z4112 u36 36)⟩,⟨Z796,Z1957,Z3563,Z796⟩,⟨Z1098,Z2375,Z3876,Z1098⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u28 (R u26 Z1408 26) 28),Z2799,Z4015⟩,⟨Z599,Z1597,(R (R Z3180 u58 58) u64 64),Z4146⟩,⟨Z859,(R u57 Z2080 57),Z3665,Z859⟩,⟨(R u7 Z1149 7),(R u108 Z2468 108),Z3905,(R u7 Z1149 7)⟩⟩,⟨⟨Z293,Z1497,Z2857,(R Z4053 u36 36)⟩,⟨Z699,(R u101 (R u65 Z1692 65) 101),(R Z3235 u64 64),Z699⟩,⟨(R Z916 u90 90),(R u124 (R u108 Z2259 108) 124),Z3758,(R Z916 u90 90)⟩,⟨Z1198,(R Z2592 u122 122),Z3939,Z1198⟩⟩,⟨⟨Z386,Z1528,(R u57 Z2927 57),(R Z4079 u36 36)⟩,⟨(R u71 Z745 71),(R u101 Z1892 101),Z3339,(R u71 Z745 71)⟩,⟨Z969,Z2340,Z3826,Z969⟩,⟨Z1231,(R u124 (R u116 Z2690 116) 124),Z3956,Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1384,Z2772,Z3989⟩,⟨Z522,Z1582,(R u57 Z3124 57),Z4116⟩,⟨Z803,(R u37 (R u7 Z1974 7) 37),Z3570,Z803⟩,⟨Z1109,Z2385,Z3880,Z1109⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1474,Z2808,Z4037⟩,⟨Z628,Z1605,Z3193,Z4163⟩,⟨(R u26 Z875 26),(R (R Z2138 u44 44) u58 58),Z3696,(R u26 Z875 26)⟩,⟨(R u71 Z1167 71),(R u57 Z2493 57),Z3914,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z321 71),(R u26 Z1505 26),(R (R Z2881 u52 52) u64 64),Z4063⟩,⟨Z704,Z1712,(R (R Z3258 u123 123) u128 128),Z704⟩,⟨Z935,(R u124 (R u108 Z2266 108) 124),Z3763,Z935⟩,⟨Z1209,(R Z2616 u52 52),Z3944,Z1209⟩⟩,⟨⟨(R u65 Z418 65),Z1535,(R u121 Z2941 121),Z4093⟩,⟨(R u71 Z751 71),Z1905,Z3384,(R u71 Z751 71)⟩,⟨(R u116 Z1003 116),Z2345,Z3830,(R u116 Z1003 116)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u37 Z2712 37),Z3967,(R u57 (R u26 Z1242 26) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z1391 u92 92) u123 123),Z2788,Z3993⟩,⟨Z541,Z1586,(R u121 Z3138 121),Z4129⟩,⟨Z809,Z2025,Z3613,Z809⟩,⟨Z1125,Z2401,Z3884,Z1125⟩⟩,⟨⟨Z191,Z1485,Z2837,Z4042⟩,⟨(R Z647 u69 69),(R (R Z1655 u92 92) u128 128),(R Z3209 u122 122),(R Z647 u69 69)⟩,⟨(R u26 Z884 26),Z2170,Z3712,(R u26 Z884 26)⟩,⟨(R u71 Z1174 71),(R u121 Z2529 121),Z3921,(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z338 7),Z1509,(R u116 Z2892 116),Z4070⟩,⟨(R u7 Z720 7),Z1759,(R Z3263 u123 123),(R u7 Z720 7)⟩,⟨Z948,Z2299,Z3780,Z948⟩,⟨Z1217,(R Z2646 u123 123),(R Z3948 u36 36),Z1217⟩⟩,⟨⟨(R u26 Z452 26),Z1546,(R u57 Z3013 57),(R Z4103 u36 36)⟩,⟨Z773,(R u101 Z1933 101),Z3458,Z773⟩,⟨Z1025,Z2365,Z3837,Z1025⟩,⟨(R u121 Z1277 121),(R u101 Z2740 101),Z3974,(R u121 Z1277 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u28 (R u26 Z1299 26) 28),Z2755,Z3980⟩,⟨Z467,Z1560,(R u57 Z3110 57),(R Z4108 u36 36)⟩,⟨Z790,(R u101 Z1939 101),Z3534,Z790⟩,⟨(R Z1072 u69 69),Z2372,Z3873,(R Z1072 u69 69)⟩⟩,⟨⟨(R u65 Z71 65),(R u28 Z1402 28),Z2796,Z4001⟩,⟨(R u108 Z579 108),Z1592,(R u121 Z3150 121),Z4141⟩,⟨(R u65 Z847 65),(R u57 Z2067 57),Z3651,(R u65 Z847 65)⟩,⟨(R u7 Z1137 7),(R (R Z2456 u44 44) u64 64),Z3898,(R u7 Z1137 7)⟩⟩,⟨⟨Z287,Z1494,Z2853,Z4049⟩,⟨Z679,(R u37 (R u1 Z1672 1) 37),(R Z3232 u64 64),Z679⟩,⟨(R Z911 u90 90),(R u124 (R u108 Z2252 108) 124),Z3722,(R Z911 u90 90)⟩,⟨Z1189,(R (R Z2563 u52 52) u58 58),Z3930,Z1189⟩⟩,⟨⟨(R u71 Z365 71),(R u26 Z1518 26),(R u57 Z2924 57),Z4075⟩,⟨(R u71 Z739 71),(R u37 (R Z1888 u5 5) 37),Z3328,(R u71 Z739 71)⟩,⟨Z964,Z2329,Z3787,Z964⟩,⟨Z1224,(R u124 (R u116 Z2684 116) 124),Z3953,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1341,Z2766,Z3986⟩,⟨Z493,Z1574,(R u57 Z3117 57),(R Z4113 u36 36)⟩,⟨Z798,(R u37 (R u7 Z1962 7) 37),Z3566,Z798⟩,⟨Z1102,Z2376,Z3877,Z1102⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1447,Z2802,Z4034⟩,⟨Z602,Z1598,(R (R Z3181 u58 58) u64 64),Z4148⟩,⟨Z864,(R u121 Z2093 121),Z3670,Z864⟩,⟨(R u71 Z1161 71),(R u108 Z2474 108),Z3906,(R u71 Z1161 71)⟩⟩,⟨⟨(R u7 Z312 7),Z1498,Z2859,Z4055⟩,⟨Z700,(R u101 (R u65 Z1698 65) 101),(R Z3236 u64 64),Z700⟩,⟨Z917,(R u124 (R u108 Z2261 108) 124),Z3759,Z917⟩,⟨Z1200,Z2594,Z3940,Z1200⟩⟩,⟨⟨(R u1 Z389 1),Z1529,(R (R u57 Z2929 57) u58 58),(R Z4080 u36 36)⟩,⟨(R u71 Z746 71),(R u101 Z1898 101),Z3372,(R u71 Z746 71)⟩,⟨Z970,Z2341,Z3827,Z970⟩,⟨Z1233,(R u124 (R u116 Z2691 116) 124),Z3958,Z1233⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1388 u92 92),Z2783,Z3990⟩,⟨Z525,Z1583,(R u121 Z3132 121),Z4120⟩,⟨Z804,(R u101 (R u71 Z1997 71) 101),Z3589,Z804⟩,⟨Z1115,Z2388,Z3881,Z1115⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1477,Z2811,(R Z4038 u36 36)⟩,⟨Z631,Z1606,(R (R Z3205 u122 122) u128 128),Z4167⟩,⟨Z877,(R (R Z2140 u44 44) u58 58),Z3707,Z877⟩,⟨(R u71 Z1169 71),(R u57 Z2497 57),(R Z3915 u36 36),(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z330 71),(R u26 Z1506 26),(R (R Z2884 u52 52) u64 64),Z4066⟩,⟨(R u7 Z710 7),Z1729,(R (R Z3259 u123 123) u128 128),(R u7 Z710 7)⟩,⟨Z938,(R u124 (R u108 Z2268 108) 124),Z3775,Z938⟩,⟨Z1210,(R Z2618 u52 52),Z3945,Z1210⟩⟩,⟨⟨(R u65 Z424 65),Z1540,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4094⟩,⟨Z758,(R u37 Z1906 37),Z3385,Z758⟩,⟨(R u116 Z1006 116),Z2348,Z3831,(R u116 Z1006 116)⟩,⟨(R u57 Z1254 57),(R u37 Z2719 37),(R Z3968 u36 36),(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z1392 u92 92) u123 123),Z2790,Z3994⟩,⟨Z545,Z1588,(R u121 Z3142 121),Z4134⟩,⟨(R u1 Z814 1),Z2031,Z3620,(R u1 Z814 1)⟩,⟨Z1126,Z2414,Z3885,Z1126⟩⟩,⟨⟨Z247,Z1487,Z2841,Z4044⟩,⟨(R Z651 u69 69),(R Z1656 u128 128),(R (R Z3210 u122 122) u128 128),(R Z651 u69 69)⟩,⟨Z891,(R Z2191 u44 44),Z3713,Z891⟩,⟨(R u71 Z1175 71),(R u121 Z2532 121),Z3922,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z343 7),(R u26 Z1511 26),(R Z2909 u128 128),Z4071⟩,⟨(R u7 Z722 7),Z1760,Z3319,(R u7 Z722 7)⟩,⟨Z952,(R u101 Z2304 101),Z3782,Z952⟩,⟨Z1219,(R u124 (R u116 Z2675 116) 124),Z3949,Z1219⟩⟩,⟨⟨Z453,(R Z1548 u90 90),(R u57 Z3014 57),(R Z4104 u36 36)⟩,⟨Z774,(R u101 Z1934 101),Z3469,Z774⟩,⟨(R Z1049 u5 5),Z2367,Z3854,(R Z1049 u5 5)⟩,⟨(R u121 Z1279 121),(R u101 Z2742 101),Z3975,(R u121 Z1279 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u28 (R u26 Z1300 26) 28),Z2760,Z3982⟩,⟨Z477,Z1566,(R u57 Z3111 57),(R Z4109 u36 36)⟩,⟨Z794,(R u101 Z1940 101),Z3545,Z794⟩,⟨(R Z1075 u69 69),Z2373,Z3874,(R Z1075 u69 69)⟩⟩,⟨⟨Z87,(R u28 (R u26 Z1405 26) 28),Z2797,(R Z4005 u36 36)⟩,⟨(R u108 Z581 108),Z1594,Z3158,Z4142⟩,⟨(R u65 Z849 65),(R u57 Z2070 57),Z3661,(R u65 Z849 65)⟩,⟨(R u7 Z1139 7),(R (R Z2458 u44 44) u64 64),Z3899,(R u7 Z1139 7)⟩⟩,⟨⟨Z290,Z1495,Z2855,Z4050⟩,⟨Z682,(R u37 (R u1 Z1677 1) 37),(R Z3233 u64 64),Z682⟩,⟨(R Z912 u90 90),(R u124 (R u108 Z2255 108) 124),Z3724,(R Z912 u90 90)⟩,⟨Z1195,(R (R Z2567 u52 52) u58 58),Z3932,Z1195⟩⟩,⟨⟨(R u71 Z366 71),(R u26 Z1519 26),(R u57 Z2925 57),Z4077⟩,⟨(R u71 Z740 71),(R u101 Z1890 101),Z3333,(R u71 Z740 71)⟩,⟨Z966,Z2330,Z3789,Z966⟩,⟨Z1225,(R u124 (R u116 Z2687 116) 124),Z3954,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u28 Z1346 28),Z2768,(R Z3987 u36 36)⟩,⟨Z509,Z1580,(R u57 Z3118 57),Z4114⟩,⟨Z800,(R u37 (R u7 Z1971 7) 37),Z3568,Z800⟩,⟨Z1103,Z2377,Z3878,Z1103⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1469,Z2806,Z4035⟩,⟨Z605,Z1603,(R Z3183 u58 58),Z4158⟩,⟨Z868,Z2112,Z3689,Z868⟩,⟨(R u71 Z1163 71),(R Z2485 u128 128),Z3908,(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1500,Z2862,Z4056⟩,⟨Z702,(R u101 (R u65 Z1703 65) 101),Z3253,Z702⟩,⟨Z921,(R u124 (R u108 Z2263 108) 124),Z3760,Z921⟩,⟨Z1201,Z2606,Z3941,Z1201⟩⟩,⟨⟨(R u1 Z398 1),Z1530,(R u121 Z2939 121),Z4086⟩,⟨(R u71 Z748 71),(R u101 Z1901 101),Z3375,(R u71 Z748 71)⟩,⟨(R u116 Z1000 116),Z2342,Z3828,(R u116 Z1000 116)⟩,⟨Z1235,(R u124 (R u116 Z2693 116) 124),Z3959,Z1235⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1389 u92 92) u123 123),Z2784,Z3991⟩,⟨Z529,Z1584,(R u121 Z3136 121),Z4122⟩,⟨Z806,(R u101 (R u71 Z1999 71) 101),Z3596,Z806⟩,⟨Z1121,Z2389,Z3882,Z1121⟩⟩,⟨⟨Z181,Z1479,Z2813,Z4040⟩,⟨Z635,(R Z1653 u92 92),(R (R Z3206 u122 122) u128 128),Z635⟩,⟨(R u26 Z879 26),(R (R Z2143 u44 44) u58 58),Z3708,(R u26 Z879 26)⟩,⟨(R u71 Z1171 71),(R u57 Z2503 57),(R Z3916 u36 36),(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u26 Z1507 26),(R (R Z2885 u52 52) u64 64),(R Z4067 u36 36)⟩,⟨(R u7 Z713 7),Z1732,(R (R Z3260 u123 123) u128 128),(R u7 Z713 7)⟩,⟨Z945,(R u124 (R u108 Z2269 108) 124),Z3776,Z945⟩,⟨Z1212,(R u116 Z2624 116),Z3946,Z1212⟩⟩,⟨⟨Z440,Z1541,(R u57 Z3010 57),Z4096⟩,⟨Z759,(R u37 Z1909 37),Z3390,Z759⟩,⟨(R u116 Z1012 116),Z2358,Z3833,(R u116 Z1012 116)⟩,⟨(R u121 Z1274 121),(R u101 Z2729 101),Z3971,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u28 (R u26 Z1395 26) 28),Z2792,Z3995⟩,⟨Z546,Z1589,(R u121 Z3143 121),Z4135⟩,⟨(R u1 Z830 1),(R Z2033 u36 36),Z3635,(R u1 Z830 1)⟩,⟨Z1127,Z2418,Z3886,Z1127⟩⟩,⟨⟨(R Z269 u5 5),Z1489,Z2843,Z4045⟩,⟨Z652,(R (R Z1657 u92 92) u128 128),Z3211,Z652⟩,⟨Z897,(R Z2193 u44 44),Z3715,Z897⟩,⟨Z1177,Z2537,Z3923,Z1177⟩⟩,⟨⟨(R u7 Z344 7),(R u26 Z1512 26),(R u57 Z2919 57),Z4072⟩,⟨(R u7 Z723 7),(R Z1787 u36 36),Z3321,(R u7 Z723 7)⟩,⟨Z956,(R u101 Z2307 101),Z3783,Z956⟩,⟨Z1220,(R u124 (R u116 Z2678 116) 124),Z3950,Z1220⟩⟩,⟨⟨(R u26 Z456 26),(R Z1551 u90 90),(R u57 Z3015 57),(R Z4105 u36 36)⟩,⟨Z779,(R u101 Z1936 101),Z3500,Z779⟩,⟨Z1051,Z2369,Z3861,Z1051⟩,⟨(R u121 Z1280 121),Z2748,Z3976,(R u121 Z1280 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u28 (R u26 Z1302 26) 28),Z2764,Z3983⟩,⟨Z479,Z1568,(R u57 Z3112 57),(R Z4110 u36 36)⟩,⟨Z795,(R u101 Z1941 101),Z3546,Z795⟩,⟨Z1076,Z2374,Z3875,Z1076⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u28 (R u26 Z1406 26) 28),Z2798,Z4008⟩,⟨(R Z593 u92 92),Z1595,(R (R Z3179 u58 58) u64 64),Z4143⟩,⟨(R u65 Z853 65),(R u57 Z2074 57),Z3663,(R u65 Z853 65)⟩,⟨(R u7 Z1146 7),(R (R Z2461 u44 44) u64 64),Z3900,(R u7 Z1146 7)⟩⟩,⟨⟨Z291,Z1496,Z2856,Z4052⟩,⟨Z693,(R u37 (R u1 Z1678 1) 37),(R Z3234 u64 64),Z693⟩,⟨(R Z914 u90 90),(R u124 (R u108 Z2257 108) 124),Z3733,(R Z914 u90 90)⟩,⟨Z1197,(R u116 Z2580 116),Z3936,Z1197⟩⟩,⟨⟨(R u71 Z368 71),Z1520,(R u57 Z2926 57),Z4078⟩,⟨(R u71 Z742 71),(R u101 Z1891 101),Z3337,(R u71 Z742 71)⟩,⟨Z968,Z2339,Z3791,Z968⟩,⟨Z1228,(R u124 (R u116 Z2688 116) 124),Z3955,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1378,Z2771,Z3988⟩,⟨Z514,Z1581,(R u57 Z3123 57),Z4115⟩,⟨Z801,(R u37 (R u7 Z1973 7) 37),Z3569,Z801⟩,⟨Z1107,Z2383,Z3879,Z1107⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1470,Z2807,Z4036⟩,⟨Z609,Z1604,(R (R Z3184 u58 58) u64 64),Z4161⟩,⟨(R u26 Z873 26),Z2117,Z3691,(R u26 Z873 26)⟩,⟨(R u71 Z1165 71),(R u57 Z2490 57),Z3910,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z320 71),(R u26 Z1501 26),(R (R Z2880 u52 52) u64 64),Z4060⟩,⟨Z703,(R u101 (R u65 Z1704 65) 101),Z3257,Z703⟩,⟨Z926,(R u124 (R u108 Z2265 108) 124),Z3762,Z926⟩,⟨Z1203,(R Z2615 u52 52),Z3943,Z1203⟩⟩,⟨⟨(R u65 Z415 65),Z1534,(R u121 Z2940 121),Z4088⟩,⟨(R u71 Z749 71),(R u101 (R Z1904 u69 69) 101),Z3382,(R u71 Z749 71)⟩,⟨Z1002,Z2344,Z3829,Z1002⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u116 Z2696 116),Z3960,(R u57 (R u26 Z1239 26) 57)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1390 u92 92) u123 123),Z2786,Z3992⟩,⟨Z538,Z1585,(R u121 Z3137 121),Z4125⟩,⟨Z808,(R u101 (R u71 Z2000 71) 101),Z3612,Z808⟩,⟨Z1123,Z2392,Z3883,Z1123⟩⟩,⟨⟨Z184,Z1484,Z2815,Z4041⟩,⟨Z644,(R (R Z1654 u92 92) u128 128),(R (R Z3207 u122 122) u128 128),Z644⟩,⟨(R u26 Z882 26),(R Z2168 u122 122),Z3710,(R u26 Z882 26)⟩,⟨(R u71 Z1172 71),(R u121 Z2525 121),Z3920,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z337 7),Z1508,(R u116 Z2886 116),Z4069⟩,⟨(R u7 Z714 7),(R Z1734 u36 36),(R (R Z3262 u123 123) u128 128),(R u7 Z714 7)⟩,⟨Z947,(R u108 Z2271 108),Z3778,Z947⟩,⟨Z1213,(R u116 Z2627 116),Z3947,Z1213⟩⟩,⟨⟨(R u26 Z450 26),Z1542,(R u57 Z3011 57),Z4100⟩,⟨Z771,(R u37 Z1912 37),Z3424,Z771⟩,⟨(R Z1017 u92 92),Z2361,Z3835,(R Z1017 u92 92)⟩,⟨(R u121 Z1276 121),(R u101 Z2736 101),Z3972,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u28 (R u26 Z1396 26) 28),Z2794,Z3997⟩,⟨(R u108 Z576 108),Z1590,(R u121 Z3144 121),Z4136⟩,⟨(R u65 Z840 65),(R Z2034 u36 36),Z3644,(R u65 Z840 65)⟩,⟨Z1128,Z2430,Z3895,Z1128⟩⟩,⟨⟨Z284,Z1490,Z2847,Z4046⟩,⟨Z675,(R (R Z1658 u92 92) u128 128),Z3226,Z675⟩,⟨Z902,(R Z2194 u44 44),Z3716,Z902⟩,⟨Z1182,Z2541,Z3924,Z1182⟩⟩,⟨⟨(R u71 Z362 71),(R u26 Z1513 26),(R u57 Z2920 57),Z4073⟩,⟨(R u7 Z725 7),(R Z1788 u36 36),Z3322,(R u7 Z725 7)⟩,⟨Z958,(R u101 Z2311 101),Z3784,Z958⟩,⟨Z1222,(R u124 (R u116 Z2681 116) 124),Z3951,Z1222⟩⟩,⟨⟨(R u26 Z459 26),Z1553,Z3105,(R Z4106 u36 36)⟩,⟨Z785,(R u101 Z1937 101),Z3519,Z785⟩,⟨Z1054,Z2370,Z3866,Z1054⟩,⟨(R Z1282 u90 90),Z2753,Z3978,(R Z1282 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2478545 ok2478545)
