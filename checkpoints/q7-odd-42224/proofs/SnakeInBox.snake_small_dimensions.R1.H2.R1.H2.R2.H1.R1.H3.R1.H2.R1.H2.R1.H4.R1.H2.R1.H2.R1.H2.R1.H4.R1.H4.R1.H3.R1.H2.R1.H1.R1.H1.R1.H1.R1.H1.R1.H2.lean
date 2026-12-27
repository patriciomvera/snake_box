import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2479497 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 57349) (lf 57349)) (node (lf 56628540153895) (lf 131956697071716) (lf 56628540153895) (lf 56628540153895)) (lf 1441187619047702560) (lf 1925227)) (node (node (lf 253969) (lf 11543830572) (lf 253969) (lf 253969)) (lf 8707655931444491223180) (lf 13758931085) (lf 9372026984762366017742)) (node (node (lf 7896026205551422750854) (lf 117659019165736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3691405347) (lf 104576584825608357357961242) (lf 16577650871)) (node (node (lf 12819095703) (lf 13087801408) (lf 12819095703) (lf 12819095703)) (lf 33539064438813) (lf 7181492323) (lf 3547567))) (node (node (node (lf 1409359877) (lf 3342687) (lf 1409359877) (lf 1409359877)) (lf 26940786663461) (lf 869299194036617376) (lf 68726792478765)) (node (node (lf 5436219409) (lf 15301927012) (lf 5436219409) (lf 5436219409)) (lf 11745452199) (lf 101553310987325458780586000) (lf 132507057856721)) (node (node (lf 32437539397651) (lf 117659287601196) (lf 32437539397651) (lf 32437539397651)) (lf 34638307680295) (lf 68725718491165) (lf 16846250171)) (node (node (lf 123705863954585) (lf 1597524) (lf 123705863954585) (lf 123705863954585)) (lf 103916399599773) (lf 13134568226422339960868) (lf 3277083))) (node (node (node (lf 13221798021) (lf 3342703) (lf 13221798021) (lf 13221798021)) (lf 8560118005452542083208) (lf 125907840311429) (lf 139104396091621)) (node (node (lf 12013756563) (lf 117657945423896) (lf 12013756563) (lf 12013756563)) (lf 35737416605713) (lf 6241820741) (lf 2023669)) (node (node (lf 85837127663780156267462668) (lf 15301640244) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 106115288719513) (lf 69825498701911) (lf 1139548160517701820)) (node (node (lf 2886000675) (lf 16107044936) (lf 2886000675) (lf 2886000675)) (lf 69823350956087) (lf 9076870068535266394278) (lf 3195179))) (node (node (node (lf 40134926082057) (lf 3416479) (lf 40134926082057) (lf 40134926082057)) (lf 1417261) (lf 1794253) (lf 62129856929895)) (node (node (lf 85771907383428) (lf 10469670940) (lf 85771907383428) (lf 85771907383428)) (lf 106114751766673) (lf 794711) (lf 16980549861)) (node (node (lf 2214846491) (lf 131953610063926) (lf 2214846491) (lf 2214846491)) (lf 102816351084699) (lf 6510338129) (lf 1148553160883421374)) (node (node (lf 55528357404677) (lf 15301640276) (lf 55528357404677) (lf 55528357404677)) (lf 140200686117039) (lf 62129454227529) (lf 3473719)))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 1106053) (lf 1106053)) (node (lf 127004935774371) (lf 138553901154406) (lf 127004935774371) (lf 127004935774371)) (lf 106115691421857) (lf 7449960547)) (node (node (lf 1433745) (lf 12483354682) (lf 1433745) (lf 1433745)) (lf 3288719403) (lf 8707854109071898083468) (lf 9372022478413690945710)) (node (node (lf 101715631349911) (lf 131952670539816) (lf 101715631349911) (lf 101715631349911)) (lf 12282388643) (lf 14832853147) (lf 8389615723)) (node (node (lf 1318945) (lf 12885590080) (lf 1318945) (lf 1318945)) (lf 35738221977629) (lf 15772459235) (lf 3244303))) (node (node (node (lf 2483200005) (lf 3375461) (lf 2483200005) (lf 2483200005)) (lf 10920940892388331929636) (lf 680003) (lf 68727060930605)) (node (node (lf 10805715081) (lf 85772107743256) (lf 10805715081) (lf 10805715081)) (lf 16040452263) (lf 132506252353681) (lf 1085498367919390896)) (node (node (lf 10404369013426501148690) (lf 138550008840236) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11437512780695877238806) (lf 139103053766813) (lf 1711436586065690684)) (node (node (lf 123705863938201) (lf 15301640259) (lf 123705863938201) (lf 123705863938201)) (lf 139101174472877) (lf 8707908163813707907236) (lf 3522845))) (node (node (node (lf 319495) (lf 3457393) (lf 319495) (lf 319495)) (lf 32438747504683) (lf 56630687899719) (lf 139104396091565)) (node (node (lf 29139004465171) (lf 131951596797976) (lf 29139004465171) (lf 29139004465171)) (lf 62125695639569) (lf 1761367) (lf 2007219)) (node (node (lf 86322065875085) (lf 17046683700) (lf 86322065875085) (lf 86322065875085)) (lf 101717040758936) (lf 140202833862875) (lf 14093884496544902529118)) (node (node (lf 15235063971) (lf 1695828) (lf 15235063971) (lf 15235063971)) (lf 69823216705591) (lf 9076870067985174806694) (lf 3244337))) (node (node (node (lf 92919001391241) (lf 3539325) (lf 92919001391241) (lf 92919001391241)) (lf 90673421238059478307651620) (lf 1794243) (lf 69826438324327)) (node (node (lf 47832447000599) (lf 138548935098396) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607913) (lf 794709) (lf 974951)) (node (node (lf 2080595991) (lf 13087752250) (lf 2080595991) (lf 2080595991)) (lf 9224227824150620029082) (lf 123710025212065) (lf 3219847)) (node (node (lf 125905424130211) (lf 17046683732) (lf 125905424130211) (lf 125905424130211)) (lf 140200551866551) (lf 7584161865) (lf 3440955)))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 1204359) (lf 1204359)) (node (lf 127005338427555) (lf 139654889193596) (lf 127005338427555) (lf 127005338427555)) (lf 106115557171377) (lf 16846282987)) (node (node (lf 1695919) (lf 589831) (lf 1695919) (lf 1695919)) (lf 7449468971) (lf 909391) (lf 62129722695729)) (node (node (lf 6789122479188201341064) (lf 100067101294636) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 837769598262853778) (lf 68725987057755) (lf 8523833403)) (node (node (lf 35736342732817) (lf 126456722931776) (lf 35736342732817) (lf 35736342732817)) (lf 68723839311901) (lf 15772442787) (lf 3490065))) (node (node (node (lf 9463472261) (lf 3539301) (lf 9463472261) (lf 9463472261)) (lf 92919941079177) (lf 1728707) (lf 68726792233005)) (node (node (lf 14027071633) (lf 100065759117336) (lf 14027071633) (lf 14027071633)) (lf 35737416622125) (lf 5839167571) (lf 974947)) (node (node (lf 837756402579759250) (lf 12885426228) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015642742935) (lf 139103053652125) (lf 139105067180253)) (node (node (lf 106113677861009) (lf 16913031292) (lf 106113677861009) (lf 106113677861009)) (lf 1135011022429847708) (lf 1892455) (lf 3178789))) (node (node (node (lf 1368199) (lf 3424627) (lf 1368199) (lf 1368199)) (lf 102815948431523) (lf 4899528773) (lf 130307497500845)) (node (node (lf 29139004465157) (lf 94568469331996) (lf 29139004465157) (lf 29139004465157)) (lf 106114751783085) (lf 1108007568553951430) (lf 2023603)) (node (node (lf 121508719730837) (lf 12214403126) (lf 121508719730837) (lf 121508719730837)) (lf 94905178124558541550665754) (lf 140202833862815) (lf 14093884494345342271550)) (node (node (lf 29139809902627) (lf 15302516836) (lf 29139809902627) (lf 29139809902627)) (lf 69823216672799) (lf 57731273498697) (lf 3391797))) (node (node (node (lf 24740957888517) (lf 3441023) (lf 24740957888517) (lf 24740957888517)) (lf 103915460059301) (lf 1679437) (lf 132507192090799)) (node (node (lf 118207768879251) (lf 102265856147496) (lf 118207768879251) (lf 118207768879251)) (lf 8855301943827497320592) (lf 794697) (lf 8523800631)) (node (node (lf 6375858207) (lf 117660227125306) (lf 6375858207) (lf 6375858207)) (lf 1548349) (lf 1013431976714698912) (lf 3318163)) (node (node (lf 125905424130181) (lf 131955757547606) (lf 125905424130181) (lf 125905424130181)) (lf 140200551833759) (lf 108807456308923179341512744) (lf 3408193)))) (node (node (node (node (lf 1597603) (lf 3211615) (lf 1597603) (lf 1597603)) (lf 8486285992611741450374) (lf 7121298999747529801888) (lf 1941613)) (node (node (lf 2214731785) (lf 1106004) (lf 2214731785) (lf 2214731785)) (lf 11879702699) (lf 1958095) (lf 13577312604388730732592)) (node (node (lf 828750302635278472) (lf 11543314476) (lf 828750302635278472) (lf 828750302635278472)) (lf 1387137825643986964) (lf 68725987057741) (lf 16980598971)) (node (node (lf 88521357631641) (lf 589891) (lf 88521357631641) (lf 88521357631641)) (lf 68723570745373) (lf 13134568226422340206660) (lf 3227927))) (node (node (node (lf 11074117765) (lf 3309933) (lf 11074117765) (lf 11074117765)) (lf 128104447385737) (lf 55530236715013) (lf 132507057873069)) (node (node (lf 1812127763) (lf 13087473688) (lf 1812127763) (lf 1812127763)) (lf 62126769446959) (lf 981902380672499858) (lf 1007667)) (node (node (lf 1286173) (lf 1695796) (lf 1286173) (lf 1286173)) (lf 9076626847213796245654) (lf 1135028616763637916) (lf 139104664395965)) (node (node (lf 7084274890716363292816) (lf 14362001480) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738356244511) (lf 108203214782563847118798886) (lf 3326247))) (node (node (node (lf 22541129293829) (lf 3187075) (lf 22541129293829) (lf 22541129293829)) (lf 1053937981860438178) (lf 876635) (lf 9298240007368015970476)) (node (node (lf 83418980732527781374738436) (lf 105563585773596) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132504104607919) (lf 1108007568553853078) (lf 1859795)) (node (node (lf 8117414157133615939732) (lf 117659958689846) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399648923) (lf 8265145767599913156766) (lf 1148555360443678942)) (node (node (lf 29139809902597) (lf 16913129596) (lf 29139809902597) (lf 29139809902597)) (lf 140200686117051) (lf 7047274569) (lf 3522869))) (node (node (node (lf 95118293049477) (lf 10470088732) (lf 95118293049477) (lf 95118293049477)) (lf 130303739076749) (lf 14832771277) (lf 140203773485287)) (node (node (lf 100615985488019) (lf 11274879016) (lf 100615985488019) (lf 100615985488019)) (lf 3959857203) (lf 6376104027) (lf 17114783959)) (node (node (lf 14966595743) (lf 131953878499386) (lf 14966595743) (lf 14966595743)) (lf 68723839311931) (lf 123709823778976) (lf 3449251)) (node (node (lf 1368103) (lf 131956428636256) (lf 1368103) (lf 1368103)) (lf 9371806279240076607646) (lf 132506789388457) (lf 3522881))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 138553766936676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1441187618913386528) (lf 7449976939)) (node (node (lf 385055) (lf 1105972) (lf 385055) (lf 385055)) (lf 8707709976289488486540) (lf 15906611405) (lf 8855513644349823500462)) (node (node (lf 1253401) (lf 123156577386536) (lf 1253401) (lf 1253401)) (lf 3691405331) (lf 14967087323) (lf 966760)) (node (node (lf 14966579351) (lf 12885491776) (lf 14966579351) (lf 14966579351)) (lf 68723570860077) (lf 6913024035) (lf 3383707))) (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (lf 57727112241189) (lf 869298094524989600) (lf 68727060930661)) (node (node (lf 82209907429036952849055752) (lf 16107233392) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12819226795) (lf 132506252353741) (lf 132506789224625)) (node (node (lf 50031738724379) (lf 123156845821996) (lf 50031738724379) (lf 50031738724379)) (lf 11437260579116744491030) (lf 105180088500219139439820828) (lf 16846119099)) (node (node (lf 123708011454623) (lf 14362894422) (lf 123708011454623) (lf 123708011454623)) (lf 139100906021037) (lf 130307766132901) (lf 3293467))) (node (node (node (lf 7231862348606289805445) (lf 3375473) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560118009301034123400) (lf 125358017388738) (lf 132507057823949)) (node (node (lf 14161240211) (lf 123155503644696) (lf 14161240211) (lf 14161240211)) (lf 62126769446957) (lf 6241820693) (lf 2056437)) (node (node (lf 88521223397517) (lf 15435874356) (lf 88521223397517) (lf 88521223397517)) (lf 101717107875993) (lf 69825498701855) (lf 9335178535360133824700)) (node (node (lf 11208532131) (lf 16912449608) (lf 11208532131) (lf 11208532131)) (lf 69823350956079) (lf 8781695141208057757862) (lf 3440941))) (node (node (node (lf 84122371432581) (lf 3441021) (lf 84122371432581) (lf 84122371432581)) (lf 26941055131685) (lf 1925325) (lf 69826572574827)) (node (node (lf 1237015) (lf 117658213859356) (lf 1237015) (lf 1237015)) (lf 132504104607917) (lf 712777) (lf 16913440996)) (node (node (lf 2214846487) (lf 138550679928886) (lf 2214846487) (lf 2214846487)) (lf 138001260044443) (lf 6510321697) (lf 9408965512754617893054)) (node (node (lf 55528894275589) (lf 15435874388) (lf 55528894275589) (lf 55528894275589)) (lf 140200686117023) (lf 62129454227497) (lf 3522871)))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 139653412798566) (lf 100617059377319) (lf 100617059377319)) (lf 106115691389105) (lf 7449960491)) (node (node (lf 1302663) (lf 12885426183) (lf 1302663) (lf 1302663)) (lf 3288719399) (lf 663631) (lf 1974385)) (node (node (lf 101715094462601) (lf 138549740404776) (lf 101715094462601) (lf 101715094462601)) (lf 12282388627) (lf 14967070875) (lf 8389615707)) (node (node (lf 35736342749213) (lf 117660629778496) (lf 35736342749213) (lf 35736342749213)) (lf 68723839311925) (lf 15369789603) (lf 3260687))) (node (node (node (lf 4630683653) (lf 3391845) (lf 4630683653) (lf 4630683653)) (lf 10920940888539839889416) (lf 811075) (lf 68726792429645)) (node (node (lf 11879456905) (lf 92369177608216) (lf 11879456905) (lf 11879456905)) (lf 16040583343) (lf 1008921229322190992) (lf 1085498367650955440)) (node (node (lf 102815008792731) (lf 139649520484396) (lf 102815008792731) (lf 102815008792731)) (lf 11437512784544503480342) (lf 139103322218701) (lf 1711436586065559612)) (node (node (lf 106113677893777) (lf 15302418532) (lf 106113677893777) (lf 106113677893777)) (lf 139101174472861) (lf 9003056068993060733092) (lf 3178785))) (node (node (node (lf 581639) (lf 3482023) (lf 581639) (lf 581639)) (lf 32438613270563) (lf 98530627489893313900199942) (lf 132507057627309)) (node (node (lf 46732801122323) (lf 138548666662936) (lf 46732801122323) (lf 46732801122323)) (lf 62126769446929) (lf 6376054807) (lf 2056439)) (node (node (lf 121506572230797) (lf 102266795671606) (lf 121506572230797) (lf 121506572230797)) (lf 105565532782744) (lf 123710025195679) (lf 14093884496544902529086)) (node (node (lf 11476983971) (lf 14362992726) (lf 11476983971) (lf 11476983971)) (lf 69823216705583) (lf 1908841) (lf 3260721))) (node (node (node (lf 684626317392527492) (lf 3359103) (lf 684626317392527492) (lf 684626317392527492)) (lf 90673421238059478307602444) (lf 1925315) (lf 110620845065368920025317422)) (node (node (lf 84022336846697872777953286) (lf 94569274638376) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 132503030800529) (lf 6510256153) (lf 974935)) (node (node (lf 6375596059) (lf 12482838586) (lf 6375596059) (lf 6375596059)) (lf 9224227824150619963546) (lf 123710025113761) (lf 3227907)) (node (node (lf 125905692565667) (lf 123159664394326) (lf 125905692565667) (lf 125905692565667)) (lf 140200551866543) (lf 7584161833) (lf 3522875)))) (node (node (node (node (lf 1335431) (lf 3490133) (lf 1335431) (lf 1335431)) (lf 127005875298467) (lf 106115557171361) (lf 16040943787)) (node (node (lf 927837191354318982) (lf 1105992) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243495) (lf 1712335) (lf 13577312605488510992464)) (node (node (lf 720660063086346376) (lf 102266124582956) (lf 720660063086346376) (lf 720660063086346376)) (lf 11363464594523139899412) (lf 68725718605909) (lf 17114833147)) (node (node (lf 53330676293661) (lf 131954281152576) (lf 53330676293661) (lf 53330676293661)) (lf 33538661785629) (lf 1876069) (lf 3178773))) (node (node (node (lf 10000343173) (lf 3359079) (lf 10000343173) (lf 10000343173)) (lf 128104447402149) (lf 1859779) (lf 110016382146554406048989228)) (node (node (lf 14027202705) (lf 102264782405656) (lf 14027202705) (lf 14027202705)) (lf 62125695688749) (lf 14698602707) (lf 974899)) (node (node (lf 981871590655615122) (lf 1597492) (lf 981871590655615122) (lf 981871590655615122)) (lf 7010591510958326464662) (lf 1135030266232520908) (lf 139105067180221)) (node (node (lf 123705863905425) (lf 647240) (lf 123705863905425) (lf 123705863905425)) (lf 1564735) (lf 61029942616103) (lf 3211559))) (node (node (node (lf 1630343) (lf 3539315) (lf 1630343) (lf 1630343)) (lf 129205167038635) (lf 40136939708425) (lf 139104127393965)) (node (node (lf 46731190509573) (lf 10469408796) (lf 46731190509573) (lf 46731190509573)) (lf 132503030849709) (lf 999917328870719638) (lf 2056419)) (node (node (lf 121508719730829) (lf 12214460470) (lf 121508719730829) (lf 121508719730829)) (lf 105016045559987) (lf 140202699612375) (lf 115457101795695841518534718)) (node (node (lf 29140078338083) (lf 15436734566) (lf 29140078338083) (lf 29140078338083)) (lf 106115691405495) (lf 57731273498665) (lf 3424565))) (node (node (node (lf 86321394720901) (lf 3539327) (lf 86321394720901) (lf 86321394720901)) (lf 130303739125925) (lf 6241755205) (lf 140203907735783)) (node (node (lf 100615985504407) (lf 105564391079976) (lf 100615985504407) (lf 100615985504407)) (lf 8855301943827497287824) (lf 794649) (lf 7986798679)) (node (node (lf 10805829787) (lf 123157785346106) (lf 10805829787) (lf 10805829787)) (lf 35738222026805) (lf 123709958095008) (lf 3326211)) (node (node (lf 125905692565637) (lf 138552827412566) (lf 125905692565637) (lf 125905692565637)) (lf 7084410014100092207262) (lf 132506789404901) (lf 3440961)))) (node (node (node (node (lf 873787397950718084) (lf 3277151) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486322024707362447494) (lf 869299194305118384) (lf 62129722712165)) (node (node (lf 3288473609) (lf 14362402902) (lf 3288473609) (lf 3288473609)) (lf 11879702695) (lf 1712209) (lf 132507192107217)) (node (node (lf 828750302635262088) (lf 11543371820) (lf 828750302635262088) (lf 828750302635262088)) (lf 11363464594523139899412) (lf 68725987057693) (lf 17114816747)) (node (node (lf 106113677910173) (lf 1597512) (lf 106113677910173) (lf 106113677910173)) (lf 106115557187757) (lf 13134568226422340206628) (lf 3293463))) (node (node (node (lf 13221601413) (lf 3211631) (lf 13221601413) (lf 13221601413)) (lf 6789194545579406164104) (lf 55531042086981) (lf 139104127639781)) (node (node (lf 10134659219) (lf 10201137176) (lf 10134659219) (lf 10134659219)) (lf 35737416605737) (lf 6241820755) (lf 811091)) (node (node (lf 51129505521691) (lf 688180) (lf 51129505521691) (lf 51129505521691)) (lf 9076653869361651826838) (lf 1135030266232406172) (lf 1139548161054703836)) (node (node (lf 1335331) (lf 15033172040) (lf 1335331) (lf 1335331)) (lf 69823350956091) (lf 108203214755541699262988326) (lf 3375401))) (node (node (node (lf 40133315338245) (lf 3219847) (lf 40133315338245) (lf 40133315338245)) (lf 1053944579064430763) (lf 12175328519692063703106) (lf 9298226494919463764140)) (node (node (lf 86321931657363) (lf 13087506460) (lf 86321931657363) (lf 86321931657363)) (lf 106114751766697) (lf 9076798001593970114710) (lf 1859763)) (node (node (lf 8117414157133615939724) (lf 123157516910646) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 105015911276699) (lf 9371950412022486253726) (lf 1148555360443678910)) (node (node (lf 55528894308389) (lf 17047347326) (lf 55528894308389) (lf 55528894308389)) (lf 106115691372719) (lf 7047274537) (lf 3359031))) (node (node (node (lf 112710479093893) (lf 11274616839) (lf 112710479093893) (lf 112710479093893)) (lf 130304812884109) (lf 15906513101) (lf 131407411994799)) (node (node (lf 118209782145171) (lf 11274936360) (lf 118209782145171) (lf 118209782145171)) (lf 3557187619) (lf 6241869851) (lf 17114783927)) (node (node (lf 10671579287) (lf 138550948364346) (lf 10671579287) (lf 10671579287)) (lf 33539064504365) (lf 1859683) (lf 3457285)) (node (node (lf 30239321546787) (lf 138553498501216) (lf 30239321546787) (lf 30239321546787)) (lf 1581121) (lf 131957033582820) (lf 3547567))))) (node (node (node (node (node (lf 286739) (lf 3244363) (lf 286739) (lf 286739)) (node (lf 96218610196643) (lf 139653278580836) (lf 96218610196643) (lf 96218610196643)) (lf 106115691421881) (lf 7315742819)) (node (node (lf 9961593105864873607174) (lf 12214255623) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707709974640019669132) (lf 14832738445) (lf 9372026984762365821102)) (node (node (lf 2214797335) (lf 125355600674856) (lf 2214797335) (lf 2214797335)) (lf 3959840803) (lf 14832853203) (lf 2056315)) (node (node (lf 14966841503) (lf 12885549120) (lf 14966841503) (lf 14966841503)) (lf 68723570860061) (lf 106993846205060452603936802) (lf 3162383))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (lf 57727649128487) (lf 565315) (lf 62129722662957)) (node (node (lf 10805715085) (lf 16912539772) (lf 10805715085) (lf 10805715085)) (lf 16040452267) (lf 123709085556881) (lf 1085498367919587536)) (node (node (lf 10404224882845128286226) (lf 125355869110316) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11437512784544503578662) (lf 139103322218715) (lf 2072701)) (node (node (lf 88521223381137) (lf 15033172035) (lf 88521223381137) (lf 88521223381137)) (lf 139100906021021) (lf 9003074085041039229124) (lf 3326235))) (node (node (node (lf 73735) (lf 3408241) (lf 73735) (lf 73735)) (lf 8560118009301034107016) (lf 112163408068740) (lf 132507057823917)) (node (node (lf 7748434236364146507923) (lf 125354526933016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416572945) (lf 5704818709) (lf 2007267)) (node (node (lf 103914654638235) (lf 16107044916) (lf 103914654638235) (lf 103914654638235)) (lf 106115288604825) (lf 105784551419033653416149022) (lf 1139544861982818492)) (node (node (lf 11476967587) (lf 17046683720) (lf 11476967587) (lf 11476967587)) (lf 69823350956063) (lf 9076843046387410583718) (lf 3457325))) (node (node (node (lf 92918464454789) (lf 3473789) (lf 92918464454789) (lf 92918464454789)) (lf 59926672416811) (lf 1794255) (lf 69826572574823)) (node (node (lf 30238247673875) (lf 123155772080156) (lf 30238247673875) (lf 30238247673875)) (lf 132503030833297) (lf 712729) (lf 2023543)) (node (node (lf 4228128799) (lf 139650191573046) (lf 4228128799) (lf 4228128799)) (lf 7010609527555859234970) (lf 12986944728738600452128) (lf 3162371)) (node (node (lf 88255274378863047984037892) (lf 16107044948) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 105015911309487) (lf 7047258185) (lf 3359035)))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 138554572243056) (lf 127005338443943) (lf 127005338443943)) (lf 106115691389089) (lf 16040960235)) (node (node (lf 1433735) (lf 12886007872) (lf 1433735) (lf 1433735)) (lf 7449485359) (lf 647239) (lf 62129856946281)) (node (node (lf 88520954912905) (lf 139649252048936) (lf 88520954912905) (lf 88520954912905)) (lf 12550824099) (lf 9224371956933029675162) (lf 8389615675)) (node (node (lf 53330676293663) (lf 123158187999296) (lf 53330676293663) (lf 53330676293663)) (lf 35738221912093) (lf 15772475619) (lf 3293455))) (node (node (node (lf 4630814725) (lf 3424613) (lf 4630814725) (lf 4630814725)) (lf 10920940892388331913224) (lf 1614019) (lf 68726792429613)) (node (node (lf 14026940553) (lf 94568200896536) (lf 14026940553) (lf 14026940553)) (lf 8781505959783715651750) (lf 1080978823360118928) (lf 1085497268139327664)) (node (node (lf 102814874558611) (lf 12214255668) (lf 102814874558611) (lf 102814874558611)) (lf 105015642841255) (lf 123709890863261) (lf 14020088513050138345532)) (node (node (lf 123705863938193) (lf 16107044931) (lf 123705863938193) (lf 123705863938193)) (lf 139100905906333) (lf 9003074083391570215076) (lf 3277089))) (node (node (node (lf 1122439) (lf 3359091) (lf 1122439) (lf 1122439)) (lf 10994736874783114616866) (lf 963883583311200390) (lf 139104127590605)) (node (node (lf 29139004497941) (lf 139648178307096) (lf 29139004497941) (lf 29139004497941)) (lf 91882494582086001678942224) (lf 122609976631495) (lf 2023651)) (node (node (lf 121508719730843) (lf 105565330604086) (lf 121508719730843) (lf 121508719730843)) (lf 1531963) (lf 140202833862871) (lf 14093884496544902398014)) (node (node (lf 8338730055520019054755) (lf 15033172047) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216705567) (lf 62129454243941) (lf 3309873))) (node (node (node (lf 756683911430455428) (lf 3383707) (lf 756683911430455428) (lf 756683911430455428)) (lf 97318390292645) (lf 1925339) (lf 132507192090855)) (node (node (lf 84023517438318590189256710) (lf 11274715176) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132504104607889) (lf 696393) (lf 974903)) (node (node (lf 4228112407) (lf 13893058618) (lf 4228112407) (lf 4228112407)) (lf 9224218816401005428890) (lf 123709890896033) (lf 3252619)) (node (node (lf 95119098552453) (lf 125358687682646) (lf 95119098552453) (lf 95119098552453)) (lf 140200551866527) (lf 62129453998121) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3490139) (lf 1335443) (lf 1335443)) (lf 127005875364007) (lf 106115557105825) (lf 15772442795)) (node (node (lf 1187857) (lf 1695879) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 1695943) (lf 13577312605488510992432)) (node (node (lf 828750302635278484) (lf 105564659515436) (lf 828750302635278484) (lf 828750302635278484)) (lf 1387141674136125476) (lf 68725718605853) (lf 16980599019)) (node (node (lf 53330676293649) (lf 138551351017536) (lf 53330676293649) (lf 53330676293649)) (lf 68723570810925) (lf 59930430972003) (lf 3162391))) (node (node (node (lf 11074084997) (lf 3457383) (lf 11074084997) (lf 11074084997)) (lf 97318121824393) (lf 1613893) (lf 132507057873125)) (node (node (lf 7674638256168252833928) (lf 105563317338136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622121) (lf 14430134419) (lf 1007715)) (node (node (lf 981886983952629915) (lf 589876) (lf 981886983952629915) (lf 981886983952629915)) (lf 9076653869361651925158) (lf 1008927827197264028) (lf 139105067049149)) (node (node (lf 123708011454617) (lf 1695816) (lf 123708011454617) (lf 123708011454617)) (lf 35738356244535) (lf 61029808365607) (lf 3227943))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (lf 129205167055019) (lf 745549) (lf 9298240007368016167084)) (node (node (lf 46732801187861) (lf 100066027552796) (lf 46732801187861) (lf 46732801187861)) (lf 106114751783081) (lf 1108007568553951382) (lf 2056403)) (node (node (lf 6936696433977169445004) (lf 13893025846) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 105016045559979) (lf 140202699612319) (lf 140204578693311)) (node (node (lf 29140078370853) (lf 16107044943) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405487) (lf 7584161895) (lf 3473717))) (node (node (node (lf 95117487743109) (lf 10200743943) (lf 95117487743109) (lf 95117487743109)) (lf 103915728511141) (lf 7315628109) (lf 132507192058031)) (node (node (lf 118208171548823) (lf 11274838056) (lf 118208171548823) (lf 118208171548823)) (lf 1466419) (lf 598041) (lf 7986798647)) (node (node (lf 10805829783) (lf 125356808634426) (lf 10805829783) (lf 10805829783)) (lf 35738222026797) (lf 1013431976714698912) (lf 3350935)) (node (node (lf 774711505958748292) (lf 125359358771296) (lf 774711505958748292) (lf 774711505958748292)) (lf 9371810785588751483038) (lf 128108608659625) (lf 3473729)))) (node (node (node (node (lf 1089541) (lf 3293535) (lf 1089541) (lf 1089541)) (lf 8486322024707295297670) (lf 869299194305118368) (lf 68727060930667)) (node (node (lf 3288604689) (lf 15033171975) (lf 3288604689) (lf 3288604689)) (lf 12819243183) (lf 62128917192777) (lf 132507192107185)) (node (node (lf 1269787) (lf 13892943916) (lf 1269787) (lf 1269787)) (lf 1387141674136010772) (lf 68725718556749) (lf 17114816731)) (node (node (lf 123705863954589) (lf 1695939) (lf 123705863954589) (lf 123705863954589)) (lf 106115557187741) (lf 13134550210374361710628) (lf 3195163))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (lf 8560118009301034123428) (lf 55531042021381) (lf 130307900350637)) (node (node (lf 10403094675) (lf 13892780056) (lf 10403094675) (lf 10403094675)) (lf 26941055115281) (lf 5704933397) (lf 811059)) (node (node (lf 51129237069837) (lf 14362001460) (lf 51129237069837) (lf 51129237069837)) (lf 9076653868811560468630) (lf 1826911) (lf 1139548161054703804)) (node (node (lf 2617548835) (lf 15301640264) (lf 2617548835) (lf 2617548835)) (lf 35738356211759) (lf 131407143297191) (lf 3408169))) (node (node (node (lf 22541666230281) (lf 3375485) (lf 22541666230281) (lf 22541666230281)) (lf 1053944578930204834) (lf 1695949) (lf 9298240007367613317292)) (node (node (lf 86321931657349) (lf 10469572636) (lf 86321931657349) (lf 86321931657349)) (lf 97318390276241) (lf 5839167561) (lf 1728691)) (node (node (lf 8117414155484147122316) (lf 125356540198966) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 105015911211163) (lf 1843297) (lf 1148555360443547838)) (node (node (lf 29140078338053) (lf 14362001492) (lf 29140078338053) (lf 29140078338053)) (lf 106115691372703) (lf 57731273269289) (lf 3408183))) (node (node (node (lf 112711552966797) (lf 11275395112) (lf 112711552966797) (lf 112711552966797)) (lf 6936768500368374268044) (lf 14832738501) (lf 140203773485231)) (node (node (lf 118209782210711) (lf 13892911144) (lf 118209782210711) (lf 118209782210711)) (lf 3557187603) (lf 6376087579) (lf 16577781975)) (node (node (lf 12819095707) (lf 139650460008506) (lf 12819095707) (lf 12819095707)) (lf 33539064504349) (lf 6913040483) (lf 3482023)) (node (node (lf 30239724216359) (lf 139653010145376) (lf 30239724216359) (lf 30239724216359)) (lf 11806208975238779502624) (lf 128108541542568) (lf 3227973))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3260747) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100616656707747) (lf 131956831289446) (lf 100616656707747) (lf 100616656707747)) (lf 106115691421873) (lf 7315742763)) (node (node (lf 1302673) (lf 12214919222) (lf 1302673) (lf 1302673)) (lf 8707709976289488437388) (lf 15906480269) (lf 9372026984762097385646)) (node (node (lf 88520954929289) (lf 126455112319016) (lf 88520954929289) (lf 88520954929289)) (lf 12550856883) (lf 16846135515) (lf 8523849851)) (node (node (lf 8191210140627843104918) (lf 13893107776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738221977645) (lf 15504023779) (lf 3211535))) (node (node (node (lf 4630618117) (lf 3309923) (lf 4630618117) (lf 4630618117)) (lf 10920688686960707141640) (lf 581699) (lf 68727060930637)) (node (node (lf 14026940557) (lf 17046757502) (lf 14026940557) (lf 14026940557)) (lf 12819226791) (lf 132505178579089) (lf 1085498367919587504)) (node (node (lf 10404368998033204142098) (lf 131952938975276) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437512784544503578646) (lf 123709890977949) (lf 1711436586065690716)) (node (node (lf 106113677893785) (lf 15033983072) (lf 106113677893785) (lf 106113677893785)) (lf 106115557073053) (lf 9003074085041039229092) (lf 3440925))) (node (node (node (lf 188423) (lf 3441009) (lf 188423) (lf 188423)) (lf 1400875) (lf 125357547602052) (lf 139104396091597)) (node (node (lf 1220629) (lf 126454038577176) (lf 1220629) (lf 1220629)) (lf 62126769446953) (lf 12544200348022960848916) (lf 2007251)) (node (node (lf 121506840682651) (lf 16912449588) (lf 121506840682651) (lf 121506840682651)) (lf 105565532897448) (lf 123710025195735) (lf 2089087)) (node (node (lf 12013838499) (lf 688207) (lf 12013838499) (lf 12013838499)) (lf 34638576148527) (lf 9076870068535266164902) (lf 3178801))) (node (node (node (lf 92919001325701) (lf 3506557) (lf 92919001325701) (lf 92919001325701)) (lf 59926403964965) (lf 1925327) (lf 69826572574767)) (node (node (lf 30238650343447) (lf 125354795368476) (lf 30238650343447) (lf 30238650343447)) (lf 106114751733905) (lf 6510256201) (lf 1040503)) (node (node (lf 6375612447) (lf 105565599039546) (lf 6375612447) (lf 6375612447)) (lf 9224227824150620029098) (lf 123710025212113) (lf 3195139)) (node (node (lf 95119098552483) (lf 16912449620) (lf 95119098552483) (lf 95119098552483)) (lf 105015911309471) (lf 7047258153) (lf 3391803)))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 1597573) (lf 1597573)) (node (lf 127005875314855) (lf 139654083887216) (lf 127005875314855) (lf 127005875314855)) (lf 106115691323553) (lf 15906726059)) (node (node (lf 1433759) (lf 1597575) (lf 1433759) (lf 1433759)) (lf 3154468903) (lf 778319) (lf 62129856913457)) (node (node (lf 101715094446217) (lf 11543150636) (lf 101715094446217) (lf 101715094446217)) (lf 12550824083) (lf 1810525) (lf 8523833435)) (node (node (lf 35736342732825) (lf 125357211287616) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311917) (lf 15504007331) (lf 3326223))) (node (node (node (lf 78582687194285503361908741) (lf 3457381) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 97318121824421) (lf 1630403) (lf 59930162339885)) (node (node (lf 11879587985) (lf 10200973336) (lf 11879587985) (lf 11879587985)) (lf 1450033) (lf 1728595) (lf 1007735)) (node (node (lf 120409073885339) (lf 12482723892) (lf 120409073885339) (lf 120409073885339)) (lf 105015642841239) (lf 139103322218653) (lf 1711436585126035516)) (node (node (lf 123708011454621) (lf 16107724912) (lf 123708011454621) (lf 123708011454621)) (lf 864795044787617948) (lf 9003074085041038983332) (lf 3293473))) (node (node (node (lf 1237127) (lf 3391859) (lf 1237127) (lf 1237127)) (lf 102816082665643) (lf 1035941177349128326) (lf 139104127590573)) (node (node (lf 46732801155093) (lf 92369446043676) (lf 46732801155093) (lf 46732801155093)) (lf 97318524526761) (lf 122609976533143) (lf 2023635)) (node (node (lf 121508719763613) (lf 13087719478) (lf 121508719763613) (lf 121508719763613)) (lf 94905178124558541550665770) (lf 123710025162911) (lf 14093884496544365527102)) (node (node (lf 1351717) (lf 15034081376) (lf 1351717) (lf 1351717)) (lf 69823216672815) (lf 7047274597) (lf 3375413))) (node (node (node (lf 24740957921293) (lf 3408255) (lf 24740957921293) (lf 24740957921293)) (lf 97318390292621) (lf 1053962173398220994) (lf 140203907735787)) (node (node (lf 100615582834835) (lf 100066832859176) (lf 100615582834835) (lf 100615582834835)) (lf 8855234388183685070992) (lf 696345) (lf 8523800679)) (node (node (lf 6375596055) (lf 12482936890) (lf 6375596055) (lf 6375596055)) (lf 9224227823600260169882) (lf 123709958095056) (lf 3285391)) (node (node (lf 125905692598437) (lf 126458199326806) (lf 125905692598437) (lf 125905692598437)) (lf 140200551833775) (lf 7047028777) (lf 3375425)))) (node (node (node (node (lf 1597587) (lf 3277149) (lf 1597587) (lf 1597587)) (lf 6715398561535624495238) (lf 106115288670369) (lf 9224444023324234498218)) (node (node (lf 2214731789) (lf 688135) (lf 2214731789) (lf 2214731789)) (lf 7449600047) (lf 1827023) (lf 13577312605488510795824)) (node (node (lf 828746454143238280) (lf 13087637548) (lf 828746454143238280) (lf 828746454143238280)) (lf 1387141674136125460) (lf 68725987057749) (lf 16980599003)) (node (node (lf 87046200935750735069642768) (lf 139650862661696) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570810909) (lf 57731139264549) (lf 3211543))) (node (node (node (lf 13221568645) (lf 3228009) (lf 13221568645) (lf 13221568645)) (lf 128105521160359) (lf 55531042054213) (lf 139104396091627)) (node (node (lf 1543675923) (lf 10201096216) (lf 1543675923) (lf 1543675923)) (lf 62125695688745) (lf 14698569875) (lf 1007699)) (node (node (lf 981886983952621714) (lf 647220) (lf 981886983952621714) (lf 981886983952621714)) (lf 9076653869361651925142) (lf 1135030266232520860) (lf 139104664527069)) (node (node (lf 123708011454609) (lf 688200) (lf 123708011454609) (lf 123708011454609)) (lf 35738356244527) (lf 108203214782563847118798918) (lf 3309863))) (node (node (node (lf 13745036271621) (lf 3449251) (lf 13745036271621) (lf 13745036271621)) (lf 837765199746654370) (lf 745539) (lf 8855504637150434525356)) (node (node (lf 46732801122309) (lf 102265050841116) (lf 46732801122309) (lf 46732801122309)) (lf 132503030849705) (lf 1108003719927611542) (lf 2056371)) (node (node (lf 8117288054694580748428) (lf 12214501430) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 103916399648939) (lf 140202699579551) (lf 140203773386943)) (node (node (lf 55528357437477) (lf 16107823216) (lf 55528357437477) (lf 55528357437477)) (lf 106115691405471) (lf 62129454243881) (lf 3506485))) (node (node (node (lf 95118293082253) (lf 10201653272) (lf 95118293082253) (lf 95118293082253)) (lf 130304007577765) (lf 14027432133) (lf 140203907735727)) (node (node (lf 118209782161559) (lf 13087604776) (lf 118209782161559) (lf 118209782161559)) (lf 3691421747) (lf 1794139) (lf 17114783975)) (node (node (lf 12819112095) (lf 126456320278586) (lf 12819112095) (lf 12819112095)) (lf 35738222026781) (lf 123709957996704) (lf 3416479)) (node (node (lf 1026913085091496068) (lf 126458870415456) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 9371810785588483047582) (lf 132506789404841) (lf 3506497)))) (node (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (lf 1384489) (lf 869299194305052832) (lf 68726792478821)) (node (node (lf 5436088337) (lf 15033491552) (lf 5436088337) (lf 5436088337)) (lf 16040468655) (lf 101553901350691461298487368) (lf 132507191877809)) (node (node (lf 32437673631771) (lf 11543412780) (lf 32437673631771) (lf 32437673631771)) (lf 1499191) (lf 68725718556701) (lf 17114816699)) (node (node (lf 106113677910169) (lf 688195) (lf 106113677910169) (lf 106113677910169)) (lf 139101174472891) (lf 13134568224772871192612) (lf 3244315))) (node (node (node (lf 13221666949) (lf 3309935) (lf 13221666949) (lf 13221666949)) (lf 8560081976655523119240) (lf 97926090784102505085681668) (lf 139104127639725)) (node (node (lf 10403111059) (lf 10201235480) (lf 10403111059) (lf 10403111059)) (lf 62125695672361) (lf 51132995624981) (lf 13651140118577370775602)) (node (node (lf 85835946946058649289785356) (lf 15033172020) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 106115288719529) (lf 69825498701915) (lf 1139548161054572732)) (node (node (lf 2885984291) (lf 15435874376) (lf 2885984291) (lf 2885984291)) (lf 35738356211743) (lf 9076870068535266394310) (lf 3457321))) (node (node (node (lf 40134926016521) (lf 3391869) (lf 40134926016521) (lf 40134926016521)) (lf 1053944579064422562) (lf 1679555) (lf 1957999)) (node (node (lf 83572884127876) (lf 13892812828) (lf 83572884127876) (lf 83572884127876)) (lf 132503030833321) (lf 712789) (lf 9224480056518695862450)) (node (node (lf 8117414157133615890572) (lf 126456051843126) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 138001528610971) (lf 6510338141) (lf 1148555359906676926)) (node (node (lf 55528894341157) (lf 15033172052) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117047) (lf 7584161893) (lf 3424567))) (node (node (node (lf 918828892453707908) (lf 11543085063) (lf 918828892453707908) (lf 918828892453707908)) (lf 8707709976289488486564) (lf 15906480325) (lf 140203773452463)) (node (node (lf 7895918115861830975622) (lf 11274977320) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3959873587) (lf 6107586587) (lf 16577781943)) (node (node (lf 14966579355) (lf 12885450816) (lf 14966579355) (lf 14966579355)) (lf 68723570860085) (lf 7181475939) (lf 3514795)) (node (node (lf 56628003282983) (lf 126459138850916) (lf 56628003282983) (lf 56628003282983)) (lf 1441187619047702576) (lf 131957033566376) (lf 3227975))))))
set_option maxRecDepth 524288 in
private def p2479497 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc049801f82560f9c1b44003849e007a000c0570002000a011c80308b5008617f83b506a1007e1f28366803b15443ae40018002038c04d809900b602540118021003e015400e8935024a260c1a2814311ba069c08c4143953a25ac4c18345112626d44cd8119033e024c55f895105ee0c4c1b883970726081448c4125824a23740a4834312a22b1c3e887770fe20ff44b587cf0f061f6c17b86ed112626d44cd8adb06e20e2c1c389c312321c6457f814302250ff61b983fc82932c244b58adb1336224c57689b506e20e2c1c389c312321c640a1811101b6006c12881e702920db20a1caed03321e9c04982cf049e050a584c37315b52c1e1f583ed01252bfe1d08aed01b6006c0f3825102920d941b683b30da60c940fc81cc950f153437c875c8ed30c245434143825a050c3b441498256052457f8092960b172c5654b0384a20db23b4c76900352c0638c871f14212bfe167827c953b0be41be831287af0f541eb4205822e2bb454e82050e3226540cf8093049e0f541b24aeb92222bd448a4a9d95da046408b87a7040b05cc05e809300360b3c0f382048f4f0da41b6817715d504fe1678092824b0e2409f812506391e7e1d2873e8edb1b0439f476983ce09f227fc78310d61d32189c13f0626049651787a681d71c54040c71708dd00961d5873e8007016c45d400180b624d402d80010fae1dfc4098025136d000654e80570102008c010800300022b1c18c80eb05f21e64092876d0f3d009654e80570102008401280030002137c07687970ed21e7409384ff09f6131a57ec38706e6244a57dca8b10b92be61f083e301252bde12181c304892bd61e9833695e7082c0494af18716232a494c387071624a2577c2df03de0912576c30f061a006a575c2a301252ba62a684d895cf2b2c4774a9d80b22a745574ae58c9e169a571c6410b4d2b8637d83f1066d2b7e23f847d0e752b261078240953b2b2454e838901360264011802115b70c7456d87d095bb1c4c39d43fd876a0ff256dc7770fe2100a56cc7070c5a1ca256bc5df15952b563768a2895a71c3439546b7898e1adc3954ad18b7a1d8a564c05b00ae2b2445d4acf90962192564c05b1592260a566c20706120ce2102c20504752b26071805b00aa2b244db4acb8dda1c0a564c34509d226ec0da8118958f0bdc18c4ac587be1bec3ad4ac38dda2b0617b832487af0f5c0494abf84162ade55b83db157b1b4419d4abb853a2ae60bb8092956f0f6c1994ab585aa082c12147a98efa1f523c0c7810f511f1642587c495671ba45504ab185aa024a415c8450f37218441547718ee21e6a557c05b11f12ab637c84d49557177c3814aa995520b6c16f8992955324541748926954f1b84327873c954b28943f849a19342006a551c57d0b9e1672550c5d50e052a7e2e58702953b016c49a482d90ae20b254dc9691112006a54cc2e90d4d1e5642c8794952f21ac3a54a95949a1eea549c3c90e992a46042845b0f0e216c4014a8f94b6100a528c3c114a20ffa411c82510452a3652c884490872a2c42147e38f021f8a545c86d10d521c642b88709513161c2fa85c0950f0c2c00d4a858b0e1702541c8711503215c3ef4a7f8a5a149c2374a7b89ca26e2533c7810fb1290e30c872894671afc395884d146321b442e4a2d94ce28cc33989bf0b9e26f453d88f9112626d44cd844f148628c40f881e9003628b437c80f109b1290e36086c7148529ce26f89b8946328cc3398893136a266c2278a310d9a1b645214a319466266c3398a670b9626fc2e789bd146229ec47c85ab0b4e11fc34e824500ce1112521c4d11459290628f872a946328c452189c3146619dc3398a6714e6260c53d88f9126a0e2c1a1895105ee26fc44989b51336113c3ae83b3148229fc3c187ef10ba10040c485770ae612a428780930e560fb4386896a94ff0ecc37a87db064e038c26c8a2c94fb06cc0494a7b946619cc5338a778bb626fa539c5cb137e224c4da8a730bb623e2539c2e9068a29ec53b8a73084129ee1ef8a3494f3213435f4a7785d2067c2104a7580ee0a1a400c8010eeb02143ba878e94e706c40494a7183aa0c52537c39514db077c18a4a6b83960872534c1a3036e024a51ac34507c60ba404980691469299e519867314ae26fa532c1db0629298e517886294c30be418b41c5850e0a0c0e2825e94bf296c2004a5d8e56296e3f88a5990c2217a52bc6e90e0529563748a289487290c3608a330ce626dc3638893136a266c22784df09a226e2529c829106721b44194a51864a293e3f78a4d90da1f6a525c007010a1d9c42d87868ed7001c3b6876a94931f54523c84b105d290e5198673137e1ba45218702948b0bdc18b47f98f021fe2521ca330ce626fc2e789bd133626d4519866f0c821cec51e8a41937628fe27489b6947b1494295846e9477001c22d876b10aa201251cc46d0a7128de0db8576946b090c12281c3043928ce3ac8a318df228b2517c7790fa528b64dc84df136d28ae38687288ee7001c3ba87729453173c3814a27871624d2512c8610fa11f1e04282cd0f0a21643e34a2387420d741414a218e361c742374a1f874e06bc20f4a1d8b9e179c4df820f11f1286e2fb820f048511ae235801a9433285c4f584e31375285e27084f11371285650a89ff0baa280250ac5df0b9e281a509c2c307fd) (q (ReplayFast.packedGroup 6 0x153418b857701aa06bc56d4267829a09843ef81b504ce0b9c16a85ae933b15dc24b85510126013c02681188b5f137c2bb84970a9a154444d809284cf1c940da83450842108c1ec83b102a61d842d784970aed08de0a684ef04c21c943ef82e9134a08dc0da83450842108c1ec83b10a5a054c3b085af0932119c4ce86a904ce196a3b0c069016908de13089a510ee22f4189823707c2273211bc8bd10ee22e451b82368627153426f88c0846f0ba43b085690a06154421080930cee0c4c354823716460ab23b0ca390ebf1d84365875e947319dc4e64a358e3e288429683b0939b29a42bb49a585d21c9424984a90ada16bc44ec4ed117516be1a2842108460f641f083e30762024c0a885ae9017118c51c47df89da260a3e8c5e513051f0e3608758829b13a40a64267868a0ba4211815104ce16be027804d0221099e17485f90ab20d1421083e307be0f840498a3504ce161c2268b828ab3126424986aa8aaf1ac42cd453b8bd2260a27bc307073a0da21e3c5af0d8a16a2134c5e912a1099e17380690222091457b80f103e2006a0a6c4ef131a230c133890317420d044ad86ed029a27e4115c5eb0e050536133890303aa2e841a0895b01ce1f4c42b87c310c6143c5d187250a6e069c1ca822b0c5a05344fa422b939e227c39687050e1a25cc1ce841f055e2bfc134812b048e0daa0a6c26712062e841a0895b05ee075407387cf10da1f6c3768ba50fbe0ca40b687d110c21ef42878ba30e4a14dc0d389cf113e27344d2889d0c3218c4310814d15fe107c1ce815312e60f1c29d8095010a1e3c3f6880b08b613dc2998479016a2e7c02a822a8a77024c33b8ba90d51053637682f70fbe0ca40718537034e021c29d8187029a156420f453b8aae14ea3efc1f904021f7a2accb27175607e410089f70dee15625d5c2af139e08a45cf8ba988f212aa5d3c5870b7d2e86287826712062e8c3928537034e0e5420e839d17412c9e157869f0ce62e7c59389f6974b0c9459c81f90fbf27dc37b87de97470e541ec8ba192e62a1638689eb972a2d023efc6730ab317cc54242678e4a14dc0d389cf113e0e54130850f068a15644ad86ed05ee27ac1d983d907c20f8c4b980930e1a0b9c034842302a2044407183270fbe1f6c42b886d0fd2218c3e7834f0e5a099c07349eb868a1c9429b81a7139e227c3c98421083a0b540a88093022a03d429dc4df13d514de29d84610a6d15661a283df0df61e4c2ac820b012603cc0cf83370842107418382350762054408845598df60cd419d86d701ee03cc3ae85030ab12e7e2e586ad0d4a0ba433989030bb627da5cecb95062d2e6e2c38b8297330ba42104b979112024a5cac7d30eee1caa438c53d0fa621c43a44b938c2609625c8c6e103e2169a5c7c1e704a209f25c6c25103992e2e198824297131c1c3a64b8780ee06940af4b8590b21d9400347fd90aa1ff25c1c6f70ce616fa5c0c6cb0d82191c39d4abf867e2afa5bfc70d0a37146c3954b7d9016116a5bdc1f906792d4e2be85d316522d4c2cd4b7985f20dcc18b4b7785ee0ca25bac37d062d2ae619c8337054e2ae2569c37f15a52dce1bc8a2a96e31b2c19a4b6f81ba036c00d4b6d8d721af43968b6b905e166a2c1c5810b0628ea073c2f71649039607380e514952cd61bc8b3494c3076c56347bf86fe29823d4c7a90f7d1a663948a8d0d31112622485ba96d30b841688092959f1c9c417cacf105d2d9e3c3808496cb11dc3564b498e262d244f44b638afa16da5b0ca49063505fe0bf813696bf1fcc5408b388efb1df43df4b5d841e0cd25adc5f30b4d2d6607d833896af1bb44b24805900a116a5aac18f08012d4e3cd87bc96a303dc26b417b886e17842d040bf817e05ea5a7c0f7066d2d363748a0a969703dc1a1833696931c4c40b4b478bea169a40bc4ed1389041e083823a900f0dd41ff476f902e116c3b78806968b0a840e5825e82f705ec09b4a3d8dc21b4c2c48a3d0e751de63e987d50ef21df4431882f0e5a1ad42cd4b4186f62d025a1c3a304a60a125a0c2f914e12cfe0f882410b4e16ac23f8037088929f60d08a7c967b03dc19c8115023200cc3b44b3b81ee0ce259cc6f504020c9259bc2c30c522cd638683b50e522cce52d83fe9663011c0248328965f1bfc38089e309be27ba596c59b16571ad43944b298ba62c9e100822894a30bdc1c38a5081d708042ee822a8103020439e847d01d52c961ca83149647120c307846e964302f428481328f2706c417383450841036600380d90eca21643c94b1f83e607ac00d4b1d8ce61bdc51085bf0eb215342264b1b8a9a1d6258cc0f509a92c5e33986f70d562bfc1f185510ec12c5631b86a49627151c25984d0962303cc0494b0f839e0c52586c3c107fd28c651887e4961721ac43687ce85af0b5c0494b098ce6083c2e04aff85da0b640494adb91c213b446e4aaf8dce1c0a54ec0af053e024a409c2f906e60c52408c57d0b351f5e42d87668f071c1c394477f94c61ca23bbc85710c51d46306868505560a941b3408180b21cfc31b864701011d3e3a886af0e9d1d16388834e8e831ad435c86b78b3a0ff65248314862719dc16b86aa840b215c40841498fa61f5c3bc877f10c6204c35b41438de20f2419340598e821b0c3a2400180b20004557412585ee23ba04dc6b90e55016e2a7809280af) (ReplayFast.packedGroup 6 0x8ac55786eb119a23045108a8692d313bc4644889835e2cf200ec1af143e0b8c16d82e1173a007424c896d17521bec38f875a84df03dc269401d835e287c1708b9d074e00744478a7f111100761d381af143e0b8c16d82d105c22e745d58341174214b4049826f12d22e9437d8a2100392eae1d381af143e0b845ce841c972f2e5c0498307009e01441994b9d88162e74367814c973b013c02684ef023221da5cbc96d172d287e5ce8a1e9753275c4ed8ba311f92e964be88f1174717ac5574ba1935e25e453fcb6f14fd2e761d983a7035e143c5ce82f90e1a0dfc569885d10d221b43fd87e50fb20d443df811d018e033c0aa8077173e22f443b814c973f0d042114b9d87a615ea5cac30716af0e845ab4b6f860e2d5e390825306cd1dde3bb87d2969b19bc3ad4b3d8682107258ec4e913f12ba60ed8a00909b19141e34037814200dc2d4c4ed1231165e390860d0c1e1d6c36883668af713b44b54037806e052e27684ef117500de01b80bf89da254201bc7250fbe099c593850f0dda0bdc27689b51336052c4b5870d06fe2b4c26c885d10d214b429383a714fe21b43fd884d0fb21c0c3df83150b96031c25e81cf0d7e15ec2cb89bd0c7a16a42228079006e055405f8112829713b426f89b905ee1c94133850f0296237458b87050e0e2c744e2414b873613b44cd8893136a052c16882e107ae2ba20a5c4ed136a266c53f88930dda052c31c863d13822aac4de414b94fe094c39082830742052a3c2c78501092c9e27684e913752c8e2f288f88f0b1e1442c87aa964319140f783c6963b0f64543426f85c20b441d381af01260f5c095836504a609bc53f8155002e003c06f4b17872e03545ce46cf892e124c2bb44d995a621a43fd87d915b603543df44d389a61b3c26c4af38e0e1caa576c45d08ca14e2574c09302560d94128826f16de05523c5c6ed04550dae41e878a86cb0dac36b836495631b9c5ab4a8589d213bc461492583b62492534c2f716711dde3bb8ad28a0f141c2848368946f1bac376895890bf01dc0aa480f8c961aa23edc39b07b2107a3c7c3450845128659487a90631052e03c814b15da0db20a9c0f109a904960f785870b51028609284ef01421f7c1ca850f102e1c1c39588690ff61f640a984a1072a1c9427684df117623e44dc82670682075407b831d018e0452250c39509da29a20a9c50f072a1c1c39588690ff61f6442e886d0fb61b9c130872505d213b427489b51176224c4dd8267068a108c21081530766254417b80e70e060c940e785cb03f208f222ac337066a03cc579415385d206d41e983db07ba0ec4049815309521d821e7c20b06690c4e3838b9484cf069c0da85368143267409284ef072a143c314872f10ba217c436886110d6211413384df01410ace2ea85e9137d028631484ed09d2271444889b3014226fa133c3950c521cbc43487fb0fb2217443687db0b62137c27684e9138a260c45d8893133622444cc89b913761b9c0da822b11f20d14133895105ee039c18b81dd03a6031c0658007022a1d9c071885b064e0ca43d983cf0405099e37e8266846f0ecc32f874a81431c1c05041718dce2d32050c6e70cca17543a4874b0d261a540b880a1056602143c787ed1042203c2a28455094105361ee83db012504962878237062604940a688cf0dda08ac4cec4ed138105361ca88ef133a2582092c14d0fbe0c4c11b8124934b137c4ac4125872a26942878125146e29dc542895d0c5a1de65b6877906292a161ca80e709da26f4316877894ef077c0ea8904946f19cc37b85f30b0e17045c18051085e125458b84a3163904960928a3694d323e44a88a3985ee29c251bc4ed136a224c4cd844f09be26e437c854d09a2235636a8758824b126433781250f9e21b43ed88cf09da224c4a889bf13361bb417b8201089e0ca426f80e313721be457448cf89da23e2092c395119e035418e831703aa0492467c395119e07545a08a7101ce252c17a894f11aa0f6438f839d06d204bc296846e919f23dc53f88ce93d727ac2f785d9120d26964d2867309da27ae53b88f8934b27ac24984a90ace269457c875e93d727ac47e85ef136927ae2e586ab05da269457f8af90aa21d7a4d2c87d0bde224a4cec6290bd61cbc43487fb0fb21c0c3598a70862708dc0a68313133a23cc1ca850f134a0fa45428966934b0534189899d134a1bec3ae854d1317137c4c549a5846e23cc1ca850f0e0a1c7c4f58966933b1bec1308725036a0d041ef841d10161b5c19b80f7133a126424b875e933b09843928a3509be268a405c3df068206d420e84210df61d743ad85670aa20a7c4ce80ab023604640a880bb0762202c59080e1060e0dbc006825886271bec11b814d09de0e5428788b511560f7c189875d0e0a1c7c4f588b2846f053427782610e4a08dc37d89a5117222d443b88bd07be0cfc51b875d0dae1c7c51083350a5a082c1d88a69083928de2b48551084227361738ab0934b0d0c3ef81b507be1e4c21082e905aa26942b3899c934b1bec3af875d09321b5c3088335041e1a0a1f8c3ef07e2024a133c20f167908de133814d046e13bc27688bb04c21c944c1856d068a16bc17380690f26108c08d83d902a20ec22d7c479095b124c2564267846e053427783950a1e099c45a88c9116218a417b872f10d2137c3fd88c10fb2))) (q (ReplayFast.packedGroup 6 0x207e45088248fdb21f440f468991261fb2237c89508dd10be029842e891b0144344444d892a1132227c495089d012e2468427009511be447846e80330064237400f801e11ba00bc01708dd006e4d7801a90a7269c00d48519362006a427c8b90035212e4a7801a9093260400d48379266006a41ac9a30035209e46d801a904b26ac00d481f91ee006a3f6c99b003511a6234801a885f10bc00d44318862006a22fc45f003510b6216801a886710cc00d47b98fda1ee23d2c7ed0f49116e40f845a810b207c04247af903e1eba3d1c81f0f45207640f881c902b215441b47b590aa1ed23ccc8550f311ffe42a87fe8047216c011476790b61d9a3c6c8570f191e2643087888fcf21843f34501904a1402051c825014500be425802e9013212c4244791909620d235fc8530d7d1e3642886be8f13213c35f4585904e1612280c8150a01116e404845a81471e4405140858f1a02123bdc789010900be3bd802e88ab0d0c22a40e5808e0392440c00f167d21b63788a5080af0c1c02b424d892209322c1c42b0b05020621680808ea312643a8486b871e2cda42cc433147913de1e984f6824b17d4092483d8c7e2d0a41dc5cf1021000e183800282870bfc0a147fb8bf22bba3f2c33f156919ae2f28a1c840701241014585885616122a2c4910cd5112e2478544887f109421f404b8096112a24fc48b093d03b602380ec8fb7126454e4445885a1112036c04d00d901ae026806a8957124c25540ff809e03fa080c04f02011a261508a6a8437014410d421980a20862341c4990d05085e0288216843b014410e44b9886212e2221c42d0885111e21684468d031264340468589321a12343c4990d0d156e24b855a889b10bc22644d989321a22227c42f089d02f61528b9280b7016c05e84d88faf0f7c21047658afa16e226cc4ed15b6147c26c896a86d715342b940bd8fbe0e6c05e83d3083d02f602d80bd09da254438382f7026e2b6a12fc36b0109001e00387d70f2d04de28f8b16817b1f7c3ed881680b7016c3fd87e500b61f7c1d3801d0eca107c1d383db07ba053403b815b02be02f406f8137001a00f4236825e8fcb016c3f287fb89de22f23f2c05b0fca13bc45847e580b61f7c1d387e50692108a3f2c7650ff6016c3ef83a7003a1f9420f47678ece001a3f2c3a70fca2be41f183e100ee056c0af80bd026e037c236800d03da097a3f2c3b305ee1bb41d384ef0ae62334459853d0e0e1f943a68b0b0f7d200e381868d90da1a3454b476580b61f7c1d3801d0eca107a3fdc05b1509097e12f827c8fd7019411d4765874e1d941eb47d38fce218443747cb818e056202dc01d00b6124c24b857109d2273a02dc7df074e2e7c3ef83a700b6107a3cec5e70bd6280220bc5e71595016e3ef801d0f3a0e9c02d87cb15f22ac41d9857b05f21c343f2870d0f7e13b43e78573082e27123cec01d0fbe200c3e58af900b60ecc1d384e912b627f44b982f70e0e0dfc3f287bf0f3a1f4c30c885710c61ca23f2c37f018e130c0ac8ad3023a21a41a887c18ff61faa3cec97306fe256c17b87c10f7e04743e7815910da036c3f2879d069e091c13f480b8bce1c0a401c3a70f1d1f664bc8aab12e91f2e02d83b3074e021c03b8b8702b6031c06d811d026e142c27485730f83256c4b982f70e1a0dfc3df83510f9e099e43687e480b70e9c1ec83d7156201dc5c3805b01b61e3c274879d04ce01dc02d87c104561c0c4d785e7163e28023e0c8ef11ee24245658b1f0bbe24123cec95b134e240c5658b1f0bce27d2057c0af15751e1e2c581cc8ed303ec19b476580ee016c0af815b007a04b406f4537800e07943b288590f6113fe568833c882f14f427f440f90da29e2169c2e505a6024a1aec25106cd0d36390836684cf12a42bc424d88b619ac401885b1075028626a86d90b81016e1d0815b06ba09f201bc7cb107a1eb200ec0a1003a13bc456850f014200dc00e891500b609343928267068210741d8834d09be24821a6c307122a0d0418f870101ee2baa126c3d309b2244a02dc05b09de22b202dc50f0272016c39282670682108420e8151122e220448e872504ce09344758341069a103c57f89270bd62abc4958a351015103e0798114869b13a4491424d86820b9c16a809301e6044403382350ed20cca02dc91d1102246c43f83b307be0f4c0a6892b1226025438386e705f20dfc569885d10da1f94435874506a21d2c5c4860b052205ac27e80850f0e216c3ce87c1024e0014126401d806e143c00e87df111225f43ec87250a6e0b44170840f15da0d3402d81a3082e2e5a4b4c4df09de230207ec70101fa0cda02dc7250a6e2bb43ec82d105c222241cd840f060e141c29c847909be13bc2bb88c110ee016a207c40f1739222639285370fb20b6c168826705c60b845ce8aed068222240498a1f01e629fc287896894ff1bec2a88ae114431b5c3ae4a1f86820e6c20e448589061214141497d89b213bc45947d98fb2052a453c04f00a2229c37d833c8fb31c9413383410fb210824b4c9690dce136438189790bd623c24b4c4d912f91f6628783d30fb12226008804f0012013407081108fb313642bd40cf8cee1aa200ec037164e1f7c0d783a7143e0b8c16d82e1173a00740678499092e1d7c5d440cf8a5a143c444896915a621a43fd87d90f7e033c45c88ab0bd6) (q (ReplayFast.packedGroup 6 0x19fc1f0875a95930d0c5644c2192d613b44b74c1f8f6a1dea60ec20f0dfe0d0c19a4c1b86721b745564c198bca1c0a60bc6b1101503260648316982b17cc609c58718231b842d24c0f8a62191c3a14c0b8356302a4d0c66d0b1a17024b6c96d0a522682606c5e912d5302e0cd8092981319140f78125050e120601d84810889301e1ca892e97c31b845f04c058dc21cfa601c1a70f1d268629889a082eb0f7c37d841d083605d43ed4b9b8be62e6a600c6730dee1d640c2875a97ff1ba45fec5db0e052fee17b831497f30b7c3534a4b8e12188439449278b9a2f5a417c82f0f0507f61658627124d07ee0fe81fb14952fde17186450b4a169c35681f317eb11dc2224bf38e962a0c195484390861d2a2ccc6230b312f5e51a866510852d7e10083c10de21c1c17b838b15822d7c11087dd10d221cc51287290e561d2c5c48a6514e211d433484f908b5088617b87f914ce1f8c11083fe94432a2c51a44538e161caa110c32504420c52075c6f5040203ac22985ba90230ffc2018bd7077a065454841798c46076c408417582ea05e4510474183b616843a0886497e31874384872897df00cc01e824097db1e0c1e08a5e9443288419b4beb871e0ffa19ec3090dfe084c19e458b8b1616ac2d3864d08892fa65f485a494ff076c53f4be980821112532c2f714c9268e4d1891297cf06ac5f2c2e7084517b63d485ec97c7103c3e74b5f858e0f045af8b0c97c3190439e80810da616925efca8314692f760f581f308d52f6e2c385c497b3038c29e888695c717e45714bd7877e06342004bcf86f22f3a57ac2a115e92f565e9885106bb0c341ae4bd3861e04b41b448018de203544004af58396096216bc2eb05ad20061c483c1113d1ffe17b83c1064d166641585988b6f0c1c57a404b80961ffc40241ff8b7216dc0ff880100952dd60668b7496230d040a68335066e0854588480f83ae0afc3128b52894f0c04181876685cb0b94253880e951f2a3c397467d8cfa1d6a5e8ca8d0d292f3e1c5892e979b0e9c20f4bc9979218b4432ca4710ca1ca2349c729151a1a4a5e5c62303b61ca45318314979318b453c4bc786a202e43d2c34f06a2181c09387a516f92f1629e8b88978719c43544bc1877210040b08350977f0a341264bbd8cde1c6c3ac4bbb85c6016a15ac2b507860ffa5dcc6ff0b1e084c2e04bb790722ed644e88be907313bc5d0476f86f20dfc498463387921d2a22dc63308b620e2291c76f0a452ece0b4835096632cc4442448b891612443494bb18bd223e25d7c4b30dbd039619280e5064d2eb627789e697571a5432f86169753276400c800f002e21425d2c8bf174313d44db4b9f951615cc29e874c973b17bc4db49c9955e27a2315c9c90c552e5e37086410e75273e5c989ce857b0af41164b938c8219344eb8019001e005c00d49cf940227443238019001e273a5c2c5e70bde26f25bdc6ed12592d0e43e8804967f08a459ec3b316f5201e1dd8806966f10c421986de963f193c3708742903320642254aeb8e2205bc5754b1782ca059c3a64b0b8922123c3a44429885210ac20746678e220f2c333874a95df197c2e04a9d86e62a7253ac3bb14e92ad61d48ab495db1fc41ff461b876610622bfc61b0afe166a575c3cd0e99210e421869495a31c5431d874295772a9418a462b801e18aa55ac423083a0f745b44849930e212254ecb7907762a72558caa507fd20960078824924b07544924a9d954a100254bc7910fa92a161e183c50ef529fe2be85d30b3529ee326863b136324e44d84a7983ae166a425c9550032003c00b884a905720ac34a4a758e2228d2535c5bf0b8a0aa43424a518196035c51d4a3d853e1a0a13ac27516c928d637786650e95268600789a0943f0ea450ec64900b127f629f8543152117b603085ed0459273e00b881e9363006400b800f106d212600c8017001e21224d1c96d134526ae3f88a2514e11f2e08e87ca934726ac4d149af89a6135402984b3096a006421849ab8e7e016438a87170ca6003a403c2bb100d269e545874a93471cfc02c87150e2e194c4d0c019002e2a6a412c019002e2092315c0190c5503960fe80e48493092452540e583f603924cdc1d716a526062d585a708fe11124bec08705dd253e3788324926723ec47a8a4a92570e8403b827c924f0ae430e8a90922f0e8453a48218eea208247bc6790b1a185a46dc30704a2079c10381cd0d9a0ce419a80f307ca024c03482dd04750b461e9839b068223dc20c82d116d203cc46d48f785b60d1420c48db860e0ccc19b86cb0dfe0d9c1288218917309441a6801891470b8c20f48999132273a450c6c306d1227e17b85c7062e28943ee489b8e46143244cc4e1139522564a884f51161223e4478a7b1175223e27184f511812226444888d918613d44dd488989e613c445d488789a6135437e844e91070c3c186846890fb0bec17e876a90f304ac1f3836490ef0c1c1f488618e3e0d9a42dc39b05a20b8442a4857920a188c484485587ae024c09583648f630c341b645c785ee0c9a2e1c5c30d9a171a315c017106907965c2876b0f62201431581e483ef0a0c13e86390c8a006400781f680af0e8402b401b9146006a429c89f10a521464528850909f21dc427484b910e212a424c88d109120de4418836906b22644d04827913620d2412c879104d) (ReplayFast.packedGroup 6 0x4c40b830d04a20e8438f8367160e09e443b800d059227246508283015e02cc2ef8acb12ae13a44ad852f0af127262ef8cb2902f28442f589c9102e2e8c508c3a100260034164825104f2326c50881e7120a33044864a118742004c00682c904a209e464d82851942280c5088cc18bbe2aba65fc79d141e21dc6544cbd959624b265dca05193e265a65cca2514b229843938cb7818e143c0af4cb5928a283c1c5870714ba0ffa659cacb12c532c63c5895c882f280c20b8962995f179c5574cad8716253213cc013001a0b241d0807d04f222e2104c209065104fe0098b8f05ba04fa655c28304fa18640e7859a994f329c52b8906994f329c5ff8942994f076c6534ae992122ba44a24ae799362b9a653cbff13fd2b9e65283e90bae2b9c2eb8bff194d32a65658960994f2b2c4af4ca58bae311264fcc2919261fca5ebcbd7132e327c4a44c4582e21c0a5ebc707146a2f5c43782c70f3630fc4c74b5f91da24144858909121a241c62288f293ab05e44c849ad93aa283c4a289ad16be264a0bcc931131e253459c8178994727fc4a18a6112bd2d7e5038b5f12c1249e4828909121a249c4834c9b83d6326c1424c9f98521fbc3f88a8b0f3605e45028b6d8e0e28d2504c38b0e5e21a4533831505ee2db44ae472d94121cb44a0892d11da2d4c4a1472d87160ffc39687f09413242c4b18a0316a62822495c30d04a20e841b3836d02fa09e4009800d05920b4c49581f6993718f464f493f93ea240c49f895b131a0e2c64d427984a2004c00682c907420c3403e807700320f5c58385910f621c840be805707ee2ebc15582790c2d24ae1288013001a0b241d0830d03ce2e3c495807d003216443d88baf02fa024a650c6530c7e00620fbc2830c9607da64fc651003131161c58c4498eb0a7464f45d798ea32844ff85d7140132862e985e3140d31d648289090b9a241a59cc2f718ea2ce264fc85b07ed327631185a08423070c0e582111256215264dc3ff154a299264cc73d09061cfa64bc6af0e5132561e4894e9607289452c809b062d27f6068887c85930e84097872311062c0a15bc2c9056e27f2649c5eb105a166c358822a90c30f644304c918cca20aa647c6d718853236355847b0d4d322e02d89569077291c41d4c89945e218c56c4c87817e255a642c12f02b5320e31b8058852f1d3414b8748969b1c6c5a64c8192b631fe278895098fb172c35347b18e421ec263dc6350b4d31e6127827c869b183c1a64c77835601cc0af4b8d8c6e1cf23f0c54d02a712d40a94519940a0f044ae41d98a321cba0e8c1d903a21daa3c8c6430c6a2ea23c2c341066d16763c2819686530c342c781e7171903ae0ed857d05ee1bd410083290fba1f843cd877d0f2203ac2ce4c758fc620c23ffc6f10ffd2bbe0fc8aee98e7192c31c8ba89137094c31c866d0c2d109e097889a8097109c0254c0985be30222c5c6e10b15236e00988da8cbb125424c85c28cab1954231865c81d717740754271871609c20fdc04903f527f624789fc8097123c02540f9802203e20bcc5d702f1162e006858a97ab0e845ea48db8686236a42ac39d10a924ce43d893291730c3445c4ab998a22ae246fc5f511bd01ae19f806a96ff0e145bf4c078706301a5bac2f916e914fe16e853e96371be458d4b518e022d425adc58716b52b8e3708ae296b31c045ac4c158c823052568c6e115a12e4e31d8b9291ef1c6c47b4c278e42309a227c053089d31c62eb82c7045131be281855a8f531ea418a4b0f944a2c3a636c6c10d9a2602635c25306d91d061b983b5113d1a5e31f873c8ba3298c3974439810e01a4139c1010231078e21c81e30b3909c6311874084db15f42e8859a80eb01d40058041006a09c4136827306d202d424481470265027e04f809d0d2d31a636686c10b4d1fae10786ff17b515061e98307066914fe0f687ea8097150429f804a98c3188c3128c61128d2f6e2fa8bda98cf18ec39e406b8fca082c16a806b006a08f2226c053089901ae044806b0fc903f60a680fd01250906617806b04813196183820b07ca0cd2631c3ab0a620162630c3a9121d317e0ef86251879019617380650489317620d841d05aa302a62dc58f04121702224c5d10afa112262cc33903020cd262bc71f07d21d6a5b0c62503be2d8461e4c5591c60e9c4904c5380e60552628c04f00a20ce2178c23d185e0bc2627c62310ca30fa626c23d006a090a625c6290f052a3631185170d2a2a343934c4983e20912493c7070c46249a623c9890586247a622c623105e30fa20cc419055a302a026c04d00a2090a621c3e1188319dc3ad4c3f8c4630f62be85cd0b3503e6185814d01f2024a61dc499092e1d6207cc0f9066d30e6370864101021cf436985ac986f152461ac71d0eb930ce2c6866d0b9101b6036811880670454019811898630c242174c2f847a02ac1204c2d81aa033445f4c2b872e0e244ca451b8e0e146a5acc30b16b1237e2c381f103d210bc2e2472d944a296418a86b90e59209646f882498530e2c55ec2c707fd0cce55e8332984f1c643918ba8975f0a8c15381cc966f1c7437c8bae91ab125424b84990df2235426d446f87020d42188c019002e003c2378311166d0cee1a282e705aa053404980f30675308e5b58ad88a2b1bdc61144538a2a114a612c6eb0e052c4637f8b109847)))) (q (q (ReplayFast.packedGroup 6 0x326c186821105e6025448288f310b6218408e827d121a241c0e780e4812b0e8413c82510026003416480190f6204ac09f863904220bcc2398c9b02f20252239c3a100260034164825104f2326c2eb85e3023a263a0bcc3a1039e09f442d898f03b624c204ac2f3042218641d08013001a0b2445c83b3082e094413c8c9b012a24c40bd899117ae21dc0bc409585e6004c00682c9003218641d0827904a222e41d98601082e326c18681bb10b6218408e83d3012a0f5a21dc95f12ca039661f8707144220a204ac095128225744ff8a0514d21c1c5ef4095835602540728c3d069716844f18437137d03964148a8b01ca250c5b6894881cb20c453388290656257c5058ca30e0e0392195ca8b149a29a45b6896485e70844009800d0592006431c8619074209e412887b1025604fc45c83b3193628044c9890910b604741e9827d0bae281c4b081cf0afa251459c859a8423004c00682c9003218e41d0827904a21ec4095813f042224241d08013001a0b24128827919361e744a28cbf02f61d1c62242118026003416480190c720e8413c82510f6204ac09f88b90b22326c20b8211043707340bd88ec839b241448381cd039e30fc47688310716299c62786b9062907361d98251061a09f40e68baf055e086c43b892684230844009800d0592006431c83a104f209443d8812b027e2b9c45c421184220d2c179432386561acc19142f382f605bc496421182f60e84009800d0592094413c8c9b128105ee0b7811d0b1e105c1d08013001a0b24128827919360c340bd82f3039e076c142898f12ba18641c582f704220ecc28c871f06b90bce0dd830d07420944009800d059209e464d8417023a05bc0bd82f304e210ea223c7d5145e291c4318b2c84e31e74565896112ba0e2c13886231412324c239886309121ca221dc3a100260034164825104f2326c08e898f02f60bcc4c9816f129a0d2e2f18aca85e70474104841704f20944009800d05920e8449581f70e420abc16980190256192c1b28285076602bc0e7815502b6031c179833d803a2622179c38b15620c720bdc11d041205bc1d08013001a0b2412882791936105c47f88f311de0e2c17b817b125607dc390871f055e00644868b0d0c961fc4587828482f70bdc1c5820910f623d447d858f04a20c340dd801310ae24240bd890d0e3e0d9c1d98b07012a08440e783150f9e28bc52687f310c60ffc20087290e5e2fc464b82b90e1614742e381631521084613e81cd055e07e41ff87ef0fe2293452c8c97064905ee17b838b0e0e0f043788bed0f0621744348a4d15161fe453387ff064a1d2c58b83ff148a0c5405b8295059600a4499416f8742094443c801302f60b4c186858f0426073413b82af001a0b2413c8c9b039e1bfc43b811d0412105c39286e30bfe2ee42e2829f141e1f6c22682f314222dbc05986df076613342bb8211067a0d2c311855702dd0d2e4f2899313f2145c65a433d93c213a44fa42119282251447689490bc61c1c223417b861a094410986ff074221dc08e820900260034164827919360a0c0fb817b089a17fc5dc875114220aac19e833501ee0d2a0bdc25104f20e84009800d0592163c109820903ee326c37f85ff0b8905be48288ff11e6242448688f9071620bc0bd41098dfe084c00a833d066a042407f411d84f20944009800d05920e8400a885b042204741e982d11172037c242815e823b094400984170412216c10883fb023a23fc02d88ec823b05bc186825104f20e84009800d0592326c20b820910b607dc108886107f604744a08949125a178c0fdc6f10e050476009811d191505be1d08013001a0b24128885b041209e40fb8c9b1212258408ec79d1595039608e82f70bc6031c0af850f04fa073c14186190e4e32e443187dd108a21bc416848b193a32ac212802b0d622a540728327119a02dc3a6816f03f5047617b85e3018e055408e815f0a1e09f40e782830c3204e408187271972218c43387dd108a20b42458c9d1956109401586b10d762a545988327016e03643b981fb087605bc2808b7c89d723fc2f389e0856f21bc3a542118742004c00682c904a2216c104827903ee326c108830d10c2105c0d781a718160f54156835d1172197c3828471108e223415b88ff09d622aa15bc27d039e0a0c30c8a5110ea231446688bf116e178c28b8a8d0e4e21744318a8b105a15fc65582b70d621d22528c4eb13d227844c2c5e3155d211e58e89e49087178c128838b193e0ecc1ae87050e522f2c43186bd105a32aa223c93b0c46003449a844702f600644168721108e2eaa2abc8770bc6188c3908b6f0c2e0ecc32f8cbb0d2a1c1c42288430f36155a4bfc25104f20e841418013001a0b2400c88b911ee31d2244c5e30c461c1435a870b0e120d9c2cd83b31062327c5338989111626144bf894d14a22982223c93b0c46111c49a848902f6143c5674c918bc6324453f4ca18906056a54ac6bd0d620c92508c7210e3e1a12507c29f0d09205e5948a9514d1105e009800d0592205c20b8ca118e6283220bc8170742004c00682c904a209e464d82850506079c507890b141a0b4c43c8416941f0944009827907420a140f3800d0592326c38c892b12121e746548877155e283a40bc3a100260034164825104f2326c18688170e3e21dc1b383ed027e284465889049423) (q (ReplayFast.packedGroup 6 0x161c46f8881048116862c38ad114d5166e05680b304850c4e18983148b231634390889a8aff12cc21345598d6218942f18a788aaf1acc3d4822c8a431acc28ccabb0805140635786b307162f2a273c3bb09cd05e61838338812305e404844e786e6100226dc375099b0ed41ff44a181aa2de224cc701060e2d2a24bc387142512562f4870289270b6c02d448b8d220ffa244c5d5155d11ee2e58aae8123024438185e9136911ce313872e88cf01e40ae44658c4e1176290872e887718a4394441993fa0c721fec07901ba057a0e6c1d11009072e0e5821681231264249809113ae0734352435f8bb21c0a1aec5ef155d0d2e2ed8aca863303bc19c42f383aa0c7210dc701169d084629783a500b106560ca877483cf0bfc64a40918122073654f8179892a125c24c86e50dce1ba437686eb13b6274c4aa89cb0ebe0bcc46a86d3066217220b7c6e7145102460b781cd13a2179c10f89d7092a024424b849903ce276c0bc89d31706197437b86d30db2163c3b182170662136c61289ca83cf05bc0e68caf13a107360b7861913ae125423284990c8a2e4c48e89d9039a261c15d838f03ce276c0dd8bff12aa274c37f8ba683cf12545cd821a839b073424a849917fa274c2c385bf0dfa272c2728899117a06d4367417b87161e0a0b7c9d711fa05bc0bd8645042227420bdc9d702de23f416f817b0932124c54f86aa82f71ba4376817a82df05bc47e41cd892a1b9c37489db1736274a0e4c2c1152105ee4e9820f12a905be4eb8493093207244c382e902f61aac4e885f702dd07264eb81e7123a18642328467063227444e78791071e17e42ac82af092a07244ed8b9b0399072637381bb0e06255410781c913a50c6648e846708ba164c32d8319069624e218cc9db06321bdc0b7434b83f21b9c51489d30bee083c2ac8955055e21b2195c2f70782253a0f3c9d703ce07360e689d286331c4c61d42f38df630ea164ca67102509e61fe859a84e320ec3ea421b97fe274a108ca5513a6079e2fb865c839b1ba438181c98bb226d20ddcb0d14b61e0a0bdc5f905d215620bcc5d314ad05be52a89d2827f076c1fe8a7e821f317c0ef83fc81cb189462f85cd1055037e62c8c65012502561c78517151d012e025817b04120e84009800d0592094413c8c9b012a026e4a085e711d90256025817b02de32f2025c3a10026094413c8095009621e404d82d30c960a0a04dc3a104f209440258879027e21dc009800d0592326c652404b812a118c20b83a100260034164825104f2326c186804b10b621845c7828304fa121430c864b039e1a0406f83b307ae06ac0af80c70136258421d895c8137026c2eb80e5128228044ff82f706320cac3e740e581ca25144a189490cca30f437a8707134e20a2072ca610f9e1f545268a4714d20d2a06fc251074209e4009885b04fa070c04a828308f61214006801508320ab442a8c0b016a057c08780de8137243448288ff120e23bc48488ed0e0e1bbc2be8c3d05ee20a4418882d081e299c4318727097e2b1a025c095082e0e84009800d0592094413c8c9b0096026c07280af02f2079c09f8285025632820bcc01301360e8413c800d0592094464d8417012a012c07280af055e0ecc47988ef03760b4c095817902a906ee47788f30742039415783b304a224240e681c9050a120c0af8179818e23b41c583ff023b2a9452240e584a22e3c141827d11e6192c0e481cd1211026e0258095082e1c941d08013001a0b24128827919360d741b2871f025604fc47988ef121a0f0404d828304fa192c0e78b5e81370abc16989268097105c12883a10026026c072804b06ba0d9438f812b05a626b2072c09b012a105c1d08013001a0b24128827919360c340dd828304fa192c0e7899304e22512025c09b043e02541d08013001a0b24128827919360abc02582850c32192c5008a0712c22ba45a9404b802602bc15783b30136087c04a8471082e0e8400682c904a209e464d81cf043624ac382871f06be056c0aa850f0a5a031c49f804b1262263c4c8894d05ee1282025c21f0e4a1cb40728943125a24ec4a089490c3e012a072c38b16062bb2025c6ef0afa174c1008b290f7620cc54585bb0e9a139c025409b8742004c00682c904a209e464d809b043e1a2c2eb8ca681370e84009800d0592094413c8c9b082e026c141861901ca0b1c0bc8843071625744ff820105ee1ea463840e5843e1a2c2eb898f132225344ea8c3d0afa080437a83b310520d74419871f0b7219944cb409b8742004c00682c904a209e464d8417055e05e404d835d0e3e03944c78991132e188c64840e5882e0e840098279001a0b241288c9b055e05e4345830d037609c204dc2af02f20ecc05789d5071630a43f88a2514b20c5418e8cb70135025620b83a100260034164825104f2326c00c88b90b221ec439083b3025604fc04a82850506185c0e782af10b60b4c14e865f01ca04742eb868710ee086c10889d48437281c4b08a01102e2512108c179071630a43f887f5144a202418a869505ee188c4ae41799282250c496862316a5047604a82510742004c00682c900321ec4095816f12fd039612883a10026003416480190f6204ac13c809505060b4c42d813f0b2222e420b8c9b11e6086c4844095874209e41288013001a0b2400c87b1025604fc45c83b3082e) (ReplayFast.packedGroup 6 0x21641a081750a2a20a41d4891508420cec17780ab120203dc08c4165911224cc3728a1901ee05941688343041e2d6419c86db06120dac2b883430ab2083c49986ed0dce1b941b489df1376214c4fa8009086e0fc4358853f03be248a2b8c5cb01be21e22acc4e912a90dae36486db041e220443b42d1804a240c012805282cb222450c80f7004a24e4481805389d223fa012c165004a014c49988a507f61bb441c8a371162258c0da836b003a255a0b2c0531266229437283df176e0d0416880f702ca2a1a168c05312660f7c37588a5004a2edc1a08829036a1084493841d05a21abc35989f313e2277409b8c550c521dfc538402580a624cc45286ed10721b940128a37116215340da88d50aee15cc33c84790a4a212a012c053114a24cc38980250dd620e435983df10b22a1c4f888c113da0d040da817503b620a43a88371062a156449042d1868220a41b882d1083a03dc4a742d193e6226c1cb839511c624840d382d089ef0f7c1fd837106fe0e5c1ca88b3115222b438f830709ee000c453812b0f4e1cb402d88be8aaf00fc2d5455387522a9a0bac3df068220a40ba4501801e0064427405380a6017e4c184ed1311014e4528bb712661bb437386af0d661b9437789710a9a16e4029805f12c625740ed8501062a2584517867310aa218c2a9871b0e56212c28784a30add017e49989710a9a157407b8aad0dba1b5442a805f03b613fe4f082c789da26f2029c6e50dce1bb44998bb70dde22944b885b9190e161c372893312e21f842a6855d01ee2ab426986dd0d8e1b54029885500be073c2eb861f09fe0ecc1638557157a26722abc6af0d661fc45128a59062e130c276872b13850b1e41586af13ce27941638c290aae15c22ebc67f07de1d8a2b8c5d70d5e15c424d88b50d32044c30c80e1007e16b22ebc6af035215c424d88b50d32044c30c80dd17ea16b202fc6b30dca0c5402f87d5145e1df43f9882b09da27041638b3f1579017e41589e7138e267c44b89b700be27922dcc5d701ee16e2377c8a5176e24cc37686e50e2625c42a687590cf219fc377804f01ee187c1b585250a56212a377c54d155a134c25980530c3e0dac295800f0ddd25c637589dd0dd6259e27689b8906313c44c145b990620e2c2dc495b8a62003a452cb2712b516e63b785b90b9a22941f48bd500ae259606e8063034a044a4adc9df12ab13c44db494f8682245410a8ab6927f0d0c10788e117b604c419c49398686083c19949338dce24ae4e284ed13d1249e42c865d0dae03cc570433b841e0cea2acca490ab124762e484cf0ec5245e5b58728922b06c40cf8092921b17dc5fc45538e3a154c3ac49078dc207bc572484f802e213a47ec115023603d403480928f5b0ef415c83fe8eab069404945578a1e2972290c00f002e006440f429387461cf20b2c6d70daa0cdc3aa84d480bf0e2c16388390d5e1acc18a85570a421f54517805f0efa1fcc431822918521ca45f8829302ca189c12f8a910f5a114c0cb46b78426171222acc5107e21152358c6b10d661ada47dc0dd00c6046a47acc5107e20cd419b821501e6024a472cbd10e5123860338343041e0ccc19c888d17de02bc08848818bea220246dc0670066045c057803d047523661ff8b3d044d22d6357849b015a1a64256861908ee16b2120caf1116901ae19f820f16b217d412088df00d630bc36480fc91ab1c4c3ac48cd889a172245ec4f513051dbe45e876f0716259a45ec8bd132922de45b838906e6235a0bac71302e9226e4f9837f12e10da64ad898d06e220c41c4838b070e0dcc47289fb124625cc1f4830717a608241b48b6f114e214c097805703da226c00748318da61b0c36a87130e3e20c44ca876f12cd22f61b9897a91730dcc54d48b792ce0df446c489b85ba194c48b48998dd21bac4f7488d8db6083c2e28c4d026121e643c8a010bca270243cc5e90bbe26f243bc20f02622f6a42bc3a506d104c61858c30818313bc4ee40258dda1ba437286e1004a215c43b854d150e1d641ef83e307b2257c2c38679109614942598b370a1a030409848778dd61ba43728a3713de0f7c5628c370cf2219a42bc6e10a56215a433c00f002e006441340258a5e0092430c00f03e9216e27889c090b319cc56248578c9a2b7242ac6731635211e27a88f8908713bc4db4447888e0c5241dc0190d1120c61c583730bae25ec58083070dbd20be1d68b1e905717bc2f589c082eb05d45624829809e0144199481793be14bc47048098a5218aa3fac0c10a19037e33985c08123024406f404b8122012a3ddc091139907de04881f6882f024420b433b81220cea3d8c09118b91ea60488c388623024418840f9812203e207ec09101f91e9e0488c0a8f3b02445f0477381222c4216bc09105ad1d460488ab4801f024400740178122005a396c09116d11c9e04888da8ddf02444d746d98122216a367c09110a90066048801885a30244168414d81220532057c091015d0fc604883f08d770244583468181222be222ac09108a90b4e04882d28ccb024455c465d81222bfa040c0910101196e04888588c3f024453e45e381221e9a02bc09100ad0f5e04883d68127024404945d7995a258a0c0c18503021352242c07d04fa121401e815e8b9b24a44ca8395122916ee32881f308820f1a2dccc2b11d20e2c46c42418bea))) (q (ReplayFast.packedGroup 6 0xe38c8003060e0bf4473852b0a4a1b84327882504a616241b6817d0c2e030c34386ff0dbd0136381804d0712276c45785d50652250a026c7030b960c1c4eb848b114a274c44e83430baa27bc06a82f1009a0ffc3f889d1165e28941f383e518a20c74049861f039e01a44fc8c2e809b17a41a185cb0e320abc026891907461c9c43c8b1f0c9e07bc2958525078e09fc007801708590bc61a1830707f6098424b87f113a22cbc51283e707ca314418e80930c3e073c03482f113f30cc408c49f7928227d64a189f18b0e241a4f7c343060e229426f89d1165e0f9c1f28c510126187c034811901ee24f24efc009103d14c6370853085fb239c58f88d08197032c17e831693b717ac47649d7878209a41dd89d713b3303438149d7913a0ecc18385e1068612644a7870309be17544f749d38bd62ec2245c48b141a1c0c401c5e91385122e4ce870713a60e2c401870313ae122c0bd480389de0f044e5880304d309a4381480387760ecc38185d50bd227444b5448b9006122a4ebc85d10d22a2c3fc89d58e961a3c1ff45d787f6175a4e9c7030bd224d24b9c38f05862ccc4b949d189be0c1c597889d0686126419a820f13dd27361158a0c9397178448489bb90561c0a401c8030fdd17861158bb10e0502661d085e0808b011404c49b58e022cea4d7c64f0cb6241a4d6c0dd103d20ee00b800f107526ae29783ad00b126a62928824934714bc3cf416782ce167215ac85d10d22a2c3fc82b51711265e1a788898382080a2f0c04b02be056403c812d106d12fe52284bf0e550b164448721002d0ad615a840102ce0b12064c707019221a44b844378bc210da4c8c0690235263636586c10d9a17e4320886515be2472432c6e10bf2190432d85a48ea3036c3a84437886e188c4328c9c930f1b3430b497f889e09bc4dc4973871e312a4b8c3911481257e320865b15c5256e289872a929f1bfc5ae4933949a2a2c0f38aef0e95248e145828d17e521660f98858845b1914356406180c217bc11641c5854a0712298c531124524a639f8719134510ae21584250b3e26a2493c2a509b115fe294857e924719343a1489b8a6214a4424479f8e321e7a0e4ca4b03911ffe52c8a4b0ffd012628f80488fff289458183170a262d0a35fc719074a226a35bcb970d6e305213fc63f04a609fa329c529190916d629886530e85160e537862d0ba1103e381832b8b9616aa15bc5ef1389079638382f7026e0e2c1e082b7081e1f3c3f7885d17f629143ff817b15e600a406585130a3a07942c181bd0d7e1f8c195440f85ee0f045268a8b081e0cac2da874a92431f3c42e8a4509862bca3ffc3c1080219a40b18b1715061ffa48ecb910889240e6448a6e91c70e2c49d48d585ee04da461c12f0a52119a248c5cf16c5123e248848f0e9d0fd61d283f491730b3c63c417d86ce05f41b648b783260e4420048b5949a2a2c1938bd9171122a627889c281431f7443785c715821d2c07181f90cbe0282453c3ad143905f60be813289a703d4269489b8e7e326439e8529113318dc31543f78e320e9406d830f025a2f4c1b68253049e0fdc0aa815900fa14a400b4889861e04b463580168ecb08043b248818712035408ec11d0801215614a8324905313ac381446781ba119a0b2c0db02c901261c88048832b0354522418d831a0652024ca5f15e5011e02380490645201e38c873e84430e2c1104165861e03c40b247a7870e26ac3d343f782ee0fda3f0c2bb17d50fd609787e085f7005c007868885a3193c149417980f20b420b2c4b502c9036617d82fd01b102360ef831c81172c9c4ef4051841e1bfc2fa88df1591013e027805101160234414817907e91bae007844484f31ae435a827881931fe453380c883a304ac42a40c987121bac0e882fd01911bae15a841908021bac201437786ee201a332cbff11fd02a638080f7022e0454054866490ef1b74098c13116a1217e61385e28eab0e1c29f44f789ee139a334c40107fe0274158859c8b0306643aa42b78b0219a43c482b690b31914169828685271c6414942c587fe1004162859c90ab06640aa48538a52256a04cc0990b39213e008812d10be024a403c8b7125d1f8629481588f4f0e1c15d83fe8eff0e442298a4b0a7e2df40c581910ee914fe15d840286530d0c10786ff071a0ddc487892f06520c1c0bc8c51012203bc29f88368ea3037441b46ef816e0362375c2c5150910660c581910ef507460e8841906291b9627889348d6f11f42dc46b39252251c1c7890e8d6323b41c5890a86eb2bf44978375121d1abe45c88368d2714c403d815e8baf2f3c3b789468b733054320844500822d6a2b8c7190e7914562e285c30b1a283a14bc297049a1d2227bcaa51025127606d80dd10a10da60ea836888871104021436990262a9440342d182be010c298844282e32ecc5e3406b8b1e1ada012c8390dd21bb4012889902e2231c4af80f700d627dc2a6844f09a501ae01286e909d2278a012c6ed190e01ac49986e5004a083c4b8854d176e03dc1a18c1a804b00940bac8f909da23fa035c6ed00d632020b2c12d018901ae50c817512661b9c41c86af0dca0b44107816507be0cfc1998829066a03dc03586db0dae230c46588c5117615c442c84f71192188c24e86930cbe24720bac6ed190224cc38980250dd61b94444816507be) (q (ReplayFast.packedGroup 6 0x16543c483010606097c0418923032e03b43ca87aa84bf027416687c90f9a1ed43d78203032e058c1914037813a1d2c58b828d006d06461ff8401013a1b9c56c82b110ba29345458047091e09a2013caaf0bca009c1c884be804f097c2ae83ff080206440c589c30dce1c1c304802710ba0a344d3425f8fe2296430489c2804f1b9c30484df10ba29345458047091e2e2412f80271036115c22544bf8712251a257c4af097d182638389708bc3144c14b80830499009e383804f0dce0e444b8885d0e06173c02480268253237409489188b0b18dc4d444af858e12bc37387030b9e179c2f284df165e23e41a185e50b9e172c33589bf137203dc5ac8acd0dfe1a222a2c6e70e0613de2f28934806f0b3401b8196898f30644e144af8dce12ba25fc6e7097d12be25788c4897b12f427f40998d6609842eb89470722026225fcc1912a10a5e585802310320a5a04cc90f11a606a40258751013112f61e083bb076612c455785e512d6254418385cf0bce17944df8c1d11f112c637384af983222ea253c6e7183226da250c6bd0b3d1166161890887ef2a943aa43e5936e013c4e043a38a220dde318862116f908160ef820485e321bc5c4418f831e033454e42b38de224ca14ac0cd0de504760c780cd07120472050c707004a1f3c5128a8b178a0282102c62d184506fe2c48c7a80d70d0c1f383e505ae187c049806917160462020c5870be62d6c2d2806b008210b20bcc38b004a1fc43ee886f161a1004561809d051609a20b3c2f70e0e009425788b50f9e217425f41418a5a003a094c6491355034e38883c1004a2fec27b87cf03122e7a042c5d90b9e26f2024c2ff149a099c54581e70e8a1d2c14a860b024e15143dc8840804f1c1c452855d009e0e44024851f12e2062c0c8885d10d2218c54587f90f0208143a5874d161a0a3412f808516ce206c3d0883f0a8a1164304844b096228cc18184a70252034c26380270281013e2778002809b151c2bf401f8dce122a001c6e713ae2e8c0bc80030fde29341338a8b09be1c0c0b384ed0baa24d44b58373037d000e0bc804f000622942ae868b13ae122c56d852f0566007c1bb81a90e4e059c557804d05ee0bc4388837309421eb41fb88730f9e1f041d142f185e2244a250c71106e627521fbca8b091e293402383ff08020b2c134c2690b390dde345848b13ae2e8c0bc82b3115622b455785d50bbe231c2f088c4803f0dc41d683ff0802246c489887f12220b2c15c82ff0e2216741bb801e85670984161837507fd05e65d1804f00061a2c4eb848b114a1d1c1fd871902ce227415987ef0fe229345128adb0e062b5c0d4852f074a13b449a82fd01c612841c384bd12320fdc0258b1f02f2207a250c2f70b960e941fd8bfb062e073c0638159022a044c096834700ce21e42c58688856722743a388a50d16122c4eb80030e320fec25081a90a5e0e9455785df0bd2161415989188b0b125c49a44bd874a23ac1fb804b07fa1fb20bcc1a900ce03740f681788943013c56d42b387ee012c58f83fd103d09a60b18b170d720c9a0dfc2ff0e22050c333812715d61edc3b88351017203b2093c2ff0e22265c0f3404f809e1fc451284ed02ce24d406a812682cf000c134412787122912027c00313ae013c06a838907fe10040c5812710e6299c5228268824f0ae4165838901aa000c452855d13ae123c557868f0e9e1d2c35c870f062e1f3c26f8a4d08962cc4410404f809e0e34345848b17462abc476804d82ce243a001c9d7009a000c15987ef0fe21fcc1338a8b144a1f2c25080cb13b21c0c38882f9102629d45bc84bd0bbe1d343a5834f06a21e3433181bf02d613f409387a30b091f2e27689348bc317d44f842f18b9617542ef897713e225d2159c68b13ae0bc424b85e109161c0c2e585e910f22464483858705650e8e5bc87cb06a1007e247891310fe007a178c0030bc21a2c245804f06ea1c0c0b3c5cb0baa177c4fb404f8bc21a2c4eb848b07fe0b0c55785cb0baa21e44fa890e803f1c440b3874c800722742f08343009a1a2c4eb848b114a1d1c1fd871915b62abc0d483a5003e172c2ea800313de2cbc1c382f1009e319406389910125000e1d1868b0bbe17a4001891887470e941d188d08e4f1c9c55744a186e627621bbc7d317810136345804d06ee1fc45128aaf13b217a4250893486ef1d04345848b009a0ddc4eb88a507fe0b0c55785cb0bd221e44d789188e831c0c393c4ed0bd623e20b3c40107fe02740b340a18de202820e4c2b1039111861ca87fe80eb118403a46ff8dfe1d0237ac6ff0e4d024618380908ba71bd42e944558df611521bbc3fb06ed028637e80a083930e3c0e44075810e01d20bcc3ad02f1088601282208b070e542c147918742213a3b2c00911b51d0600488e08e4f17d449f409198a20242379c025113d1a1e1d088c28ca7002442c45d38ba61d922dcc6e10b7111561a1845486771bfc19d464f8dfe23d22eec6d11119042618481088b8f00943a040eb8bba03aa2dac3ad0b6911261d28652803f0c1c00f44178de611221bbc13906ed0b161d082c486d71c6442b43298da20daa17ec0250b8d0b46012822a85431b84168427f843e27aa035c6ff00d5072e3248c72818719043c840578542072a001c7190e4a000c2978417163e030c02b8b8701b626b2061c01113bd) (ReplayFast.packedGroup 6 0x1f7452687e70fde0d441a7840109f6181c2b1813b0a45000638683790dda1c0c2f088690e521cac23a83b505fe0c9c19281050fde1fdc1338351069e05a405c84fb051e070430387a51476008c5488457027604f43d9880d0002080c11585ef044a127c0514105876a0bfc3768325064e1c341bc87290e5611d4266840105161a44112809d020a058c2b187c70b3a114c0e445e1876a0bfc37687f90fc61f042668401064a0d3c5e0828b013a089460f88888b3713b44df459586a228c4394404789de011a2c2c6350c86003a1d1c72b07461ca22bdc5ef094d15c62c38b468a17292c0cb8165100912d658988a482ff142c0bf406583e2019220bc5f70bba253a078c4b501e2135a124c423083606c41eb411f8e220d443a2811f02420922036c03300d909b620b8a5304d915561788314852b1c6c33e40e981d20a522a2c1c3119914ee62f8a49097d111e253894884f3111c13c86bd122d14de38886328a3b1d6c151c2a30c2d141e1ca8902859718a41cc872e82d70f341a8816b0e990ae616582b90b39131e1cf8570897f0be40ef837b06290e360c9838d080512863168ad910d2218c533882d09420c5225dc5cb094d0f2e4c784bb12610a461e5834f05221d2a25ec025101512ee01287d10e05037e37b80de896323cc4988025130617bc3814495804a1252257c53b0e05129e0128702845b17e411644998df617dc584445985761162158c3bd05622faa247c6430d59122e38184738bd226da230c30b0ed1115e1da8b7f14b622da214cad314c61efa20cc1e904790ff60de853687e7100452782fc87cb009455543c586e625e21e1c66f0c2d02960ae80a502b10ebe28581548647009460c430581261aec62043038ce617dc16b859b0d550c0637d809307e219fc3ad42fb8c6e23da178c2f705f2252a166cb93139e18dc500417782ee0fca163c5550eb90ad652f872884ff2b7c3268c1284d3184c1528682849723a429689fa84231c4c38f897a832f14740cb41e58c262bd20cbc6310e5d059e28e847282cb1c2c4ad4141860a092c3a241298e321cf439f8c9913461612069c72118d502060ae815900fa01dc42f404d86e21ac435985f90c8a07bc16f828709022132023c6e7010226ec0268005008e190406987cb0dce03542bd83bb0e222de43e78a2f15161fcc3a583ff0e06197c1578c7c81a7001402380810dc21b9c38c86b704fe1c0a064cbe90b4d020604084ed07c902060268139008e001445283fb0192233c32086e110ca17e44d783af0101032638c8b970a56233c320865b01910136373804d1376011c45280d309da04a2069cadb009a0aec02388a5000a190444e86e7035214bc1088b970e0a034c1ff8b9f0fdd034e1dd835d12d50136023889d009e001445284df09da26e41f288f911ba01344af898d035214bc4b58935039e0b1c0698950809b14bc3708719074a1d0c0268b92819321942fc891c808f011c0bc406b8bb62aba023c047019201ac38386e7113a013c0028593114a15740b3814109be13b44d9889113320ad43c18af30a1e144c28e84c30976065c22d896b0c0a24d417c8be30f7d0506035889d114a0ecc1dd83c109be13b448c88dd137225ac4a88b950742012c0b28307032e141c0a08688832f246446e89b90742012c0d4816507fa1a220b3c047119d01ae023806b019313b447c89b311222664064893480d71c1c02386e7009e22942ae88cf00d61f8426f84ed0fde1fc44cc8a8b14b21d2c3c18af314962ffc31885e080d7229444e8047119e15743e583c3078a0f041dd84df09da26cc448899912d625444dc8197060e03dc38081d505761fc43de8755008a2362023c179008e09a4373848b000a17e444e88a509be13b44dc89190c8a07bc634806b12d624d437384ed1122087c4d9804f1332224c26f89b90e0e157417c813715b606a4163895102ce24840f28048858f0d0c07b8acd022a00cc06d868880d724d4452889d000a17e4449806b12a21b9c448821f13662664383855d02ce23540f28adb137e0e84604406b80d61262023c04702f313b44e1404784d222942ae82c709da05e402342c7858e13b44d942c7913a1b9c00284df09da26e44488999112603dc37a893512fe065c29e82f082f31c1c3738b0b12a62a2c4908936808f254449a87070dce235417b8921085229340238179032f28940cb428d89be259a134c3c107760ecc44e84df09da25ac4a884991371097e12f80d703ba0c7212fc76b10fa074c592419794b21e0c579863109860c740ee84608323144c14b4005800a009a04cc5e5136d009e25389e0800b0b1c0028027195e12c437388a502de02643818adb0b96173c2f284df035214bc4df85730af226e444985470a9e12a425186fd0126083433a89a118b60bea0b7c6e710f21c0a002c00507121512002c4af097a32bc01b816f0dce26cc448893505ee03544408801148a062c3e78a2f09be29343f9832507fe0a2c20c87990f6a03b40028202813323e401bc6e71831009e25784bd195e12c437388a5004e00dc263408384c21aca01bc0370dce122c55785cf07160e3c2eb88d3121e02644a185270a5a16444d840378dce131c373855d0e06179401b87f1144a296457984c3148a24d201bc6e709be1c0c2e78707009e0ffc200809d032200dc439886f0fc6296457987830976))))) (q (q (q (ReplayFast.packedGroup 6 0x1f9e27686888f47107421183dd0e591dfe37c854d09a11d862548680816315cc058856e8db31be42a68bbc8c1314ac02c44c3898626ca2f1c54d0eb117860da8578824f0f24093400987f60022250c39509410a46388829082d71c440b5449387f6124a181c0870605041e1a28106858f0d1416345d386821e8a15dc345057515de0d887608a6f1bc429b41c98de2072209dc33f027515762fc8b208a6b157429a45338aba14ca255c55d0955022e2bb808a8aeb15d404545738ae6022a2b7c56f011515e62bc808a836706cc04541b7836e022a0cec19d011506860d0808a8347068c04545478a8e022a293c52701151496292808a836b06d4045456d8ada022a252c4a5011512a6254808a8ad715ac04545698ad2022a2b3c5670115153e2a7808a8aa31544045454b8a96022a2a4c549011515362a6808a8947128c045452d8a5a022a295c52b011506a60d4808a835b06b4045452f8a5e022a0d7c1af0115165604780870d9d15063318b148a7f0ba420f44c389da271a159ca65152e174a0e6cc4713c9059e1e482b282cb0e2c5128a5901962fec0b2816717e2073220bc39b0db209f2011c38b0046129a167c2dd059e024a083c7730416041c55f42c7882e182215ac71d058d029605285e302b105863868b350b2a0ad40b082b880471c342f08001004621a43ee872b144a130c3df431986160c62082c1050e050ee6129863d05090ede5978540857706c44c84205872a173c2be8204844f305c5e44045857607541ca82f916821e9c3ea8a2f076e0ee43be87f310c6089c29f87bb008a18c43bf47e1872a18b40ef85cf04f11f6e2ed84a68faf176425347d39886024a3e8c3950c5a09c23e6c5f30b0e037a126c395004a1c1c5c4874b14962bcc3c184f908ea09323e4c6490c3e1d6a36fc5870dbd0bce1cb82f28f7b03cc03647bb86fe28aa3d1c7a3033e197233fc6410cfd1ee630f8758858f1a0416380928f6b1c542c686630c2d1ece2fb82e90c6e198c35347b18ee604623d7c58f165e0c2436f437d85f20df418a47ab8df6315a3d1c79908360f6c3b94383873e0e0a20bc41700d205323d0c14d084109ce1ef8272811b0e4c04647998682107421182ed02991e563708c668f1b03cc199478986861c3a3c0c025154108de11b83348a370e5c28d476185ce1d820bec01504a2012c0be465584c21952004c009177504ee004813a84930024124449f8012127a20cc00908310e0e004838284e70024139458180121602249c00909250c16004830486070024181430180120c02040c0090101010600480408677002419d4773801224523b8c00911f91af600486bc8ed300243dd475580121ec207ec00901f91d460048bdc8ceb002433a42d780120b5a397c00911051cb6004872c885b00242164433801210ca234c00908d111ae004846a8863002421846d980121b6222fc00908bd1b3e00486ce8e4f0024443405b8012016a0a6c009029902be00480ae87e300241f846bb80121aea340c0090d010b4e00482d28d5f00243ed465d801219722f1c0090bc50f5e00483d68127002404946218536085a1b1c99d13c90bce28f872e823f0e0408f428790ee03dc1a08032828f0e4c1794129804a1884381407580120e8423c848300f204ac0a3872d090a0a1c511824f06c60d8403a8092803720dc39388a5106a001402780470dc2006c1b8838902521aba393c4f50d1116c633b83e10ebd13662d884d88e4316c451e459b8b62249a134c5b104d115162a2859a8ae315c42cd4417882e166a24cc4990b35037e06f859a86070c0c2cd43018602166a17dc2fb0b3509fe13f859a85670acc2cd40a18142166a020c0410b351c3e4a7859a8dff1fac2cd46b78d6e166a28ac5150b350146028859a8b7316e42cd433b8676166a327c64f0b351bf6544859a86530ca42cd45dd8bba166a37bc90d0b351bd649c859a8d7b1bd42cd46b9919a166a084c1090b3516862d0859a8b2316442cd42098412166a359cc330b351a5e46f859a8d0726842cd467f96b6166a33ecc150b3519ee600859a8cf32e6c2cd46758ee6166a339c5b113d50496092859a842b08542cd420d841a166a2dec5bd0b35084e109859a8cdb19d42cd466b8cfe166a333c6790b35198e336859a8cb719ec2cd458f8b1e166a107c20f0b35192637b859a8c671bf42cd45f78bee166a2fac5f50b3517f62d885fc891b16c424642198b62086210ec5b1043917262e4859a8b87170c2cd45c18b82166a2e2c5c50b3516fe2df859a8c4316c450a461f8ce6166a2c6c58d0b35161e2c3859a8bf716c42fd444f8b62113a304ca1b0b3517ce2f9859a84e30bdc53681df04e1181617485f90d59004e20f841d05b60d22008c14706c900260098009002220d4276889284930d141cf8249083a0b9c1eb44a183be12822cdc59b13c5070638681c089b30aac26c456387521a5a24fc423083a0b841eb445785f20dfc18a4419883a1064211443b82560daa20cc2ed07ad076e0ed83950c5a179c13c4383868a0922147c3ab180509ce19f82e90fae1bec3c98915191e1152112c0671891080e103841883931c4454941c1870610ea024c6ed0e1a0f2438185e70092217456c413d810e02ac139413b884610741ee87ba8147064c1c4840280471c341bc83b505fe1bb438185e110d21cac39484750002) (q (ReplayFast.packedGroup 6 0x2cbc1a181310f1226d419c83df01de0cbc2c785450d0a11b4308855b09721ebc3718a170ef61ce4093477b942e15ca197c20f068604c44da878907be2cbc19c80ef0c9e022419d82c7065e00f40d8834302350cbe23584330d0a1ae2098c64f03620d0c36e832f01ee044401e8130865f0c2418586db0c9e06c4044833b058e083c59783430d721dec1ef832f0d0a044401e846a8ef71e4c327c3430cea053418583090dea03dc327811b007a19ee34484e3104d193e07b8a170369142e1a1823b020e01a43d041a18366068404940cb94b2032c28541778df2130c3ac80b102ee15ca2d0c6c10eb21d740bbc3f10d760aac0bb459f8e3e0e8406d8bd30d760fac1f681a50f2109960fc85cb0cbe16cc319826489cf1b84002449f89520f5a243c48702b1126616c83450bee083411e44878256197216ac2d50ee50f3e0da8420824f0cfc09d812703461da420d42798c5a09e21dbc33f041e0eda1ddc4a900d202d4356848700fd0c0e25184448603191437b427983be09e2132c5870b81097e0128b7681fb1c040a683cf01f900b62fb820f0d0500ae016802b0639032e065825e831f25bc011c3370046009e49d802713c901462398aae808b1af40778050804f0094245402392aa24ec17c8897133e063c4f3802713d2187c011895704ca20e4022891f0b3e152418083030e36128c3154045843e009444b899f008a07e43e68828860716843de859e8603187c49d867b0f920c041d984a90f4e127c48f85a10d51099647f8ba50932083c1a186db0606193a013c18f13ce1c34345893b004a225c4cf83db077623fc011895704ca1d2c32f80fb004d09961dd870d06e60be4439886f0ff21f0452c83ff09ce1d145e087bb013a0a241328734831f24ec39287c713d20f6c3bd88ff102e14ac29287750bee063c382858d000a1b8406447c78c92187c38987590a9a1f0e4ee84e3136d1ef62a8879c866f24ec19b84a68d4b06b404944778b4a11dc35241d986ee07623dbc54906351dd6292852b0c55181e0d1854f011513f614e8299130e0a5222dc57308f2022a225c52b0e75049e0a681b70275048e17f8711024e0d443db84fd103a112a090c12102461dd21c2c3b50dda0bfc38687ef0fe2099c52c834f070a1cac5508acb0c0e11d42e7845a870b0e1422941c5838a0a0a3dcc39116a91e963738b888f3b0b4c3544799834606dc049477b93ce1d343b5cba100091d360628b968e4720e400247058c8e2262024ca5500911ade254808a8cfb0e740d7841e8c17138c4ee45a18c9618e4315459f8ebe1bec1f88759177a0b9438e862a89871be42a6875c893f0b4c16b891f0f4e23fa238cbfb0faa28bc52388631656167a230c39b093e106c0db83d681f72cbc07d444781ea024a21fc4750c06116a216c4e513b90f6e5ce8aae814b1c8c09780a4878b1494295801a86eb031437086b6856f0adc2234369810e1ef215fc0cd057d0c6e32487b884eb10fc3fe847a83eb1f0c39e41358ed61182062c42d16921c64062813503ea07a40f5805f06ea011c49d896f11fe0da448f41358e2a1c5c5a480c50036168436986e1088204d20fac1f5018a017a0fac0c509762d2438a8717003611c42d0842d0e321c141ed831b043e0f140fa85f30cfa09d43ce431b8dce073c18d82f907760dcc40980470f9e28bc4cf88ff04ce2a2c3f981ef069e0d443a6874b07fe13f43058c47177d059626181648047130c011416189860582082c4c30209011626180448747130c1d140018986000215cc4c30571142e261850a823f130c08f437789860dda3bac4c314751cd626187c68cd3130c334418d898606322cec4c30b391cce261881082e3130c0b8473189861e920ffc4c303fd116e261845a8a47130c29146cb89862df223ec4c30ee911ee261880488c3130c3bd41fd898607f21edcb490dce10b438c8bff06360dcc0238703066f17644db431b92de23c402381ef06e903162d08733018a18243988954818b031438a8717085a087c1d4879916921cd45d1831b133a1cd45a48ba306361cd441c84ed09d2178445d431b936e279427a88bf09e2178215dc4a30af105d618a831d05f21ffa062c0c502e904d623d85a4818b1ccc23e8135018a12ea09ac5a10da617e41748b65182103161d5842d039e2d2438c87050d961b4c0628135136e23744a8896b138203545638acb0f021f3c2e58166826b2abc2f48134818b10b40f881e908be03141b1413589da2792062cb4907560dc421681cf0e261c5c38a87190e0a1b2c36a86d7018a0be461040c5867e0cdc1d9814d07ba0f6c09a8685018a03ee10786fc818b28d44398a670636031c06282bb01f6223a19bc461066e03bc44747338e2e1c542d1c7eb0c5511f62d185a10da61ccc4058c1108fa0162405c5f50bf217b2399c5a10e6313a430445a38b42014c30445a18e2e29ec399842d0b461c4c39886cb0c821c5c38a864d002e003c00c842f0b42164c3c089ce885b10b425dc7cb127510b65a487170e2a1b4c37084bb002e0064007842d08f616aa400c0d512ad1ffe4b780d511ad169e047897c89771b4c370864d0976169a1e2c3c511fe1fb65d189e4878b011c02783c5128917b649d878113c9006e42480170032003c00d42bf857e07542f681468bc3128c2f04799803221822e9c5d30f311fae00b8019001e) (ReplayFast.packedGroup 6 0x124c137446f811616bc2b9437786ee09ba1c1c0c50aa5093e127826e849309241c1427d84fa09ba22fc94d009a23ca1bdc37b115d11763968bcc88af08ac4a24455835226241fac01d0ae502ee08c80bb02350f460a6841a8777151c2b94379894a15e2144c5f90191000617f83b506f21c340008401099a02741d1834f17820a2439a43a38dda1fa41338a8110ba0412190c64308ed0b96172826e8637153418d4223963e09ba110c64504dd0806374849082ef15340bb41678e2a1834309873d0d920d9a06fcb85105608042c381f90b96037c1908167099217bc111844d138a170c2e284e10cbe19b4360822113061e6449a83a317ee09ba1d1c7070dda039c438839b85ee0e54189850f0ae5088638386ed07820882190c2010bde0a5e1fa882a8497149c12541678bd617bc1008b8513820fd40fc82010bde179c2f583a3138a1bb40b383bb1371059e0b385ef1371059e10085eb0bde07e44e085871072088c2e586330b82260c45d866d0ee6059c3e784551269059e2f78839040207e445d85eb1382172c2c386330b8219b43b982650bce0e8c4e287070dda088c54581670e961d244b583b307a20c8449a89990dda115c1b8839b062a09bc5178863052d115e4cc86ed08aa28bc4318297114609ba14bc707072a292c189878309f2157c23a829688ab039c1378009136d0fd61ba89c283d707ac13743f18032003c00b842e87cf18a41ca85d101cd0f1e3bb8456877b13bc46243bb8e0e0f0413282218e9621cc1108934874717bc4de87cd138107661c78a4b07461c2c0ec87328183030446043a9936e145c4e14377818a2a9a0f7c1ef04dd092e1bb852b04950dde5d4852f10490ca63148694846f0d141e7420f86521c3a07dc0fb165e083c194823685832fac160838f149619a423e845306ee1174365409f8cbe027a1c2c4f712810e0617f83c90e890dee27a893486771c7c35d876286731c7c1ec875a866713bc45742e385c609ba169c39b04dd067e24d8578810f021c0cf818300d907de16981f685270a4c137433187d60d9a14ec29d0eb50cbe1b883a9021e09ba196c3a904dd0c665ba8c20819b0334046412187021c44237814102410bae0ce86a4858f129c49d4299936e0a6416342d5818a086c29882b710110b1e47f857b12750a6614c8988856f1c543ca429985320d1427a88be85330eac3aa8be70d0227a4278852f043600dc4f042738e22059a137c5a9123d092616a824884b70ef442a40018dda0ed417f87ef149a0c9c3f88a5904ce1c341bc800106a21ca4395816901720e1427d84750e6109162778004848714bc39f423587ea037439742318cce1d8a117ca59148506c60d882ed0169086e0628c04838f03140e34207883a106c0d1865c840716c43cc857481230d0c59785f5041e0c640488697185d071e37086de83871c2433088e482770d0408fc2d1115d01c65d182b680df01c403782ff023d045e3cc8420821b108420d81af0761041e2a485250ae902be30f86b88153138c49a404d8686013438080f7159a02a40578b5101e210c2057c04d0686070c4da844f041d02a60268343038626d4107813b0152043408b80af007a041c12241c3822e013407b8343065a1d9443b413b822e013407b8343023200cc0348877136a082c1078093030a113c137413180d206cc08c4117809a03dc1a1821b0dea1b742278b50822317dc083c6e9153d013649e810713da113402686fe820f0c8c4dc404d8016129a01fca57001701141a185cb0baa17642e789c1130626f407e804d0ff62464005868903e2089417582d7126a03cc1c38117026200fc4db8107078e13a44e285850a960fc461a400b8bb217544e085cf137a0d0c2e5804d0ff62464022898300160c2c0778935070e26dc08389c515c2115416b811701b613a40d983ba809b03f4022898300ce01a4344830b126a11544e2804d03de24641c38106809b01a403380fd0d120c2c22a89c5008a260c10f810706e21ea40264107808e26da07ec3430612081c0f4878704060a6416b82df01e6316419986c107ce06fc12d4045808a04ec07b81070222071c3e184df09da03f2088c107008a04ec07b80ef006a19ea022c04501ee08c2022c11109d2070c1a182390ed2090c0838045036a08bc0f485fb04e608ce11a83cf0ab6140c0a684a90af108be0838343036a046c01e823101de044426f88268387041c117834304161dcc0e183310841070e1a1820b0f6104461a182330fca1dcc0e18111106a03bc08c411184661f940838343007a044407987690126090c19887928387041c1a181c315ee1da411cc3dd0f1908c61a18230824f0be40934233820e08cc4db8239058e00f408880f70c150b1e0838233068620d40e389b50c1508e61a18b590c1508d60da83cf0d6e0532118cabf0f6104461a18abf0ee6044209dc107068608c4034814d0665041e1a18107047204ec08c411f8282047a098c6c10d9a04c209dc13b020e0d0c03482350f4108e609d820b047104ee083813b0686142c3b484070f1908e607983310f26024a083c2d5020d03f61a1806901fa26e2098c55718d9049e1bd8b60808b0d0c107833b008a08ec03380690cea053418583090dea11ac344846908be03dc2718866808b0cec1a1804500d208e42ee8674808b193c0d880870112011419d82c7041e))) (q (ReplayFast.packedGroup 6 0x1e40e8801102aa018c01a836100860d6c13b808281370094378892c8107107c0a04063874201e406e801102be0554284836103a2010c0fb86d1050a105c241800f0972018c04d808302060574495800511e626144c9415d81120a3a04dc0890da2026c557829480c701e406e83a1002205541b0841703a2010c183809300c605061a3811a810701e41d0801101ba05541b0828502be1424241800f0972142c183841704fa0abc30c835b131e257450183510376165c4954043859e07b413e40118b0200440c58043002216040d4808302820d8c0ae82b5060e05a456a896282d31f8425d415d8cda0b020a0c083034e0c1c02184bb035205044a68995131e26240ef851707cd05060d380430976020c2d481a903120b0c17a851903be0ad2041c0430022019c0a080dd0d9207c4029808306c613dc5598570810706a40a0801101ba019c0f88053001e16043688639089e12d450b405380f6110a021c1a9008613a414c40438d92050442983a50dae1d0c182801103120bd40298531181e010a029c3a50282214c10d86c9074a1b5c0a088530e860c140d2819900a5010e1b182c300ce0374252807b08fe010c0e783f70975014e0b4815d094900460a08011060a014c0d2819903120bd4041816902ba0a9453b845907ef0e1c28c43058dae1b242dd85b5001d0a96183809b0ba21c0a0aec6d70da20c12041c011074a05040d480dd0dae1b2436d8531001e14a4097815d007200ec2d585cb094e1b92029c011034e0504364889b0f3d00460d384b1035206640c482f5087a004402983a100f216ba029c0830976014c1fb8a70812b255c47f83c10f4d00460d480111256007c4aa4011834a160436b86d10d76025400882a50eb5025621e81a9028216040c482f508ce020c22c84bb08061fc4512809514e20d8c314890a88cf0e8403c824f03e6119c142849b001d0a0e14f8282887b0c1c2f681a884ab0e8412781f682d3040c002892a828306942c081a903321b440a0816904aa16c4153829b087a12aa2f6c5d10e0613a427545d1804a2dea255c46309561aaa21ec5cb169a10f22d8c6d70da21b6c2e085cb060a10f6557892a85831b4436d820d0bee170212ac2c102d2160412a86d70db6050430b86d1087a083437e865503170e8403c818a812b116420187f1144a29c4485809511fd10f60d382c10b0206940d486d1051e24ac37384b110b6007c38185eb11fd0d464c7838b14050b062c082550dae1b6c0a0861703520c1c31d863718fe216c56b82b589d227820b4c581034a1b440b4829592560a3e35d8294831707b42e841698b02095436b86db0282185c23681a9034e040c0b48585000a20c20b4c1691062007c2f641698c7618dc0028ab3132505062c086710282196a0a7c94d12ae013c4b0414195660d8a008c14f002104f632e83ce80df1be42a6808b0ae616c425484a3056901561c887dd149a29643f782b108021ee40c582c080931edc495402f83be040c27484df09da06d44cc889111f201141a282e912a20f3c21182f7158e0ecc1b887cf0faa1bcc13380e3026204641eb805512d61c4402483510282270c05c8169051e03b456d879700de1d9c21e802e811b035404640bb817604f233dc1a915b510e603480bb087119a616d832d084519862bc8c6f0115196628d8ada874f0e9c56d46578a4a0eea325c3870c95194e2f78aca8ca30e4c0ca464f95560d8a325c39305322b6a1bbc3ad06ed06be0d78ada8a730d144764207836e1ada0ecc1d9040d10fe3c187070e961e9427c843e856b0ad429c46458dce1c1c32f866d0e960ecc08b46438946184a31fc2ab034118f636488a08c7319b410686fc891f128c247461b8cba19f220cc2f7190d07661eb81b7083106360c681d8810f06d432e86a3010e022a119c1b506d219741194467825e167c1d0804b08ce11a22b1c8431175117643a88851116011443d41bf8bf206fa1dec3bd13c10e0e38a856284df0e0c137426188ba09ba0fbc1f704dd0436130810c86030c0413746138f3a09ba2cfc59f04dd1186230826e838b071413745a784c2169a1dcc3b904dd05f60be826e882f105c13741cd84c20732167c2cf04dd18463d1826e824b049413745fb96ae09ba104c20904dd158e2b1826e8b2316441374009801209ba2f1c6f704dd004e009826e8bbb20bc137407580ea09ba116c22d04dd174645c826e8abb15741374081810209ba069c0d304dd1736453826e83cb09840f242a1854209ba2dac5b504dd16ee343826e8b5f194c137446788ce09ba162c2c504dd16a613085cc890b1214137404b809609ba2c7c5bb04dd072e0e5826e8af71d44137455784c224922a9c72d04dd152e50f826e80b7016c13740bd84c202f22a2cb8704dd142e41e826e80ef01dc137407f84c201fa129c25304dd13de130865884f709ec137427784ee09ba266c63f04dd12e631e826e894b098432b407980f209ba128c25104dd0eb61d6826e85b70b6c13742ef84c20bba12cc26104b1095e1308256850b0a141374281850209ba141c28304dd01f603e826e89371944137425d84c209721d8c2610761124e31c826e8923192c13741ed83da09ba0f9c1f304dd0b7616e826e85bf0b7c13742e185c209ba1d3c3a704dd0e861d0826e857b1be42f1405d80ba0af223ec0e301ea0bf43b4861a88ef) (q (ReplayFast.packedGroup 6 0x155c18c87cf0faa20cc545877d00ba139427a82bb0ade26f43cc8409082a14f461086a90e22197c33682a905661d4c2be8335110a0f340ff409b8a561782041c6c90dae1cea03dc5a300c6128c03d852b057606d44238bb480f700e417486ad0d5217dc26c8237176d01d6276862a80c7191c3f58704807300e4041864700f6026c03a82030ec2018a065c9cf015f179441d409b8072020c3238525001e006400b842f08621dfc01a408380ea1c4c01c808309521a04261803515ba018c36085510fa500d601a8774810701d401c80830f32041c2bc80958a561fac3ba408385b2033a03ac713010601d429584a317020aec04a809b0a9a0684447409b8cee0a74354403589be00d204ac0830e2615cc05885a115b9020e3238075807201d403dc54d0a92219c271883a80eb00e43898839176a28b427184ed0eea05dc4ee40638e261d743af86c10d362b7201cc66f00c61d7c01c82070d0100e638980630cde18dc3af81f50eb21b3430b835500e600e403a84dd145901d633787130c6e018c3af81f50eb21b3430b8355029601ce0c7898880c718dc337806300ea0bea031c07b0aa219bc31b80630d520b5c039864880f718542a8866f0c6e018c35482d70e2613f430986d900f602bc02b82130f56095a03dc66f0c6e01d603186a90aa20b5c039c66509be00e2031c5510c6e1c4c2b384a915ba024c36286c10a3900e638982bd12cd00d6292852b10cd00c651280ca80070c3c18680030fce20d2001c55900061b24297879e802304e412540038062000c00880dd00e60e74031841d068a000c01a801101ba0c1c36b86d105ea0d1c1ce80630eba107c49580391276279c47f839503aa0b4418989e50a1e121a01cc4e9060e0c34008839d01ba018c20f86d70da2000c3ae892b007200c401a807500f623b41fa890a80f704e403d824b0ae501ee2e8845703aa0e6c64340758c360b6412c859480e32ec41b140538a0e00744f0403980e20c1c06e8011006a000c01880531256026c23684630dae1b2436d8073073a018c20f80750a66020c0ac8039007604ac1b0865d0c2e103c32a40758022000c01880dd00e60e74031841f08c601d404580b300f60b64256407b80220e7406e8063083e000c04580b3083a0d144858947060e258c186862108c600d436886c90db61b3c04982ef06c2183c35181870d0603244e180e301d6280a03ac307006a000c01880dd0022014c4958073073a018c20e834500ea24ec4ab88ff03aa0e6a03ac0110062000c2b9801d0f9501c6001803100e201ce4988995131213a422a4071861a00d405e80dd0022000c2368463073a018c2ca841d083e0d1432e829f05de31dc0598533011500c6001801101ba1b5c368810300e2001401840718ab201cc293852d001e0c1c01a807109761b24001801101ba1b5c36882f500ea00c6018892a80eb0fec2d48047021602540f881be80e70c1c01a807109761b2436e80030022037436886db0206109c041807b007200ec039800f00ea16b431a860d0676042c49540758dba109c041807b001e01cc25d86d70da20014495807504620cec337812880e31b242ac86d7074a090a029c6d70da200c603a875c80070c1c0388035000612ec06e801100a601d4089803102020fec2d486d713ce278413c87d10bbe1f241b140318976014c012803106c6122c080c4e90a9a0a32018c30700e20fec02981130022037436486db00620402089c95709d2137c2a6895882031b5c36d811302be055428183610201044e36b86db06b20d5c0ab850302031614080844107861baa080c6c90db62c142d24031806200e401d811b0b5617e41a3405380060c1c03883fb006a12ec2d4801101ba1b2417a86db020624ac080835902160014023809503e217e40338053037e16ac007803b0a06055a085c3fb0b520d8c161801f07f6053c4f386290375040649583fb0b52011c08089e713ca255c1e08972820303740818005008e02540f885f900ce014c0df85ab001e00ec1d740038022037436b86c9074a08d4349800f171a01c41d2810306c60404495800312560b54002410181ba004411a83a50d26003c03a814080e300d400880dd060e1b2417a86db00be0e740ae85590202018c085815902be04ac01c803b0c361e7c495809b06c601c408988ed0a0e1c0c19589048227026c115407180e2242a085c0dd0022017c0318101061a1564183815d073a1b4436d852f0a4e159c089855b02d2133c085867d03060624049829f05362acc2e441899256026c04482170e06172c2ea851483072514506801d13c9018e1ce806307ad042e1ce865d03b2107c08583d700e606c20b4c3071256026c36e86d10db6135c4b2844f07ae024c33e829f05362a7c2e0411381ba060c0e88031022504062ac805f0022037418783070da201d42a68551020219f419c829f12ca024a0aec34500ce046a0a0c6d70d92165c39e408382be0d640ab40758d760d4c031c35b18a500d601a8305099a1b241494035874201e406e81d1002205541b08307006a057c1ad806304c224c419e899480c7024c03c804307f60d1c47d403580c607cc1d0807901ba00440af81550a120d840e8804306b61b5c3688035001e121403a829f0eb6040c4958005096100d600880dd074201e40aa8361006a1b5c36d82830c2d00d618383a101ba) (ReplayFast.packedGroup 6 0x255c1e080230d1e1a443a58afb02f5008e1e087070dce2c340dd868d0fdd001e4f38007005e009a003c9e7000e008c4b783a505aa13cc002400795b613cc00280d113ce008c4b7811311fe2ed4150838d0fde2a2c00386e712761c0c2708561009a27744ab83c110da09943a74007800e034400289e113ce24ec05183e506c50346157811311fe279c011896f0e321d1c1fd86e10542073401786410bf21afc3a686ad0d4e11e429a846d0a1203440f481f1017a1cbc1b784d90b710346370871915c619fc36d859b09b20dba003c9e7155e001c4f080050bbe0d8c051c4f3005d001e4f380070c8200e601c8aae800f279c3708aaf000e00bc01cc47306c5001e49d811311fe279c011896f0e32267c44b82930e761cf4325850f074a13cc56d8bb50326028c3f887f709c22894411804d0aca255c01c854307820fcc5fd80b701a203b40e9800682271b9c3a380af0e05042e2a6892a82131c343f7885d08020ffc39587bb057214440fe410185d201ea078c6d716e103ae0af8ada81bf19b415385c28197053420384a90d59030e16680c3141902be2f780cb130617bc49a85ef0bd627042f780df005e270c4958839015e22ea06fc5ef147d033e01789c28197176c2f385ef01961c9414b89bc819724ac2f78b9d008e289c4e1406f8272270401780cb125613bc45d8a73036a01ba065c9c1005e270c38380c191aa24d2057caaf00ea20ac2ed8951136e0fec00e84e909be06d44dc809b8af212a40674075926a2abc38388391176009417b809b072a032c47c834500ea21744348a4d04ce2a2c5338a45018e26dc09b84e909be2b6c0da80af137204544b5839d08f901d641c88bb072a2abc2e5870715e61e0c06086190c522704174850f107222ec1a28725136e0ea409b84df15320f3c56d89b90ae601d4155854f0125032e49a82f7072a1c1c39280251332176c2f580df147207543e78a2f06262934545886304be0c943c18a4b02da18c44db83a909be064204dc935013626da060c1b5034e1962057c3c90286079c0b582910a6e072426585b30245026e41c88bb09d2026c0da847711f1026e41c88bb09d206d400482d1138102561278799002501d625481ad0af100be0178bb680c70424336821504ba0ab2030c4ef085900e649d89570c962912017c02f007206d432b805d851a1f0a01cc05d005e14943a680391256017c0028245031e040c49d8957078204742728adb0182151c2bf405d80c2017401c892b005e14943a6842d048a22f2030c05d007224ac01785250e9a00144c5898880bb00bc2a384b30e0201745da80f709a9017602e802f0a4a151c38b84b30a1a1c042b9856f09a20bac0a2844f0cda085402c873f0d421b142e0405d820600bc29285470e2e12cc286857302e615cc05881b8805f00e4495802f00c2017403a406180c21d3437086410b0e17cc29580c880c300e4495802f00c21d343708641018a0f1439e837100be011c5ff806311fd018601c892b005e01d4017806080eb1c8c4c44061807224ac02ec2450fbd00ce0d08770805f00bc019867306ea00cc017805d170a241202ec033005e179c5914033805e1a2c01987b300ba191c065405d80661ecc174802f0b961ab41ba84a3015e1482019c2e9005e172c34585d90b9e0b3435689bd0946018c41d402f976e017403a8061065a0e7c1b88039125618dc23181b5005e1ed43d982470b7200cc254809b019e321c04a84ba819f0a1c33a409b8f6600e404d83410465026e23186370b721ed412387b300c20cb41cf837100ea00e44958107010e025653b81750f9e099c1c08c20810f04a449d40338f66018431b86630a821aa42088086805f06d402e807500c20cb41cf8371007224ac04a8adb089e00cc04d80bf0d1613b449a896b01aa0f2452287cf149a29a447c802f00c626f204dc6011276225c4cf896f136e0be44ab8bff079223fc03189e10afa09c425f862f0f9e1f541338a4703c60482019c701068203dc07881150066038204ac0830682011401c823281072b2c08340618c6e1c5402c873d0d82026c08080610106107c2118095019e2ed42e9844d01d60d2c083c9a512ad03ae31b87b500ae1aca067c03902060d240a683dd0952198204ac0610c6e01640418423083e026c15b80950692033c0a640958c6e1c5439e86c500b2020c20f8095056e00e42e980eb02160fe2030c1010c6e1c5439e82b700ea2b6c32e80610226041a094c4df1279044e5da84df09da26e4085c6c70d82153c58c41078c6e1c5403a8adb056e04040308bb50ba60b8c32e82af0e7a1b0449d89e10c96255c2ab8a650faa1df41148b2903f21acc34186a30c0e1132030c2e3055e040c277893b185a155c0a387d50efa01844db410181360adc03a8adb120a23b447f810105c6035401c892b0d1613bc0178bb4820318dc38a809b11fe1cf436386c10d8a016415b80390106107c04a84df120213bc5da85d301d606041fc40eb8106107c1eb80cf89521aa435685fd0cc5026e174807b176d025633882a281071e642b68bc280f706d43c740758a5e0eac64140638c6e118c2c486e10511017602e8bb5036a025403d82bb00e9017602e806309de13d43ba8059082601ee15d883a80bb01ec031803912561b9c2d1852b094618246318b810e9a152c0418371073e2b6c04d8bb506f6)))) (q (q (ReplayFast.packedGroup 6 0xbba0aec1050299056608a842081bb01e406e80ea825b04b40ac40c1806e022c354850302ba03f2042c0cb084101f6085808a80eb0d04023813c806f0304016819d005e1a2c03e8a03006e270a029c07512a100b6241819d01822abc0d883fb0b4618d42498085070a014c00e8419005a13aa0d8c06909da260c41d86350e4503062828503033a2edc0608069036a2abc04584a9136e138c2ec85e50bde277431989e111fe1c9c31c844681832edc0ba85050a0606740d5870709da137c4dc872701ee03044a841ad8722001a0d5c02f002d06a6017817880ff04e403f83d7095215da091c0c3024605320d2c3f102160344268419d834a120c0d389b709be052c4dc81550c1a1a6c089819c834f0364069883a834b20e427184ed117e277403481b50216022c34d84a90332051a00bc0171385055608580d102a904be061812e802f13b44f3400f801e0fc400c8017086617220cec1a109da022c281883a83370404017811d033204e4254827b0aed066609a812b012500f6033823b007a046a0c9c0c3022a053a0c8c0ed0da6036406983f10b7d063e36286c10b8906361a2816b0845062e0178a3f09e200ba0c4c6e706bd061e4c9802f1329056e03b815a825f03ec0a6409780e6094404b812f06d905f62c6814302aa1724085844c816315cc058817d0125060e24986128303044c0a6413982720ec2070c13901c101fe09c807e826704e4099415b82b62b6a0acc15915b505f60ce8ada82f714bc56d41778a5a2b6a0bac52715b505ce0cd8ada80ef01dc56d407980f22b6a06ec0dd15b505460a88ada82db06ac56d416b834e2b6a0b4c39d15b5058e1d58ada81b7036c56d412f825e2b6a096c12d15b5057e3a383f882bb1d1c2ad41578ec624aa0aac7591255053e3ae892a829b1d6c49541478ebe24aa0a2c5511255050e333892a82830fac495413787da24aa09ac3e3125504ae1f0892a82470fbc49541218cd624aa08ec3d9125504561ef892a822719dc49541098cde24aa082c61f125503f63ab892a81f70fa449540ed8c9224aa06cc71d1255034e38d892a81a31be449540c38df624aa05cc71f125500c61ca8030816f18740e140b5800611c2057c42504e902961ca827881471b8413f4097861a05f2005c00b0ce5020616f822c80fb164c0614047868208e2016cb2f0059001e023800680d3001c4c440598e7e1cf4266803480430bdc41c8003004a074c24b87ef0fe229345128031064e1bbc522401b85ee20e40018025076a1c3400d87ef021210045e081630fd22a04193401b8e1a0ed417b8003004a2934133801b064e02e4010404b80062fec51787f30f5a218c3ea87c505ee20e4161849704d614641df8097031a1672021c00317f628bc43187cf04ce293417b8025076a1c341e3802116e60c9c27d862702e100a602686ff0992113200dc0af10d60ff2008c2eb15b500162a4892a8007000c0a58006800700441c48adb06e60e1c081800300ee0694014804b0e32112400d84630a160b142bd846b000a037449580590145006e1c48adb000606941c3807700220dcc01484490e32040c1fd801b07122b6c008804300b302742974043870e0dcc1c48adb0022000c0148719004a173432780b68053069403b8371005225b42a2815b01b605fc04e85728007040c008838915b60dcc1c38371000600a44b680431256139c494404380220dcc1c48adb00060dc41c3802912da0e2c01282110b9a17743ec4029899a027429780588007040c008838915b60e1c0018029008617ea014c38915b6000c008871902060e1c1b883fb00d204bc09580930052006e49584e70b6a006a034c38915b6000c008838702060dac021c6bb12560ddc002401187122b6c1c5838706e20fec3b7804b01a2127400180d300fa01a402180110101010e025812d025621440498079049e010a034c04b093a01dc0348545034a0b740aa80b5025e11e45d4407d8d620e2c03e82d1141901f606980d107f61dbc1c48adb07160e1c1b8807d00230274008407d8006012c24e80a50a8a02045d4812b00fa095404940d387f61dbc1c48adb01a2000c1c5838700960dc4012846308da094c06982c50256214403c80430d6207dc4e640d187f60e2c5d6824081470eb400180290a8a028a05bc3ad044625d41de804b000600a41118975077a000c4ba83bd0b3e028c40f80dd0a8902be1da83248147024c35d843a813b13a400340998e1a0ed417f83a309b604141a7886904c60b22048c48d0501001e19b800680e70e8456d400780aa01cc003892b136e02641b184f10121026624a893a812319e418d844c80e7001c49583fb0e3e01ca02ac9e1127602642534029849e0cc2013c31d01b20c52011c0e3018e1bca003c76b000e238c41c8bb5058e008c3a380af11fe24ec2c98007133e225c0138957068600a41d9800b041d00a6003870700460d8c3a380af11fe225c4cf85930b9624ec013895700521fe41a180fd07fe0abc112883501de002c35e402986861b9c439800b01f5009e38386e70782009c434887302f61cac3a587a508ea10fc30184f90052157c02a852280531c1c37383c10e960bdc561825b0b660932013c3c10ff2299c3f18b0d080229145fd82fd1586027405b802902c60a2c0de813480471b9c381800712760e2c0c787070dce17ac2ea88ff0122) (q (ReplayFast.packedGroup 6 0xb2c23281e10a3e02ba02bc2db08c1004e05c82d3012a004c1b381a30da20694069402d805a00040cc81b70d6e015a052c03302a202c202bc001022a03d2016c0010332003c08e805703ca029409c802c816b06dc031402d814a00040cc800f00ae07941b880fd000a042c09a8115076613fc05a81cb06c612a401682e50306219c07489b0816b000408a84ff016a04d43b4819909521aa4172818303361402052c839000206640078057026a1da408581b7022a13fc052836309520302052c1e5074e06dc2ef8063014a22ba079c1b700c6230202bc001001e13fc41c8405068a04540858a3701fa06640db88b1115e2aac1b181650fa2015a077c41d0836068c35740eb817205a40b0814f0da2074206bc1af02d2107a069c0b905a602541b38365061e04ca031c3450871003e41c800e805b12a400280fd05ca060c425400f800213fc007802d176a06ec4b1402d81d6003c00084ff005a22c445788ab023e232408a80c303ae179c31683950ef2143c03a81a30f32197408980ff0246051c45980d302160be409f806280eb04a42b9402d89fe03ac316800f00020fec0da802d11de04541a0841d08420dc415780ef11da035c47f88f1003a1c3403a8363027a07b40a2869f0ae901d62ef819f0d3100b600080eb001e13fc01680750732075c2f381b50c5a03bc3bc850f0ae6042c083407581de24b2016c02d09fe03ac0eb8001036a18b400780f301f624b41a0894500ea04f40dc81ed03f207cc082893504da24f207dc1db09fd03ce01684ff01d6075c00081b5001e0b44496813b01ae107449d8371125e1c3421b8934805b13fc007802d000103ae0758016808f03cc023821906121e12075c00f000213fc07d88b1022a22bc1f280eb000222bc1fd812907ea22fa094c10b111d03ee00084ff005a03ec094892d02b62512094c0fb036a0fec09483f512ae27940adc2e303fd04a60da81450216154c2108341020d03ee0da83e5125a0d040ac82e10aa62acc33a81450dae064a016c1150ba22aac0378960801f005c007800109fe00b445588ed0fa20f941b1810500de051c47c80378216138c480402d801e00dc27f86ed1556076c0164037801e000409a8199036e03ec3c588c903ce197425486a9006e15e2037c13500dd03ee27f85e70002029409a878b128a01be32e806e801f003c00b407781da034c0a1814c80af0b8c20f813500ae0662037c1b5026a01dc0cc402d928a079c0ea400f89fe003c476832311f1003e00784ff005a01ba075c1b50f3222fc464811309be051c08588c080df1e2c03789e503ce051c4db810b0c1501be25e894503ce051c0858128805b1bb400081350332154c0db822b005a01bc45f89e500ef12a40d3810b018101be03784fe805b25140f384a905ca060c0168005136101be191806e80af12a41728183005a0014280400f80020e9c0d786ed07f613fc007834b00ad003e1d381af0dda0fec007805791fe23b4455801d00ae107c171864e80af0e9c0d7811d033204ac075400f874e06bc3c5800f083e0b8c1b1400f81da0e9c0d7831f023a04d40cc812b0aa601dc211834901d605d40bb836303ee079c25480570306003a075c07701d6056c06d817f016103be0da8341022a108420e80c3040604e42d380b9060e16dc07d81f501de04ca05dc0ed033206c2055c0ab017504261a0816c808703b40a74001830201a42778bb50086000401780f586c6020e04184fe816b072c1b1400180d2052c000806902f213fc1e58181051a18b4264804d0976077c276895105ee02d426085828093239435a8598800301a40a584ff03020f2c0248001021604241b180f5034e044c0828093089e0732084c4c9009a2722000c049099201340858069043e04241b181a7026e13b44a88891133200044b541a783661ada084c4c9009a020e2e88aaa809301a44b480690086072c1b180830b9e179408484930922069c024883a839728dc55541378216034405c8155026e053a0d2c005029d04be5a28280821304142f140f58212042c06881550daa036426a81cb034a03d432140fb818602e409780fb03b20dba084c0d302120552103cb49021605542b9863f029d06a610381a900d1081e03484ff06c60f943e5417d81da034c0be418180d2233c27f84bd0f9504be05c812e826f0aac09b809281ff02e40a0818081e3045419f80450186068c3cc820b157e0cd4078830b0326042c07f42038682174c09e813901e616da0ffc341079d05ce06181af022a0cfc21082e90ed205140a7814702e31b5c06987210e1d059617485f702e505860d7811d02d214fa06bc1af023a05a420e404389be013200dc3b510720dfc38682f902ca010c0b0801b0c4e035c5bc85c708521f3c289826702e105960018abd02ca1fc204bc30d012d07f629281b5077507d60028192818303042bc41f381ea01b20f8c0fd0ae907b60a38145027900b62ba802d0d51079e1a5810483a302e40a38367029e09a40764173820a1aac64684a903a105b6308817302da154c1e841e5836e2f920f1c1a10d6e024a0ecc1e50669075649a81470216138c49e41d3822a030c0a641d181da04140cc819102b907360a284d2839320e446541c3828a1da201bc0370ca906fe085814e837b16fc0aa844c8377251c02284bd121506e61768420836305740a684210242) (ReplayFast.packedGroup 6 0xd7449a404381b207d2013c8ed0ca624d2011c11d008500262c980018ab213fc03e800911fe01540348023074e0004013810102dd009e5d2800989fe01f4000805d0e46002449888f300aa008c0138aa900b619ec0a5405d8352002602e8055035e008c1d3802706c60b8c00484230a720cca02ec05500460e9c0138363005e0b8c485807b00c5015602a814b00c2020c02e81b5004621e40048384810713fc02e85df0bca00aa030c04d00021c8c03484ff010624c40308cc1030d018638388d509be117a026c14b00d100ae06789c08047008c013c0010d1605ba011c02b004e13fc00081df0726008c0268707040a2b64045886914ce039c03081df06fa033461088ab076e22c2026c023009a018e5da84f500c62702011c027072613fc0ef804d0002008c3928707040a2b64045885d10d20d8c5458a6701ce018402c88ef02020ba41a285f7027219141e7849f0d55018600084ff07262b644348a67011a01a2011c04d00021c8c0c3802700460d8c27f802f00fa242a011c39306c6011408082e9068a00bc4b18139079e0ecc1eb83d500460222026c6e5004e018427f81df0002146c4348a6701ce1c1c278808b09e631fc45d84e1009a23e2030c06102de0002030c0010dce1c0c27f85e50316270a013c027005700041c28aae804f0184015883910ea009a015c4ff00021c1c04581df072a2b644348a6701ce040c04783fb08ba009e27f862d03be0e540008ad910c620b4215886914ce128418e802b098a009a047c4ff072a000456c886914ce077c250831d098a01a2045c3950bce089a041c4ff00fb32bc0004063805e0722030c36303560d8c0c588a880bb2abc0004059965e174c10183d30271011e1d38108807b0e9c16d818c80331b5c33a40018ab2000200ac8ff008a255a009c2d90841003e1a0811501861dcc0dc8047012500362748068800320e40008015001e2ed4022801300b213fc017824902c630841b181b50cd20dc45a4800d005a10843b48145029e03b4043862504e22004093400d801e13fc0008013002a2ed40da804500b2058c5a4812b080e006402e81fd01a2042c0a9803302aa116c07089b1001a00f410e814280bb000427f800f0026005400c8199176a011405480f2803304ac0cc8bb50492016461081b50cd201140178363169201740fe80d1021600cc0aa820708b6031c39c8019062101760da804500c501660f2819900f900565db8001036a12ec27f800f000201841cf8c2105f20cb40ef8013002a05645a48193028a074c14f8093016600bc32f805d005a12fc3e787d51066291c2bc803500ee0cbc1008aa308a2270200ac059001e2d2402e801480b30004009805d001e2ed40da8421055e018401784ff169200b41968059020e02ec04188ed128a31844cd4083873e308417f832f06c50176007800100c2004c1d981150332102441c839f06e22d245da805d03fa034408581550116116c10380ad0e72046408d8c870622038c06381430de60d2c47640618026003c000806100fb2d2420e80ef028e05342b4876c80c300040cc81b70026108c08a883900b302cc00081b700fa2ed400081b7002602aa024c769028a053a021c0eb0386035a009c00100260d145db4019824e050a009c00100260d040078001176a2d2408a8015805a0182009c00f1692004c0168349001e004c00081b500862d2427f8019002a053a00cc02f16921b4436080ed00320e7c610804912c214ec49640198e7e1cf401a834d0092041a00ac10709fe003c00080131692053400a839f000a051401781b50086012403b8121006a024c2ff844d00b2063c10b8379003101661bc8310802b00140a280010026003c01781b500862d2427f841f053e0bbc0598059002a012403b80350af100560b380830d9218f41b38133002a02f2041c4c71932129202cc17b0af1010e0078b4900020cb420f8553028a053c36080d100b1004e1a4800f16920004206811d09fe010c009805d03fa055422d8c870092050c2d14049805e01241b1880f0a7614e2024c979101e23c2021c001001e2d24202840b081a066408e801300ba07f40688155040e116c04580a700861b1c39b84d1038a113c2de817c80870e0c188401382160172007c001001e004c08a833f01e205641748769028a051c0b88192802713fc000800f00260124041808f039202540da8421083a0ba43b48363028a0dc44b1894702720bdc08780b9008502560d7842105d20b9c3b4814508dd023e04180490002003c00982db084206d40e440838002003c0098049010606640f2837102560ecc4b1894701120724011c033004604c2044c96313e603a405a8bb4810706640f281b702560724031810b01490126000800f00260d140e4402d81a206fa009c00f000213fc016801302e60cfc078815905b60ba41b180490129004e016800f000213fc041836305d2004c0448117079e10840478113028e15ac08682e90d52051c08580050306124443384e50a010226000800f01060d8c016834501121e640898129028d02261a283fb06f601d603a801d1749004e1748013022e0f3c0448137111d004e17480d702ca0d14009837b0fa2225204ac02d000204e420e4049873202e431185df055e0b9c3b48137028a051c0a7865f01da0ca44728049016e0394422870b127a1e6c52c84e3187e))) (q (q (ReplayFast.packedGroup 6 0x4540da844f0022001402280d7010d004608580d109a21b540164007800215645db800d09761e04643801106c601bc0038001089e23e400a811309c624040858012802b00dc0a34013839a078a008c1b501b20d141b18b9905d2066425480cf0d5606740f8400d800201ac2ac80110026003400a801709c623e200bc04509c6014a00ac4e30055004e00884c9111d00460008ab3000212ec2ac801100261f5c4dc4013836a0d8c01783fb0026242c47f801d012e15e41a080f7095201b2009c045035600040c480528023000441c81891175003e3398a56801b122400040098fb60002003c34b00010016000811506820114009800e800300240028bb70052001c000803c801300145db8029000e02d418f818b0ab2014400481d30286010c2d140098012233c5d1899c800f001c0028bb70052004401e800d0042009401489ca801b02742584007800a2edc0148011000e00344a381ad1261001e0028bb700520044003800d800612c2003c069128e24c40068007003e0294013867b06e202542c8802301ba00cc41b80db0259004600a8bb7000a156400b84bb008a004402c80d6802306d41a0804507f60064008801b00b500660da8341012a018417180850ba500560028bb7008a05ac00a801901ae12ea00dc3690aa5006608a8341165e05740dc8018802b2edc00284bb0ab2005c022804700e20e54383816b06820fec597831f014e02542e98015003a026c22685bf003607fc32280cb045e21ba00dc095165e029c2e285bf05520d04176869d0cea03e43648040802b0f6c00a40098fda0052002c559001200bc2e8804d000a0d8c00d80a90156014402e80a7011e020c034805109da158c41d84df0342012a002c5590012013401a8c8700a2013c1d98039018603b405a805d0976001432887cf149a2b0c27684ef03f222ec26f817d009226e2002c0c30072001402880ed005e02d402e88ff13ca26dc15f84e3176a27740fe815502860c42028c0b500ba01ec225404983fa0c4201ac0b500ba0e7c08e8807016e00b401a400581da02d402e80a7015602a405187990092013c0cc8051011e020c1888525000a1cfc202806508d212dc3fa80ba809f03b405a805d029e01dc0028310809302d41cf811d0092107a026c55900120134017806906c6013c3ef405180fa0222026c559001203942ac8009005e02d402e80a701560d8c0518bb7011e020c0da80510f96129c2f484df0b46012e32b89b8807302d402e817b02c61cfa013c38f000d00262ac85d10976009c004802106c61d0401080108013009c25d8009002e17442ac8c87072e087c01c819500960e5c0ca8a2f10c6147c06a84a70292292c22982cb032e13b40318425102a11ea025ca2f10c6147c06a839702920bcc21a8619018100e6034816509160d8a013c4bb0012009c00b804d0095009e00b84bb00060024383802700d223544a64027897600242ac80ab009a009c5d28039068a0ba40648101079e02b403f404d8e0e235405f402792ae26dc5d28345004e0d8c2f481fa804f018402b80e68013009c02680090ab2008406b40278012009c4964021812a0082026c009009a01a405e8054809b0024025809702f1012e1ed88fe8067029c046402382ea05dc4d8401191fe0b444f240098ba2156405580a1004601a40198103007a00442d4800902f10086025804c801301a401080b9009600241b1404b8d86029c08280b30321008603480ed009a0d8c3ef80bf09da0b0c3148891133229cc018804b02161fc442281dd00420ac420183b3077e167404f8156809b03b405381050379004601e804d06c6038c0268363007a01a42e88011001312bc2768951112225ac4cc8008809b041405840118412031403480a9002202ac276807300d203b426f89b90216054c3448079011603740578175107500f63e5806880670134011c559014202a42e8802302ca0d8c03a803d0976005c1788345180e122c0708317018e00cc14640758ab2028405480110976005c1fd80748143028403484bb017b000c3ef40a58bae001a050c55901a62edc25d8017014202f41b140a187f6028400e8345035e02ac08082e90842029422680df02be06142b940a1807a301c1a280ab014e255c4db896f0792138c4ee8633014209cc3df855510ba031c0e781c1006612641b140a58c6603340af81850149034e2ac8169176e04041b180d3017b014404bc4ed00a5000e0018006811b02f404b86c3011902a607681210151039e05580c505b60d1406080e7047a1204231812e81cf02ac16d8345018202b422240e5805e01c2000c00101ad038e40184a68153083405440e1945e218c0e089d881b304441b140d7804a272a00dc01b0e05034e4018aae80e32abc4158070803720ac5d8400186ea0002004c009003500a60148000819f181400040cd8c720002064c48f000103160f78000818709bc00040c1824a000205ec1eb000102ee0e38000816f0adc00040b5818a0002059c321000102c61808000815f0ee400040ad844a0002055c5f5000102a637e8000814f161c00040a38146000204ac5f300010106020800081030204000406580ca0002049c55d0001023e0648000811b2604000408b8b1e0002044c58b0001020e31d800080fb07a4000407b8c9a0002031c0090be10186110800080bb1b84000405591da) (ReplayFast.packedGroup 2 0x2edc22780030dd200c427687f10fba29cc003809902160044009814112d5002e005800e802f13b4015400b976e00040058a56801f0004007836300c2036416f80930ab2005c1818080802f2edc00080c500ce00ec048823e802b0014034400d800a017a003cbb7000200fc4a840058ab200345db80070002)) (q (ReplayFast.packedGroup 1 0x162ea800080070d8c0c5800b0976003404e8003002a00244674003800a00542d48017002a001c1b1800309da2662003c01509da2242001c001002a) (ReplayFast.packedGroup 0 0x8003000a1c0a000c6e90001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479497 : (runProg 6 (evenMask 217) (s2479497,get4 s2479497 0) p2479497).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h60 h64 h90 h100 h106 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2479497 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z926,Z4154,Z926,Z926⟩,(R (R Z1629 u28 28) u64 64),Z2700⟩,⟨⟨(R u7 Z304 7),Z3902,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1125,(R u101 Z1938 101),Z2853⟩,⟨⟨Z545,Z3991,Z545,Z545⟩,(R u57 Z1250 57),Z2299,(R u121 Z3041 121)⟩,⟨⟨(R u71 Z748 71),Z4066,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1508,(R u57 Z2499 57),Z3339⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3757,(R u1 Z37 1),(R u1 Z37 1)⟩,Z971,(R Z1657 u128 128),Z2762⟩,⟨⟨(R u7 Z344 7),Z3928,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1167 71),Z2033,Z2897⟩,⟨⟨Z605,Z4009,Z605,Z605⟩,Z1352,Z2349,(R u121 Z3149 121)⟩,⟨⟨Z791,(R Z4086 u106 106),Z791,Z791⟩,Z1534,(R Z2567 u58 58),Z3446⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1020,Z1757,Z2790⟩,⟨⟨(R u65 Z430 65),Z3952,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1196,(R u44 Z2128 44),(R u121 Z2930 121)⟩,⟨⟨Z677,(R Z4028 u90 90),Z677,Z677⟩,Z1426,Z2388,(R Z3208 u128 128)⟩,⟨⟨(R u1 Z823 1),(R Z4110 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1560,Z2642,Z3519⟩⟩,⟨⟨⟨Z161,Z3875,Z161,Z161⟩,Z1076,(R u101 Z1891 101),Z2807⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z3971 u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,Z1222,(R u60 (R u44 Z2229 44) 60),(R u121 Z2977 121)⟩,⟨⟨(R u7 Z707 7),Z4046,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1490,(R u44 Z2440 44),(R Z3262 u128 128)⟩,⟨⟨Z883,(R Z4134 u106 106),Z883,Z883⟩,Z1588,Z2659,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z947,Z4160,Z947,Z947⟩,Z1635,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z321 71),Z3908,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1132 7),Z1957,Z2858⟩,⟨⟨Z578,Z3995,Z578,Z578⟩,(R u121 Z1276 121),(R u101 Z2311 101),(R u57 Z3110 57)⟩,⟨⟨Z758,(R Z4070 u106 106),Z758,Z758⟩,Z1512,(R u121 Z2519 121),Z3385⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3775,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z992 u28 28),(R u37 (R u1 Z1677 1) 37),Z2768⟩,⟨⟨(R u71 Z365 71),Z3939,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1174 71),Z2057,(R Z2909 u128 128)⟩,⟨⟨(R Z625 u5 5),Z4015,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1365 u28 28),Z2365,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z797,Z4091,Z797,Z797⟩,Z1541,Z2590,Z3458⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3829,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1025,Z1773,Z2794⟩,⟨⟨Z446,Z3956,Z446,Z446⟩,Z1201,Z2170,(R u121 Z2934 121)⟩,⟨⟨Z683,(R Z4033 u90 90),Z683,Z683⟩,(R (R Z1444 u90 90) u124 124),Z2411,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z847 65),(R Z4115 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1566,Z2646,Z3547⟩⟩,⟨⟨⟨Z184,Z3879,Z184,Z184⟩,Z1098,(R u101 Z1898 101),Z2817⟩,⟨⟨Z503,Z3978,Z503,Z503⟩,Z1226,(R u60 (R u44 Z2235 44) 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u7 Z716 7),Z4052,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1496,Z2465,Z3320⟩,⟨⟨Z894,(R Z4139 u106 106),Z894,Z894⟩,Z1592,(R u60 Z2664 60),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z956,Z4167,Z956,Z956⟩,Z1643,(R u101 Z2740 101)⟩,⟨⟨(R u71 Z332 71),(R Z3915 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1145 7),(R u37 (R u7 Z1974 7) 37),Z2872⟩,⟨⟨Z593,Z4000,Z593,Z593⟩,(R Z1282 u90 90),Z2332,(R u57 Z3118 57)⟩,⟨⟨Z772,Z4074,Z772,Z772⟩,Z1516,(R u121 Z2532 121),Z3397⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3783,(R u65 Z62 65),(R u65 Z62 65)⟩,Z999,(R u101 (R u65 Z1703 65) 101),Z2773⟩,⟨⟨(R u71 Z369 71),Z3943,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1184,(R u57 Z2067 57),(R u57 Z2920 57)⟩,⟨⟨(R Z646 u69 69),(R Z4019 u90 90),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1384,Z2375,Z3192⟩,⟨⟨Z801,Z4100,Z801,Z801⟩,(R Z1551 u90 90),Z2594,Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3837,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1054,(R u44 Z1820 44),Z2798⟩,⟨⟨Z457,Z3961,Z457,Z457⟩,Z1210,(R Z2217 u108 108),(R u121 Z2938 121)⟩,⟨⟨Z697,(R Z4038 u100 100),Z697,Z697⟩,Z1470,Z2418,(R Z3236 u64 64)⟩,⟨⟨Z866,Z4121,Z866,Z866⟩,Z1572,Z2650,Z3564⟩⟩,⟨⟨⟨Z264,Z3883,Z264,Z264⟩,Z1107,Z1905,Z2836⟩,⟨⟨Z523,Z3983,Z523,Z523⟩,Z1232,(R u60 (R u44 Z2240 44) 60),(R u57 Z3012 57)⟩,⟨⟨(R u7 Z725 7),Z4057,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1500,(R Z2483 u108 108),Z3326⟩,⟨⟨Z906,Z4143,Z906,Z906⟩,Z1598,Z2670,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3752,(R u65 Z33 65),(R u65 Z33 65)⟩,Z966,Z1653,Z2753⟩,⟨⟨(R u7 Z339 7),(R Z3922 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1158 71),(R u101 (R u71 Z2000 71) 101),(R Z2885 u64 64)⟩,⟨⟨(R Z597 u108 108),(R Z4005 u100 100),(R Z597 u108 108),(R Z597 u108 108)⟩,(R (R Z1312 u28 28) u58 58),Z2343,(R u121 Z3138 121)⟩,⟨⟨Z785,(R Z4079 u100 100),Z785,Z785⟩,Z1520,(R Z2562 u58 58),Z3425⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3816,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1012,Z1728,Z2783⟩,⟨⟨(R u1 Z398 1),Z3947,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1191,(R Z2112 u106 106),(R u57 Z2925 57)⟩,⟨⟨Z652,(R Z4024 u90 90),Z652,Z652⟩,Z1391,(R Z2380 u106 106),Z3203⟩,⟨⟨Z805,(R Z4106 u100 100),Z805,Z805⟩,Z1556,Z2616,Z3506⟩⟩,⟨⟨⟨Z153,Z3866,Z153,Z153⟩,(R Z1072 u69 69),(R u37 Z1885 37),Z2803⟩,⟨⟨Z462,Z3965,Z462,Z462⟩,Z1217,(R Z2221 u108 108),(R u121 Z2942 121)⟩,⟨⟨Z701,Z4042,Z701,Z701⟩,Z1479,Z2430,(R Z3258 u128 128)⟩,⟨⟨Z878,Z4129,Z878,Z878⟩,Z1583,(R u60 Z2655 60),Z3570⟩⟩,⟨⟨⟨Z290,Z3898,Z290,Z290⟩,Z1121,(R u101 Z1933 101),Z2843⟩,⟨⟨Z531,(R Z3987 u100 100),Z531,Z531⟩,(R u57 Z1242 57),(R u37 Z2278 37),(R u121 Z3037 121)⟩,⟨⟨(R u71 Z740 71),Z4061,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1504,(R (R Z2487 u108 108) u128 128),Z3333⟩,⟨⟨Z917,Z4149,Z917,Z917⟩,Z1605,Z2686,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z940,Z4156,Z940,Z940⟩,(R (R Z1632 u28 28) u64 64),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z314 7),(R Z3904 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1126,(R u101 Z1939 101),Z2855⟩,⟨⟨Z546,Z3992,Z546,Z546⟩,(R u57 Z1251 57),(R u101 Z2304 101),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R u71 Z749 71),(R Z4067 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1509,(R u57 Z2503 57),Z3341⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,Z974,(R Z1658 u128 128),Z2764⟩,⟨⟨Z360,Z3932,Z360,Z360⟩,(R u71 Z1169 71),Z2051,Z2904⟩,⟨⟨Z609,Z4010,Z609,Z609⟩,(R Z1362 u28 28),Z2351,(R u121 Z3150 121)⟩,⟨⟨Z794,Z4088,Z794,Z794⟩,Z1535,Z2580,Z3447⟩⟩,⟨⟨⟨Z87,Z3826,Z87,Z87⟩,Z1021,(R (R Z1759 u100 100) u106 106),Z2791⟩,⟨⟨(R u65 Z431 65),Z3953,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1197,(R u44 Z2130 44),(R u121 Z2931 121)⟩,⟨⟨Z680,(R Z4029 u90 90),Z680,Z680⟩,Z1428,Z2392,Z3209⟩,⟨⟨(R u65 Z840 65),(R Z4112 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1562,Z2643,Z3530⟩⟩,⟨⟨⟨Z178,Z3876,Z178,Z178⟩,Z1077,(R u101 Z1892 101),Z2808⟩,⟨⟨Z493,Z3972,Z493,Z493⟩,Z1223,(R u60 (R u44 Z2231 44) 60),(R (R (R Z2998 u90 90) u106 106) u124 124)⟩,⟨⟨(R u7 Z710 7),Z4048,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1493,(R u44 Z2448 44),Z3263⟩,⟨⟨Z884,(R Z4135 u106 106),Z884,Z884⟩,Z1589,Z2660,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z948,Z4161,Z948,Z948⟩,Z1637,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z327 71),Z3909,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1135 7),(R u37 (R u7 Z1962 7) 37),Z2859⟩,⟨⟨Z580,Z3997,Z580,Z580⟩,(R u121 Z1277 121),(R u101 Z2317 101),(R u57 Z3111 57)⟩,⟨⟨Z761,Z4071,Z761,Z761⟩,Z1513,(R u121 Z2523 121),Z3386⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3776,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z994 u28 28),(R u37 (R u1 Z1678 1) 37),Z2770⟩,⟨⟨(R u71 Z366 71),Z3940,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1175 71),(R Z2059 u100 100),(R Z2910 u128 128)⟩,⟨⟨Z628,Z4016,Z628,Z628⟩,(R Z1366 u28 28),Z2369,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z798,Z4092,Z798,Z798⟩,Z1542,Z2591,Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3830,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1028,Z1787,Z2795⟩,⟨⟨Z450,Z3958,Z450,Z450⟩,Z1202,(R u44 Z2177 44),(R u121 Z2935 121)⟩,⟨⟨Z687,Z4034,Z687,Z687⟩,(R (R Z1446 u90 90) u124 124),Z2412,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z849 65),Z4117,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1568,Z2647,Z3548⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3880,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1102,(R u101 Z1899 101),Z2829⟩,⟨⟨Z514,Z3980,Z514,Z514⟩,Z1227,(R u44 Z2236 44),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u7 Z720 7),(R Z4053 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1497,Z2470,Z3321⟩,⟨⟨Z897,Z4140,Z897,Z897⟩,Z1594,(R u60 Z2665 60),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3713,(R u65 Z26 65),(R u65 Z26 65)⟩,Z958,Z1644,(R u101 Z2742 101)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3916 u100 100),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1146 7),(R u101 (R u71 Z1988 71) 101),(R Z2880 u64 64)⟩,⟨⟨(R Z594 u108 108),Z4001,(R Z594 u108 108),(R Z594 u108 108)⟩,(R Z1309 u28 28),Z2335,(R u121 Z3132 121)⟩,⟨⟨Z774,Z4075,Z774,Z774⟩,Z1517,Z2541,Z3412⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3784,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1000,(R u101 (R u65 Z1704 65) 101),Z2776⟩,⟨⟨(R u71 Z370 71),Z3944,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1186,(R u121 Z2102 121),(R u57 Z2922 57)⟩,⟨⟨(R Z647 u69 69),(R Z4021 u90 90),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1388,(R Z2376 u106 106),Z3193⟩,⟨⟨Z802,(R Z4103 u100 100),Z802,Z802⟩,Z1553,Z2601,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3841,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1058,Z1822,Z2799⟩,⟨⟨Z458,(R Z3962 u90 90),Z458,Z458⟩,Z1212,(R Z2218 u108 108),(R u121 Z2939 121)⟩,⟨⟨Z698,Z4039,Z698,Z698⟩,Z1474,Z2420,Z3237⟩,⟨⟨Z869,Z4123,Z869,Z869⟩,Z1580,Z2651,Z3566⟩⟩,⟨⟨⟨Z284,Z3886,Z284,Z284⟩,Z1109,(R u37 Z1910 37),Z2837⟩,⟨⟨Z525,Z3984,Z525,Z525⟩,Z1233,(R u60 (R u44 Z2242 44) 60),(R u57 Z3013 57)⟩,⟨⟨(R u71 Z733 71),Z4058,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1501,(R (R Z2484 u108 108) u128 128),Z3327⟩,⟨⟨Z909,Z4145,Z909,Z909⟩,Z1600,Z2674,Z3616⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3754,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z968,(R Z1654 u128 128),Z2754⟩,⟨⟨(R u7 Z340 7),Z3924,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1161 71),Z2011,Z2888⟩,⟨⟨(R Z598 u108 108),Z4006,(R Z598 u108 108),(R Z598 u108 108)⟩,(R Z1313 u58 58),Z2345,(R u121 Z3142 121)⟩,⟨⟨Z787,(R Z4080 u100 100),Z787,Z787⟩,Z1528,(R Z2563 u58 58),Z3428⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3820,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1017,Z1729,Z2784⟩,⟨⟨(R u65 Z415 65),(R Z3948 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1193,(R u44 Z2118 44),(R u57 Z2926 57)⟩,⟨⟨Z656,(R (R Z4025 u90 90) u106 106),Z656,Z656⟩,Z1392,(R Z2381 u106 106),(R Z3205 u128 128)⟩,⟨⟨Z811,(R Z4107 u100 100),Z811,Z811⟩,Z1557,Z2618,Z3508⟩⟩,⟨⟨⟨Z154,Z3868,Z154,Z154⟩,(R Z1073 u69 69),(R u37 (R Z1888 u5 5) 37),Z2804⟩,⟨⟨Z467,Z3967,Z467,Z467⟩,Z1219,Z2222,(R u121 Z2943 121)⟩,⟨⟨Z702,Z4043,Z702,Z702⟩,Z1485,Z2434,(R Z3259 u128 128)⟩,⟨⟨Z879,Z4131,Z879,Z879⟩,Z1584,(R u60 Z2656 60),Z3572⟩⟩,⟨⟨⟨Z291,Z3899,Z291,Z291⟩,Z1122,(R u101 Z1934 101),Z2845⟩,⟨⟨Z535,Z3988,Z535,Z535⟩,(R u57 Z1244 57),(R u37 Z2285 37),(R u121 Z3038 121)⟩,⟨⟨(R u71 Z742 71),Z4063,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1505,Z2488,Z3334⟩,⟨⟨Z919,Z4151,Z919,Z919⟩,Z1606,(R (R Z2694 u100 100) u124 124),Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3665,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z944,Z4157,Z944,Z944⟩,Z1633,(R u37 Z2706 37)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3905,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1127,(R u101 Z1940 101),Z2856⟩,⟨⟨(R u44 Z553 44),Z3993,(R u44 Z553 44),(R u44 Z553 44)⟩,(R u57 Z1253 57),(R u101 Z2307 101),Z3105⟩,⟨⟨(R u71 Z751 71),Z4068,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1510,Z2511,Z3382⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,Z977,(R u37 (R u1 Z1666 1) 37),Z2766⟩,⟨⟨(R u71 Z362 71),Z3936,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1171 71),Z2052,(R Z2906 u128 128)⟩,⟨⟨(R Z620 u5 5),Z4011,(R Z620 u5 5),(R Z620 u5 5)⟩,(R Z1363 u28 28),Z2358,Z3158⟩,⟨⟨Z795,Z4089,Z795,Z795⟩,Z1536,Z2588,Z3449⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3827,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1022,(R (R Z1760 u100 100) u106 106),Z2792⟩,⟨⟨Z436,Z3954,Z436,Z436⟩,Z1199,(R u44 Z2132 44),(R u121 Z2932 121)⟩,⟨⟨Z681,(R Z4030 u90 90),Z681,Z681⟩,Z1437,Z2404,(R Z3210 u128 128)⟩,⟨⟨(R u65 Z843 65),(R Z4113 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1563,Z2644,Z3531⟩⟩,⟨⟨⟨Z179,Z3877,Z179,Z179⟩,Z1080,(R u101 Z1895 101),Z2811⟩,⟨⟨Z496,Z3973,Z496,Z496⟩,Z1224,(R u60 (R u44 Z2233 44) 60),Z2999⟩,⟨⟨(R u7 Z713 7),Z4049,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1494,(R Z2459 u64 64),Z3317⟩,⟨⟨Z887,(R Z4136 u106 106),Z887,Z887⟩,Z1590,(R u60 Z2661 60),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z950,Z4163,Z950,Z950⟩,Z1638,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z328 71),Z3910,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1139 7),(R u37 (R u7 Z1971 7) 37),Z2860⟩,⟨⟨Z583,Z3998,Z583,Z583⟩,(R u121 Z1279 121),Z2325,(R u57 Z3112 57)⟩,⟨⟨Z768,Z4072,Z768,Z768⟩,Z1514,(R u121 Z2525 121),Z3388⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3778,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z996 u28 28),(R u101 (R u65 Z1692 65) 101),Z2771⟩,⟨⟨(R u71 Z367 71),Z3941,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1177,(R Z2060 u100 100),(R Z2911 u128 128)⟩,⟨⟨Z631,(R Z4017 u90 90),Z631,Z631⟩,Z1378,Z2370,(R Z3183 u58 58)⟩,⟨⟨Z799,Z4095,Z799,Z799⟩,Z1546,Z2592,Z3472⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3833,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1046 u5 5),(R Z1813 u100 100),Z2796⟩,⟨⟨Z452,Z3959,Z452,Z452⟩,Z1205,Z2207,(R u121 Z2936 121)⟩,⟨⟨Z688,Z4035,Z688,Z688⟩,Z1447,Z2414,(R Z3234 u64 64)⟩,⟨⟨Z859,Z4118,Z859,Z859⟩,Z1569,Z2648,Z3550⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3881,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1103,(R u101 Z1901 101),Z2833⟩,⟨⟨Z515,(R Z3981 u90 90),Z515,Z515⟩,Z1228,(R u60 (R u44 Z2237 44) 60),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u7 Z722 7),Z4055,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1498,Z2476,Z3322⟩,⟨⟨Z902,Z4141,Z902,Z902⟩,Z1595,Z2666,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3739,(R u65 Z31 65),(R u65 Z31 65)⟩,Z961,Z1646,(R u101 Z2745 101)⟩,⟨⟨Z334,Z3920,Z334,Z334⟩,(R u7 Z1148 7),(R u101 (R u71 Z1997 71) 101),(R Z2881 u64 64)⟩,⟨⟨(R Z595 u108 108),Z4002,(R Z595 u108 108),(R Z595 u108 108)⟩,(R (R Z1310 u28 28) u58 58),Z2339,(R u121 Z3136 121)⟩,⟨⟨Z778,Z4077,Z778,Z778⟩,Z1518,Z2542,Z3422⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3789,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1002,Z1712,Z2780⟩,⟨⟨Z386,Z3945,Z386,Z386⟩,Z1187,(R u121 Z2106 121),(R u57 Z2923 57)⟩,⟨⟨(R Z649 u69 69),(R (R Z4022 u90 90) u100 100),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1389,(R Z2377 u106 106),Z3194⟩,⟨⟨Z803,(R Z4104 u100 100),Z803,Z803⟩,Z1554,Z2607,Z3501⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,Z1064,(R u37 Z1875 37),Z2801⟩,⟨⟨Z459,Z3963,Z459,Z459⟩,Z1213,(R Z2219 u108 108),(R u121 Z2940 121)⟩,⟨⟨Z699,Z4040,Z699,Z699⟩,Z1475,Z2424,Z3253⟩,⟨⟨Z875,Z4124,Z875,Z875⟩,Z1581,(R u60 Z2652 60),Z3568⟩⟩,⟨⟨⟨Z285,Z3895,Z285,Z285⟩,Z1113,(R u37 Z1913 37),Z2839⟩,⟨⟨Z526,Z3985,Z526,Z526⟩,Z1235,(R u60 (R u44 Z2243 44) 60),(R u57 Z3014 57)⟩,⟨⟨(R u71 Z736 71),Z4059,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1502,(R Z2485 u128 128),Z3328⟩,⟨⟨(R Z911 u90 90),Z4147,(R Z911 u90 90),(R Z911 u90 90)⟩,Z1603,Z2677,Z3617⟩⟩⟩,⟨⟨⟨⟨Z35,Z3755,Z35,Z35⟩,Z969,(R Z1655 u128 128),Z2755⟩,⟨⟨(R u7 Z342 7),Z3925,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1163 71),Z2028,Z2889⟩,⟨⟨Z599,Z4007,Z599,Z599⟩,(R (R Z1314 u28 28) u58 58),Z2346,(R u121 Z3143 121)⟩,⟨⟨Z788,Z4084,Z788,Z788⟩,Z1529,(R Z2565 u58 58),Z3443⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1018,Z1732,Z2786⟩,⟨⟨(R u65 Z418 65),Z3950,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1194,(R u44 Z2121 44),(R u57 Z2927 57)⟩,⟨⟨Z661,(R Z4026 u90 90),Z661,Z661⟩,Z1393,Z2382,(R Z3206 u128 128)⟩,⟨⟨(R u1 Z814 1),(R Z4108 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1558,Z2639,Z3509⟩⟩,⟨⟨⟨Z158,Z3873,Z158,Z158⟩,(R Z1074 u69 69),(R u101 Z1889 101),Z2805⟩,⟨⟨Z477,(R Z3968 u100 100),Z477,Z477⟩,Z1220,(R u44 Z2225 44),(R u121 Z2944 121)⟩,⟨⟨Z703,Z4044,Z703,Z703⟩,Z1487,Z2435,(R Z3260 u128 128)⟩,⟨⟨Z881,(R Z4132 u106 106),Z881,Z881⟩,Z1585,Z2657,Z3574⟩⟩,⟨⟨⟨Z293,Z3900,Z293,Z293⟩,Z1123,(R u101 Z1936 101),Z2847⟩,⟨⟨Z538,Z3989,Z538,Z538⟩,(R u57 Z1245 57),(R u37 Z2291 37),(R u121 Z3039 121)⟩,⟨⟨(R u71 Z745 71),Z4064,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1506,(R u57 Z2490 57),Z3335⟩,⟨⟨Z922,Z4152,Z922,Z922⟩,(R Z1627 u28 28),(R (R Z2697 u100 100) u124 124),Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3666,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z945,Z4158,Z945,Z945⟩,Z1634,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z320 71),Z3906,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1128,(R u101 Z1941 101),Z2857⟩,⟨⟨Z577,Z3994,Z577,Z577⟩,(R u121 Z1274 121),(R u101 Z2310 101),(R u57 Z3106 57)⟩,⟨⟨Z754,Z4069,Z754,Z754⟩,Z1511,(R u121 Z2516 121),Z3384⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z991 u28 28),(R u37 (R u1 Z1672 1) 37),Z2767⟩,⟨⟨(R u71 Z364 71),Z3938,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1172 71),Z2053,(R Z2907 u128 128)⟩,⟨⟨(R Z621 u5 5),Z4013,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1364 u28 28),Z2359,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z796,Z4090,Z796,Z796⟩,Z1540,Z2589,Z3454⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3828,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1023,(R (R Z1762 u100 100) u106 106),Z2793⟩,⟨⟨Z440,Z3955,Z440,Z440⟩,Z1200,(R Z2142 u58 58),(R u121 Z2933 121)⟩,⟨⟨Z682,(R Z4032 u90 90),Z682,Z682⟩,(R (R Z1442 u90 90) u124 124),Z2409,Z3211⟩,⟨⟨(R u65 Z845 65),(R Z4114 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1564,Z2645,Z3545⟩⟩,⟨⟨⟨Z181,Z3878,Z181,Z181⟩,Z1083,(R u101 Z1896 101),Z2815⟩,⟨⟨Z499,Z3974,Z499,Z499⟩,Z1225,(R u44 Z2234 44),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u7 Z714 7),Z4050,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1495,Z2463,Z3319⟩,⟨⟨Z891,(R Z4138 u106 106),Z891,Z891⟩,Z1591,(R u60 Z2662 60),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z952,Z4164,Z952,Z952⟩,Z1640,(R u101 Z2736 101)⟩,⟨⟨(R u71 Z330 71),Z3914,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1141 7),(R u37 (R u7 Z1973 7) 37),Z2866⟩,⟨⟨Z586,(R Z3999 u90 90),Z586,Z586⟩,(R u121 Z1280 121),Z2329,(R u57 Z3117 57)⟩,⟨⟨Z770,Z4073,Z770,Z770⟩,Z1515,(R u121 Z2529 121),Z3390⟩⟩,⟨⟨⟨Z61,Z3780,Z61,Z61⟩,Z997,(R u101 (R u65 Z1698 65) 101),Z2772⟩,⟨⟨(R u71 Z368 71),(R Z3942 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1182,Z2064,(R u57 Z2919 57)⟩,⟨⟨Z635,(R Z4018 u90 90),Z635,Z635⟩,Z1379,Z2371,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z800,Z4096,Z800,Z800⟩,(R Z1547 u90 90),Z2593,Z3473⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3835,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1051,(R Z1814 u100 100),Z2797⟩,⟨⟨Z456,Z3960,Z456,Z456⟩,Z1209,Z2214,(R u121 Z2937 121)⟩,⟨⟨Z694,Z4037,Z694,Z694⟩,Z1469,Z2415,(R Z3235 u64 64)⟩,⟨⟨Z864,Z4119,Z864,Z864⟩,Z1571,(R u60 Z2649 60),Z3563⟩⟩,⟨⟨⟨Z261,Z3882,Z261,Z261⟩,Z1105,(R u101 (R Z1904 u69 69) 101),Z2834⟩,⟨⟨Z522,Z3982,Z522,Z522⟩,Z1231,(R u60 (R u44 Z2239 44) 60),(R u57 Z3010 57)⟩,⟨⟨(R u7 Z723 7),(R Z4056 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1499,(R (R Z2482 u108 108) u128 128),Z3324⟩,⟨⟨Z903,Z4142,Z903,Z903⟩,Z1597,(R u60 Z2667 60),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3746,(R u65 Z32 65),(R u65 Z32 65)⟩,Z964,Z1649,Z2748⟩,⟨⟨(R u7 Z336 7),(R Z3921 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1149 7),(R u101 (R u71 Z1999 71) 101),(R Z2883 u64 64)⟩,⟨⟨(R Z596 u108 108),Z4004,(R Z596 u108 108),(R Z596 u108 108)⟩,(R (R Z1311 u28 28) u58 58),Z2341,(R u121 Z3137 121)⟩,⟨⟨Z780,Z4078,Z780,Z780⟩,Z1519,Z2545,Z3424⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3795,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1005,Z1726,Z2781⟩,⟨⟨(R u1 Z389 1),Z3946,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1189,(R u121 Z2109 121),(R u57 Z2924 57)⟩,⟨⟨(R Z651 u69 69),(R Z4023 u90 90),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1390,(R Z2378 u106 106),Z3201⟩,⟨⟨Z804,(R (R Z4105 u100 100) u106 106),Z804,Z804⟩,Z1555,Z2615,Z3505⟩⟩,⟨⟨⟨Z152,Z3861,Z152,Z152⟩,(R Z1070 u69 69),(R u37 Z1882 37),Z2802⟩,⟨⟨Z460,Z3964,Z460,Z460⟩,Z1215,(R Z2220 u108 108),(R u121 Z2941 121)⟩,⟨⟨Z700,(R Z4041 u106 106),Z700,Z700⟩,Z1478,Z2427,Z3257⟩,⟨⟨Z877,Z4125,Z877,Z877⟩,Z1582,Z2654,Z3569⟩⟩,⟨⟨⟨Z287,Z3896,Z287,Z287⟩,Z1115,(R u101 Z1932 101),Z2841⟩,⟨⟨Z529,Z3986,Z529,Z529⟩,(R u57 Z1239 57),Z2276,(R u121 Z3036 121)⟩,⟨⟨(R u71 Z739 71),Z4060,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1503,(R (R Z2486 u108 108) u128 128),Z3331⟩,⟨⟨(R Z914 u90 90),Z4148,(R Z914 u90 90),(R Z914 u90 90)⟩,Z1604,Z2680,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,Z970,(R Z1656 u128 128),Z2758⟩,⟨⟨(R u7 Z343 7),Z3926,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1165 71),Z2032,Z2895⟩,⟨⟨Z602,(R Z4008 u106 106),Z602,Z602⟩,Z1341,Z2348,(R u121 Z3144 121)⟩,⟨⟨Z790,(R Z4085 u106 106),Z790,Z790⟩,Z1530,(R Z2566 u58 58),Z3445⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3824,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1019,Z1734,Z2788⟩,⟨⟨(R u65 Z424 65),(R Z3951 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1195,Z2124,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z673,(R Z4027 u90 90),Z673,Z673⟩,Z1425,Z2385,(R Z3207 u128 128)⟩,⟨⟨(R u1 Z817 1),(R Z4109 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1559,Z2641,Z3512⟩⟩,⟨⟨⟨Z160,Z3874,Z160,Z160⟩,(R Z1075 u69 69),(R u101 Z1890 101),Z2806⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z3970,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,Z1221,(R u60 (R u44 Z2226 44) 60),(R u121 Z2945 121)⟩,⟨⟨Z704,Z4045,Z704,Z704⟩,Z1489,(R u44 Z2436 44),(R Z3261 u128 128)⟩,⟨⟨Z882,(R Z4133 u106 106),Z882,Z882⟩,Z1586,(R u60 Z2658 60),Z3575⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3901,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1124,(R u101 Z1937 101),Z2850⟩,⟨⟨Z541,(R Z3990 u106 106),Z541,Z541⟩,(R u57 Z1248 57),(R u37 Z2294 37),(R u121 Z3040 121)⟩,⟨⟨(R u71 Z746 71),Z4065,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1507,(R u57 Z2493 57),Z3337⟩,⟨⟨Z924,Z4153,Z924,Z924⟩,(R (R Z1628 u28 28) u64 64),(R (R Z2699 u100 100) u124 124),Z3645⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479497 ok2479497)
