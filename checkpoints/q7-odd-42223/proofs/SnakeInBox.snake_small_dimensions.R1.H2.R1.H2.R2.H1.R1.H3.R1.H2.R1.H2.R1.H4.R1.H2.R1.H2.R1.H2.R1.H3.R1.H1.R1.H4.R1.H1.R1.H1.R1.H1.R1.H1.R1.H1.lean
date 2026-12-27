import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1798905 : Store4 := (node (node (node (node (node (lf 286725) (lf 8120639529) (lf 6778806307) (lf 3473717)) (node (lf 29139004465171) (lf 14362935495) (lf 132506789388489) (lf 3309933)) (node (lf 8117414157133615939724) (lf 46734814781461) (lf 62129856946257) (lf 1966192)) (node (lf 1892515) (lf 9224371956933029675162) (lf 1139548160517701820) (lf 1892515))) (node (node (lf 13221568645) (lf 68723570810909) (lf 13134568224772871192612) (lf 3342663)) (node (lf 99516071190675) (lf 8560262142083443753096) (lf 16040960235) (lf 3473785)) (node (lf 123705863938201) (lf 990910679573217428) (lf 974899) (lf 123705863938201)) (node (lf 11611234467) (lf 68725718556701) (lf 3285391) (lf 11611234467))) (node (node (lf 92919001325701) (lf 175925887434784) (lf 1071984270166999238) (lf 3375445)) (node (lf 7822230220957683957892) (lf 14832771277) (lf 68726792429645) (lf 98966515908636)) (node (lf 29140078370853) (lf 122060220809414) (lf 2039929) (lf 29140078370853)) (node (lf 3288703017) (lf 139103053717709) (lf 3260687) (lf 3288703017))) (node (node (lf 1319049) (lf 125907840344261) (lf 66527500738601) (lf 3408225)) (node (lf 972865490711117960) (lf 16174948553) (lf 139104396091565) (lf 125356405981236)) (node (lf 99517413531813) (lf 136903762026649) (lf 16980599003) (lf 99517413531813)) (node (lf 11363446580124630417428) (lf 53332690051153) (lf 3522845) (lf 11363446580124630417428)))) (node (node (node (lf 1335443) (lf 16845873307) (lf 15772459235) (lf 3375425)) (node (lf 29139004497941) (lf 40136939708425) (lf 128108474212521) (lf 3441009)) (node (lf 6375596055) (lf 1531270608053633044) (lf 13577312605488510992464) (lf 6375596055)) (node (lf 57727649128457) (lf 53332555816989) (lf 141304224686305) (lf 57727649128457))) (node (node (lf 13221798021) (lf 16980091061) (lf 1062977070778040516) (lf 3457353)) (node (lf 117110136283283) (lf 1925325) (lf 62129722712165) (lf 3219847)) (node (lf 10699552943005631807523) (lf 1761367) (lf 811091) (lf 10699552943005631807523)) (node (lf 90673421238059478307602444) (lf 123709890978005) (lf 3416479) (lf 90673421238059478307602444))) (node (node (lf 13490135177) (lf 1613893) (lf 57731273498697) (lf 3490133)) (node (lf 1252017190694215698) (lf 15906611405) (lf 110016382146554406048989228) (lf 1277980)) (node (lf 55528894308389) (lf 119311441764505) (lf 1693419988264484920) (lf 55528894308389)) (node (lf 11216124826914795126824) (lf 9298167940976811278492) (lf 3178773) (lf 11216124826914795126824))) (node (node (lf 936845490254872712) (lf 125908377247941) (lf 62129453998121) (lf 3514795)) (node (lf 972865490711117960) (lf 5704933395) (lf 130307497500845) (lf 126457259802696)) (node (lf 125906229469349) (lf 136903761928345) (lf 2072701) (lf 125906229469349)) (node (lf 103366241058964) (lf 1585320401457250336) (lf 3424553) (lf 103366241058964)))) (node (node (node (lf 1409359877) (lf 4094074925) (lf 15772442787) (lf 3506497)) (node (lf 46732801155093) (lf 12101532530700077023240) (lf 136904835670185) (lf 3539313)) (node (lf 2214846489) (lf 119311307530437) (lf 141303419363565) (lf 2214846489)) (node (lf 10920940896786378424328) (lf 53332555767885) (lf 141304157569248) (lf 10920940896786378424328))) (node (node (lf 40133852209157) (lf 103915996946589) (lf 1062977070777794724) (lf 3195211)) (node (lf 99516071190661) (lf 6241787981) (lf 59930565189677) (lf 3441021)) (node (lf 1859747) (lf 12618104422856248672326) (lf 2056419) (lf 1859747)) (node (lf 8707709976289488437388) (lf 121510733455517) (lf 3547567) (lf 8707709976289488437388))) (node (node (lf 11611119757) (lf 46734143692805) (lf 62129454243881) (lf 3424599)) (node (lf 18143619751945) (lf 62128917192781) (lf 132507057873069) (lf 126455112319016)) (node (lf 55528894275589) (lf 136903762043081) (lf 17181909224) (lf 55528894275589)) (node (lf 16174686377) (lf 53332690001951) (lf 3277079) (lf 16174686377))) (node (node (lf 3422740499) (lf 1026932878649892996) (lf 128108608659657) (lf 3424613)) (node (lf 120407060603027) (lf 14430150867) (lf 62129856929895) (lf 1753174)) (node (lf 125905692565637) (lf 9150593986187708924056) (lf 1711436586065559612) (lf 125905692565637)) (node (lf 103366241058964) (lf 141302345474209) (lf 3309867) (lf 103366241058964)))) (node (node (node (lf 4630683653) (lf 8389107757) (lf 59930162274341) (lf 3195205)) (node (lf 46732801122309) (lf 7969930299079227113608) (lf 7449976939) (lf 3375481)) (node (lf 53328528777241) (lf 121510599237829) (lf 9445818463007429755056) (lf 53328528777241)) (node (lf 15637749897) (lf 53332555702301) (lf 3195139) (lf 15637749897))) (node (node (lf 1188989885655097348) (lf 4094107697) (lf 13208400238713586335814) (lf 3342667)) (node (lf 117108525670533) (lf 7315497029) (lf 62129722662957) (lf 3383707)) (node (lf 55528088969251) (lf 999917878962176198) (lf 8121147495) (lf 55528088969251)) (node (lf 62125695688749) (lf 123709890928797) (lf 3195149) (lf 62125695688749))) (node (node (lf 18119770142) (lf 11953868503918762827780) (lf 66528037642341) (lf 3277151)) (node (lf 10330428900450345582600) (lf 132505178579145) (lf 139104396091621) (lf 125355869110316)) (node (lf 125905424130211) (lf 136904298930389) (lf 2056315) (lf 125905424130211)) (node (lf 33538930286613) (lf 15034212570) (lf 3490073) (lf 33538930286613))) (node (node (lf 1220629) (lf 179226167279687) (lf 136904835915977) (lf 3359079)) (node (lf 85837127663781805736230924) (lf 14430134419) (lf 16108085482) (lf 126459138850916)) (node (lf 8412526037914533249156) (lf 14967070931) (lf 141304224522429) (lf 8412526037914533249156)) (node (lf 31339638497305) (lf 9445746396616225063072) (lf 3244337) (lf 31339638497305))))) (node (node (node (node (lf 141839281831940) (lf 8120639513) (lf 7181492323) (lf 3506485)) (node (lf 46731190509587) (lf 15436677319) (lf 132506789388457) (lf 3285391)) (node (lf 8117414155484147122316) (lf 51132995510293) (lf 62129856946225) (lf 2031736)) (node (lf 15436415138) (lf 1810525) (lf 1153060608667254972) (lf 15436415138))) (node (node (lf 13221601413) (lf 68723570745373) (lf 13134568226422339960868) (lf 3375433)) (node (lf 117108257235091) (lf 745549) (lf 16846282987) (lf 3506553)) (node (lf 15100813469) (lf 972894631594852500) (lf 1007715) (lf 15100813469)) (node (lf 129204227498147) (lf 68725718491165) (lf 3293443) (lf 129204227498147))) (node (node (lf 110511187370117) (lf 175925887369248) (lf 1908841) (lf 3391829)) (node (lf 17044108140563) (lf 15906513101) (lf 68726792429613) (lf 116558702215196)) (node (lf 24741763391493) (lf 123709622509781) (lf 206716307161192) (lf 24741763391493)) (node (lf 62125695672361) (lf 121510330736797) (lf 3293455) (lf 62125695672361))) (node (node (lf 1450145) (lf 125908377215173) (lf 57731139051561) (lf 3440993)) (node (lf 118757994471572) (lf 1728595) (lf 132507057627309) (lf 126455917625396)) (node (lf 95119098552453) (lf 136904298930377) (lf 2072827) (lf 95119098552453)) (node (lf 11363464594523139899412) (lf 1585320401457348688) (lf 3457315) (lf 11363464594523139899412)))) (node (node (node (lf 10872832132) (lf 1400987) (lf 15369789603) (lf 3408193)) (node (lf 46731190542357) (lf 44535120437257) (lf 136905372803273) (lf 3457393)) (node (lf 1318945) (lf 12544200348022960848916) (lf 13577312605488510992432) (lf 1318945)) (node (lf 10920724719606218129416) (lf 68725718605909) (lf 141303956250849) (lf 10920724719606218129416))) (node (node (lf 7231862348606289805445) (lf 12684992669) (lf 1062977070778040484) (lf 3490121)) (node (lf 86321931657349) (lf 1925339) (lf 68727060930667) (lf 3375485)) (node (lf 1351843) (lf 65427317907527) (lf 811059) (lf 1351843)) (node (lf 6936768500368374268044) (lf 139103322218715) (lf 3449251) (lf 6936768500368374268044))) (node (node (lf 13490266249) (lf 46734412161093) (lf 57731273498665) (lf 3539285)) (node (lf 1252047977422446610) (lf 8707854109071898083468) (lf 110016824881924623630434348) (lf 94569274638376)) (node (lf 55528088969221) (lf 123709622509769) (lf 206716307046456) (lf 55528088969221)) (node (lf 11879686313) (lf 1826911) (lf 3227925) (lf 11879686313))) (node (node (lf 1204243) (lf 117111747289221) (lf 66527500509225) (lf 3539297)) (node (lf 50029859659795) (lf 6107619411) (lf 139104127393965) (lf 1638472)) (node (lf 125905424130181) (lf 9150593986187843240136) (lf 68727732019293) (lf 125905424130181)) (node (lf 12617949348) (lf 1585320401323032608) (lf 3457321) (lf 12617949348)))) (node (node (node (lf 2483101701) (lf 4094074909) (lf 1053968771944571042) (lf 3522881)) (node (lf 29139004465157) (lf 12101532530700077006856) (lf 9150666052579048063144) (lf 3359091)) (node (lf 53328528793625) (lf 121510330785989) (lf 9445818464107210014928) (lf 53328528793625)) (node (lf 10920940896786848227336) (lf 68725987057749) (lf 141303889133792) (lf 10920940896786848227336))) (node (node (lf 40134925950981) (lf 139100905971885) (lf 1892455) (lf 3244363)) (node (lf 117108257235077) (lf 7315529805) (lf 68726792478765) (lf 3473789)) (node (lf 1351717) (lf 12618104422856248672278) (lf 2056403) (lf 1351717)) (node (lf 7449485359) (lf 139103053766813) (lf 3178761) (lf 7449485359))) (node (node (lf 13758603405) (lf 55530236715013) (lf 66527500755017) (lf 3195229)) (node (lf 10330428900450345598996) (lf 62128917192777) (lf 139104127639781) (lf 131952670539816)) (node (lf 88255274378863047984037892) (lf 119311441666201) (lf 17181909208) (lf 88255274378863047984037892)) (node (lf 3557187619) (lf 1576312652513886238) (lf 3408153) (lf 3557187619))) (node (node (lf 82814444134824463330082835) (lf 1026937276964839556) (lf 128108608659625) (lf 3457381)) (node (lf 14698127515) (lf 14698586323) (lf 62129856929839) (lf 125359358771296)) (node (lf 125906229436549) (lf 1794139) (lf 14020088513050138345532) (lf 125906229436549)) (node (lf 3825639465) (lf 141302345441441) (lf 3457325) (lf 3825639465)))) (node (node (node (lf 4630814725) (lf 8389107741) (lf 13134568226422340206660) (lf 3227973)) (node (lf 83418980732527781374738436) (lf 8560226109437932765320) (lf 7315742819) (lf 3408249)) (node (lf 6509830173) (lf 119311307415701) (lf 1007735) (lf 6509830173)) (node (lf 1044931881915941000) (lf 68725987057693) (lf 3227907) (lf 1044931881915941000))) (node (node (lf 1188989886728839172) (lf 3825606689) (lf 13208400242012121219142) (lf 3178833)) (node (lf 117110136348821) (lf 7315628109) (lf 68727060930637) (lf 1245208)) (node (lf 29140078338083) (lf 122060287959250) (lf 8121147479) (lf 29140078338083)) (node (lf 3288719401) (lf 139103322218701) (lf 3162383) (lf 3288719401))) (node (node (lf 1155209) (lf 11953940561512800755716) (lf 62129454227529) (lf 3318163)) (node (lf 88520954912905) (lf 16174948557) (lf 132507057823949) (lf 131952938975276)) (node (lf 99517413499043) (lf 123709622493337) (lf 8389615723) (lf 99517413499043)) (node (lf 33538661720085) (lf 15034212566) (lf 3522841) (lf 33538661720085))) (node (node (lf 15944596496403) (lf 179227241021511) (lf 136904835915945) (lf 3408231)) (node (lf 6936696433977169445004) (lf 14698569875) (lf 16108085478) (lf 131956697071716)) (node (lf 1384611) (lf 16846151899) (lf 1153060609606910172) (lf 1384611)) (node (lf 66524279119913) (lf 1859683) (lf 3375413) (lf 66524279119913))))) (node (node (node (node (lf 1204357) (lf 66524279021593) (lf 6913024035) (lf 3522869)) (node (lf 46732801122323) (lf 15436792007) (lf 136904835899593) (lf 3375473)) (node (lf 8117414157133615890572) (lf 1531274456545771588) (lf 62129856716849) (lf 2064508)) (node (lf 1384489) (lf 53332555817045) (lf 141304224751857) (lf 1384489))) (node (node (lf 11074183301) (lf 12685058221) (lf 128108474179749) (lf 3408201)) (node (lf 99516339626131) (lf 181426532859980) (lf 9224444023324234498218) (lf 3539321)) (node (lf 15100813465) (lf 990909030104334484) (lf 1007699) (lf 15100813465)) (node (lf 15772000427) (lf 105180088500219139439820828) (lf 3326211) (lf 15772000427))) (node (node (lf 110512261111941) (lf 175925618933792) (lf 62129454243941) (lf 3424597)) (node (lf 47830433718291) (lf 14832738501) (lf 59930162339885) (lf 125354795368476)) (node (lf 55528357437477) (lf 119311441764553) (lf 1693419988264484920) (lf 55528357437477)) (node (lf 7583703085) (lf 139103053717661) (lf 3326223) (lf 7583703085))) (node (node (lf 1712289) (lf 117111478853765) (lf 66528037642313) (lf 3473761)) (node (lf 118757524668552) (lf 5839167571) (lf 139104127590605) (lf 131953475846196)) (node (lf 125905692598437) (lf 123709622395033) (lf 2056427) (lf 125905692598437)) (node (lf 11363464596172608667668) (lf 12986944728738600452128) (lf 3178789) (lf 11363464596172608667668)))) (node (node (node (lf 1089541) (lf 137451571331226) (lf 15772475619) (lf 3440961)) (node (lf 29138736029701) (lf 12101532530700077023300) (lf 136905372803241) (lf 3482023)) (node (lf 18144022470681) (lf 1531274456545656852) (lf 13577312605488242360368) (lf 18144022470681)) (node (lf 10920940896786848227364) (lf 51133398294557) (lf 141304157634800) (lf 10920940896786848227364))) (node (node (lf 1122313) (lf 16980091053) (lf 1044961022799544484) (lf 3539273)) (node (lf 99516339658901) (lf 15705260236) (lf 62129722712109) (lf 3391869)) (node (lf 11476967587) (lf 52232641372183) (lf 679987) (lf 11476967587)) (node (lf 8707709976289488486540) (lf 123709890977949) (lf 3482023) (lf 8707709976289488486540))) (node (node (lf 110512261243017) (lf 55530505183301) (lf 66528037642343) (lf 3359063)) (node (lf 1253401) (lf 1712209) (lf 132507057873125) (lf 98967321215016)) (node (lf 29140078338053) (lf 136904298930391) (lf 141303956185305) (lf 29140078338053)) (node (lf 132503030833321) (lf 53332690034775) (lf 3211543) (lf 132503030833321))) (node (node (lf 1543675923) (lf 125908377182341) (lf 132506789404901) (lf 3375461)) (node (lf 1270064574955216914) (lf 5839151123) (lf 9298240007368016167116) (lf 1736788)) (node (lf 99517413499013) (lf 8265118743802991411352) (lf 1711436586065690716) (lf 99517413499013)) (node (lf 12617949332) (lf 141302345490653) (lf 3506473) (lf 12617949332)))) (node (node (node (lf 4630585349) (lf 8389107765) (lf 1876069) (lf 3547567)) (node (lf 46731190509573) (lf 128106595147913) (lf 8855486620552901755048) (lf 3252619)) (node (lf 6509830175) (lf 121510330785941) (lf 9445818464107209818288) (lf 6509830175)) (node (lf 89464347826477860678565896) (lf 53332555767837) (lf 3162371) (lf 89464347826477860678565896))) (node (node (lf 40134926082057) (lf 139100905971869) (lf 108203214782563847118798918) (lf 3260747)) (node (lf 117110136316053) (lf 5436448781) (lf 68727060930661) (lf 3506557)) (node (lf 24741763391523) (lf 12618104419007622332438) (lf 1859795) (lf 24741763391523)) (node (lf 1450033) (lf 123709890928845) (lf 3211529) (lf 1450033))) (node (node (lf 95118293049477) (lf 55531042086981) (lf 66527500754985) (lf 3277149)) (node (lf 10330428896601853558792) (lf 1513262256791060552) (lf 130307900350637) (lf 1376296)) (node (lf 95119098552483) (lf 136903762043033) (lf 16712007896) (lf 95119098552483)) (node (lf 3557187603) (lf 1576312102422495262) (lf 3424537) (lf 3557187603))) (node (node (lf 10403094675) (lf 1630279) (lf 136905372803303) (lf 3506533)) (node (lf 1286173) (lf 14295916691) (lf 62129856897071) (lf 126458870415456)) (node (lf 6641602578041397330052) (lf 6376104027) (lf 1711436585126035516) (lf 6641602578041397330052)) (node (lf 3825639449) (lf 9445746397716005191888) (lf 3178801) (lf 3825639449)))) (node (node (node (lf 10000343173) (lf 33538661785629) (lf 13134568226422340206628) (lf 3211591)) (node (lf 83418980840616371454885892) (lf 8560262138234951729288) (lf 7315742763) (lf 3424633)) (node (lf 6509830169) (lf 121510330671253) (lf 974947) (lf 6509830169)) (node (lf 58827026571307) (lf 68725718556749) (lf 3252619) (lf 58827026571307))) (node (node (lf 10268778629) (lf 1441184869865881632) (lf 15638257863) (lf 3211601)) (node (lf 117110136283269) (lf 6241755149) (lf 68727060930605) (lf 92369446043676)) (node (lf 55528357404707) (lf 118761685926086) (lf 7986798679) (lf 55528357404707)) (node (lf 62125695688745) (lf 123709890863261) (lf 3211535) (lf 62125695688745))) (node (node (lf 1319053) (lf 11953940565911115702276) (lf 62129454227497) (lf 3342687)) (node (lf 119307280490633) (lf 132506252353737) (lf 132507057823917) (lf 1409068)) (node (lf 125905692565667) (lf 136903762026697) (lf 8389615707) (lf 125905692565667)) (node (lf 11363464596172608782372) (lf 14967062742) (lf 3195163) (lf 11363464596172608782372))) (node (node (lf 29138736029715) (lf 179227241136199) (lf 128108608430249) (lf 3457383)) (node (lf 8117288054694580748428) (lf 981902380739747986) (lf 16040935654) (lf 1867876)) (node (lf 15503532195) (lf 14967070875) (lf 1153060609606910140) (lf 15503532195)) (node (lf 66524279119897) (lf 6913040483) (lf 3391797) (lf 66524279119897))))) (node (node (node (node (lf 1335429) (lf 2056381) (lf 15504023779) (lf 3350935)) (node (lf 15944596496389) (lf 1646665) (lf 136904835899561) (lf 3408241)) (node (lf 2214846487) (lf 1531274456545771540) (lf 62129722499121) (lf 2214846487)) (node (lf 26940786647049) (lf 68725987057755) (lf 141304224751841) (lf 26940786647049))) (node (node (lf 13221666949) (lf 12685058205) (lf 130307497435301) (lf 3424585)) (node (lf 117108525670547) (lf 1794253) (lf 1941613) (lf 3187075)) (node (lf 1335331) (lf 990910679573102740) (lf 1007667) (lf 1335331)) (node (lf 1417261) (lf 105181121517887267174711324) (lf 3350935) (lf 1417261))) (node (node (lf 11342651529) (lf 1441184869865881632) (lf 66527500755045) (lf 3473749)) (node (lf 47830836387863) (lf 15906480325) (lf 68726792233005) (lf 138548935098396)) (node (lf 29139809902597) (lf 136903762043093) (lf 206716307161144) (lf 29139809902597)) (node (lf 7583703081) (lf 139103053652125) (lf 3490067) (lf 7583703081))) (node (node (lf 1712305) (lf 125907571875973) (lf 66528037642281) (lf 3490145)) (node (lf 118757994471560) (lf 6107603027) (lf 139104127590573) (lf 1474612)) (node (lf 99517145063557) (lf 136904298930329) (lf 2056411) (lf 99517145063557)) (node (lf 103915996881045) (lf 1585320401457348640) (lf 3408169) (lf 103915996881045)))) (node (node (node (lf 872488965) (lf 1548349) (lf 15504007331) (lf 3473729)) (node (lf 46730922074117) (lf 12101532526851584983048) (lf 132506789159081) (lf 3506545)) (node (lf 2214846493) (lf 121510599237843) (lf 13577312604388730732592) (lf 2214846493)) (node (lf 10920940892388331913224) (lf 68725718605853) (lf 141304157634784) (lf 10920940892388331913224))) (node (node (lf 22541666164741) (lf 16980091037) (lf 1062975421309026468) (lf 3162443)) (node (lf 117108525703317) (lf 5436448837) (lf 68726792478821) (lf 3416479)) (node (lf 15235063971) (lf 65427317907479) (lf 13651140118577370775602) (lf 15235063971)) (node (lf 8707709974640019669132) (lf 139103053766869) (lf 3514795) (lf 8707709974640019669132))) (node (node (lf 1207006484530044932) (lf 55531042054213) (lf 62129454243913) (lf 3408215)) (node (lf 18143619768329) (lf 53331750395977) (lf 139104396091627) (lf 109962437656616)) (node (lf 55528894341157) (lf 123709622509721) (lf 140754200363224) (lf 55528894341157)) (node (lf 16174686381) (lf 53332690034719) (lf 3227927) (lf 16174686381))) (node (node (lf 1812127763) (lf 954875284611965060) (lf 136904835916005) (lf 3391845)) (node (lf 10537361555) (lf 6107586579) (lf 1957999) (lf 123159664394326)) (node (lf 125906229502117) (lf 9150593986187843141784) (lf 1711436586065690684) (lf 125906229502117)) (node (lf 12148048020) (lf 141302345490593) (lf 3522857) (lf 12148048020)))) (node (node (node (lf 2483200005) (lf 4094009373) (lf 59930430971941) (lf 3178821)) (node (lf 46732801187861) (lf 8560262142083443769540) (lf 1925227) (lf 3309943)) (node (lf 2214830105) (lf 117112149942421) (lf 9445818464106941382832) (lf 2214830105)) (node (lf 15637815465) (lf 68725987057741) (lf 3187075) (lf 15637815465))) (node (node (lf 1188972293469052932) (lf 139100905906333) (lf 13208400242012188368994) (lf 3293515)) (node (lf 99516339626117) (lf 6241755205) (lf 62129722662989) (lf 3539325)) (node (lf 29139809902627) (lf 12618104422856248573974) (lf 16779067602) (lf 29139809902627)) (node (lf 3288719405) (lf 139103322218709) (lf 3227913) (lf 3288719405))) (node (node (lf 112711552966797) (lf 55531042021381) (lf 57731273269289) (lf 3211615)) (node (lf 10330428900450345598984) (lf 1513271052884082760) (lf 139104127639725) (lf 98967589650476)) (node (lf 99517145063587) (lf 123709622493385) (lf 140754200363224) (lf 99517145063587)) (node (lf 1482805) (lf 123710025195735) (lf 3473689) (lf 1482805))) (node (node (lf 115459056894099) (lf 56630687899719) (lf 132506789404873) (lf 3539301)) (node (lf 85837127663781805736280084) (lf 14698602707) (lf 132507192090855) (lf 1835104)) (node (lf 8412490009117514285188) (lf 6376087579) (lf 141304224653533) (lf 8412490009117514285188)) (node (lf 8120639541) (lf 9445746397716005191840) (lf 3211569) (lf 8120639541)))) (node (node (node (lf 11074084997) (lf 68723570810925) (lf 13134550210374361710628) (lf 3227975)) (node (lf 86321931657363) (lf 8560262142083443769480) (lf 109412288176133265261609002) (lf 3449251)) (node (lf 10805813401) (lf 990910679573217476) (lf 974931) (lf 10805813401)) (node (lf 1342097980676988962) (lf 51132995575837) (lf 3260675) (lf 1342097980676988962))) (node (node (lf 11342520453) (lf 175925887434800) (lf 16040911047) (lf 3244369)) (node (lf 7822230218758660702340) (lf 14027432133) (lf 62129722466349) (lf 94568469331996)) (node (lf 55528894275619) (lf 122060287959238) (lf 1684412239321022550) (lf 55528894275619)) (node (lf 7583703087) (lf 139103322218653) (lf 3244303) (lf 7583703087))) (node (node (lf 1712269) (lf 117111747322053) (lf 66527500738633) (lf 3375457)) (node (lf 87971199090824) (lf 15101206729) (lf 139104396091597) (lf 116560312827956)) (node (lf 125906229436579) (lf 119311307448473) (lf 16980599019) (lf 125906229436579)) (node (lf 11363464596172608782356) (lf 1843297) (lf 3391773) (lf 11363464596172608782356))) (node (node (lf 46730922074131) (lf 127008023060679) (lf 136905372803301) (lf 3359083)) (node (lf 8117414157133615939732) (lf 1744981) (lf 1974385) (lf 1884262)) (node (lf 1892521) (lf 14698569883) (lf 1153060609606779068) (lf 1892521)) (node (lf 3825541145) (lf 7181475939) (lf 3424565) (lf 3825541145))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc7a383c1c5047d 0xf341f3470984c6 0xe641f5470b8712 0x82c0d6470d85a2) (w 0x1a9c2fa420b8456 0x1abc2fe45f58b76 0x1a6a388c69b0e1f 0x1c5635687138d5e)) (q (w 0x17fa38bc56f0a8a 0x1a5431947198b56 0x1c6e00182a50b36 0x184a38ec6af0c85) (w 0x1a3433946138b62 0x1074390c6010e3f 0xc2ce859a8e47 0x166435485bc8b37))) (q (q (w 0x18322cec00300b2 0x1c9e34e87258d3e 0x1cae2a487298482 0x104a396c48d0aa1) (w 0x240bb472f825e 0x1ae433c4177800a 0x1cce1b085528e63 0x182c39ac6af0d59)) (q (w 0x1ce612085710e6f 0x90239dc6af0c15 0x47439c473d8e6e 0x1cfe2d786488e73) (w 0x10aa3a0c7190d61 0x5bc215474389ba 0x924184474589ba 0x1d2623f87428e8f)))) (q (q (q (w 0x18142a485b10d49 0x1d360a781dc8e97 0x7723a7c05100d1 0xe6c1f347518282) (w 0x1642d385c48ea7 0x171602881b08b4f 0x16ca3aac0bb03e1 0x16401d85bb0d4e)) (q (w 0x14be349852e8eaf 0xc82349c3a10ae1 0x180a3acc0a305ea 0x1abc2e9475b8e7e) (w 0xbc419c475d8bfa 0x18162d886048ebf 0x16023b0c2f30a6d 0x45c1234763878a))) (q (q (w 0x1d9e17a85368ecb 0x9123b4c69f0d39 0x46c121476b83fe 0xe5408d83e68edb) (w 0x1dc611481ec8edf 0x7b23b9c22903d5 0xbc419e47758152 0x1de635786608eef)) (q (w 0xd842aa477b8d5a 0x153421283228efb 0x199e3348666884b 0x1e061f3877f8c22) (w 0x15423c1c737048d 0xedc190478588de 0x1e261e2857e8f0f 0x18c23c5c47f0a9d))))) (q (q (q (q (w 0x16415285bd0d52 0x1a1635c86848f1b 0x7b23c7c3470aa5 0x11bc2a74791816a) (w 0x19c634f86708f27 0x15123cac2f500ed 0x161c2ab4797889a 0x1e6e38e869a8f33)) (q (w 0x1e761af80a301c9 0x15f23cfc70f0c15 0x1cec33747a189ce 0x1de63bc86428e77) (w 0x2840f647a387d6 0x177635485dc8f4b 0x9123d3c3950619 0xb9418447a98e4e))) (q (q (w 0x1eb62d586628f57 0xafc13947af87d6 0xc82139c29f053a 0x13842be42bf85e6) (w 0x1ece0ab81ea8f63 0x1a1c3dac6af0cdd 0x1ee628784230f6f 0x17ca3ddc7130cdd)) (q (w 0x16c42f045f38d1a 0x1ef62d686008bc3 0x191a3dfc6690d69 0x107a3e0c6730d1a) (w 0x1f160f087c38e42 0x1f1e1fe8447083d 0x1aca3e4c2630859 0x14942b847cb8d1a)))) (q (q (q (w 0x91a3e7c30b0f9b 0x9fc19e47d18e4e 0x16a434d85428fa7 0x1f5e2d686a08fab) (w 0x1e623ecc6730a8a 0x8cc0f547db86ce 0xb1c162857a8fbb 0x1f860e6819a8fbf)) (q (w 0xe0c2bd47e382c2 0x1e7c0f247e5894e 0x177a3f4c2470fcf 0x56c3ee45df8d5e) (w 0x1fb60ad81f08fd7 0x101c21447ef8466 0x1fce3cf82468fe3 0x66a3fac3690aad))) (q (q (w 0xc223fbc1cd02ca 0x1a1433c47f98eb6 0x1a163ec87c68cf3 0x157c3fdc5610559) (w 0x1ffe245854e8ffb 0x1c12400c22f0afd 0xbc419048038ac6 0x201e0578805878a)) (q (w 0x151a404c1a10419 0x182c121480b8fa2 0x203e32185a9101b 0x143a318c6310549) (w 0x3bc3ca48118f6e 0x20560b081ea9027 0x10a240bc0a70649 0x149c2b8481984c6)))))) (q (q (q (q (q (w 0x2076171833a9037 0x1f3a40fc5890f61 0x16ac2d786b10c92 0x19122d5c5ff0c06) (w 0x191635885af8d3e 0x149c29685710616 0x78e1c985ab03c6 0x772185c46b0a95)) (q (w 0x149c2d5c41f0e42 0x117c37e47218a46 0x14b418447cf8a96 0xf62410c09103be) (w 0x137c3fd482386fa 0x1fee2c1857f099e 0x15ba412c69f0d61 0x1aa42cc48278e82))) (q (q (w 0x20ae1fe841c9053 0x165e2cb862f0549 0x10a2317c2f10fa5 0x20be266882d8812) (w 0xce2418c2f3063d 0x110219cc3d705ee 0x144a1ebc4f7081a 0x14ec2a34833899e)) (q (w 0x5ac136842c906b 0x98c238842c906f 0xbcc1924839880e 0x165435385c89077) (w 0x15ba04dc0030136 0x87c0ee45c98e2a 0x193635c864c907b 0x20ea41fc09103c9)))) (q (q (q (w 0x1c440ee483b875e 0x4743c1856e9083 0x15f416287fc9087 0x148c2b747fb8ff6) (w 0x1c440ef47fd883a 0x11a41698290908b 0x8b40d281ae908f 0x212e39285d49093)) (q (w 0x1762426c2670859 0x15c0d8484f8cd2 0xa942d0863490a3 0x152a31ac6550b43) (w 0x1f4c37f4655908a 0x151a42ac53910a7 0x114c2a44845908a 0xc2242cc53910af))) (q (q (w 0x11cc215485b8122 0x217609981e088e7 0x36242fc5390dfd 0x12142a74861806a) (w 0x219617286f090c7 0x2182433c1c70fd1 0xd542a948698232 0x21b6127830c90d7)) (q (w 0xc22437c24f0f55 0x1072438c41f0a52 0x21b2439c3fd0972 0x21de04b8875872a) (w 0x108a43cc11d01a5 0x155243dc24f08b6 0xff420d487d86d2 0x22063da85e690ff))))) (q (q (q (q (w 0x220e2f5868d0bad 0x19be321866f10e1 0xa92442c1170481 0x1f0418446338c66) (w 0x152428e851f083e 0x16a633785a90d36 0x17a2337c2d307d5 0x161c37b47258e4a)) (q (w 0x22260458868910f 0x222e10087d10615 0x7c2446c46d0855 0x5a40f5488f82de) (w 0x17a634f85e89123 0xc1a392c7250329 0x14ec17285490f36 0x225600481829127))) (q (q (w 0x46c3e8c7d10a95 0x22662758850912f 0x16431d86a70b75 0x16b62d685ea9137) (w 0x153a3ebc7d70bd5 0x2ec0f6489d88f2 0x22864208548913f 0x362445c1c11115)) (q (w 0x16f402c48a38eba 0x71410187d08b7b 0x16c62d885da914b 0x152a2edc0bb0d91) (w 0x22a60f088a78e22 0x1752455c1b10db9 0x1efc2ec45d58d3e 0x19ce3e586728bb3)))) (q (q (q (w 0x19cc20d47cb8ada 0x17d62fa8058915b 0x10b2457c2770871 0x12d437e48b1890e) (w 0x22ce24684870e02 0x154a45ac1490df9 0x191418348b7869a 0x17ae3de85ea9173)) (q (w 0x14b418347bd907e 0x190c45ec1e11177 0xb4c14948bf8bfa 0x21fe127887e9183) (w 0xc1a461c1f503c9 0xd8c2ab48c58a4a 0xe4c18345578916 0x100c202871a918f))) (q (q (w 0x2326026829c880b 0x106a465c3690922 0xb9412783090f82 0x233e339841c919b) (w 0x23460fe809101b1 0xb4c2a587af0d39 0x234e11386c88f5f 0x22ae25384c31155)) (q (w 0x15c246ac1c10fa1 0x151a46bc8c70c8a 0x17242a548d98e52 0x151a2e4c459096a) (w 0x7a2389c6ad0e26 0x8b436e48db844e 0xbc41a2832091bb 0x3643ae81de91bf))))))) (q (q (q (q (q (q (w 0x23862c385528ebb 0x11740ca48e386c6 0x122c2c848e58292 0x7c2473c5550aa6) (w 0x205436e48e9844a 0x83c10a82190dce 0x18e631c82a4902b 0xdba475c39b0ae1)) (q (w 0xf14192832705e2 0x25c45d884491db 0x151c34d86af0c86 0x23c604b86ec91df) (w 0xc1a479c2f90675 0x23d60ef875b8eb6 0xf6247bc2130dcd 0x23e619e833f05ee))) (q (q (w 0xc12328c7ad0ca1 0x1a542db47ad8f36 0x1a7434f86888b6f 0x186e34a861a91f7) (w 0x23f635385950005 0x23fe028811f0209 0x240617583cd0661 0x47c481c04701bd)) (q (w 0x5540d081aa920b 0x241e1e5833a82ab 0x242629087131035 0x20962ff88250ae1) (w 0x242442281df0a36 0x243634d85469217 0x243e296851f1089 0x77a488c7130ae1)))) (q (q (q (w 0x12042144825904a 0x245623385449227 0x1ac42a3851b0ae1 0x17fc357869f0d36) (w 0x7ec48487510bfa 0xb4c28745fd843e 0x242617283348bff 0x245e2b885250609)) (q (w 0x1a7c35786b10c86 0x15d2321c69d0d36 0x15d2324c6490f7e 0x193434c469d8e26) (w 0x1efe04b88928e27 0x246636784550dd1 0x246423584530da1 0xc1c03c80e29233))) (q (q (w 0x1b5248dc6f105ca 0x5fc42f491d82fe 0x1ab63ea86ac923f 0x107a3eac2e5060d) (w 0x10c2180c5290602 0x1eb42a349218492 0x138c28a47ad85ca 0x248e02880fa8a2b)) (q (w 0x17023a7c2e10e9d 0xb407045c18d06 0x249e13f833e924b 0x1374494c1650861) (w 0x24b618083049257 0x10c2492c9250329 0x24c6124892f89ba 0x148428f875b03c1))))) (q (q (q (q (w 0x22fc357869b0a8e 0x22fe0a486fa8d5f 0x15b2357c0910d5d 0x13407447158e2a) (w 0x1e40ed89249267 0x22e645c8570924b 0x24d62b8874103c9 0x30245dc8bb03bd)) (q (w 0x1ac42b84937800e 0x1d3e024874e9273 0x1522297c6b90a5d 0x14ac0f0493b88d6) (w 0x1a9c2f2493d883a 0x165600181530b2a 0xa49fc52b0839 0x9405f45998b32))) (q (q (w 0x51c2cd40bf80ea 0x17324a0c1d503a6 0x162414c0031052 0x9fc46445c18b82) (w 0x250e13f84409193 0x155a4a2c8c50ae1 0x120c3fb45578b16 0x251e223882a8fef)) (q (w 0x1eba424c4d71091 0x76449247af88ca 0x16962d2800283b3 0xa2cfc59f0005) (w 0x16fc02c40038b46 0x16ee2dd80588b47 0x1ca02cc5c300b1 0x178c09440738b8e)))) (q (q (q (w 0xa9631b82a48253 0x14fa24fc67f093d 0x1ae424f453f8d2e 0x16fe3468628893f) (w 0x1a2a2e1c68d0cf9 0x1a3409445c78d1a 0x178e334862a8253 0x189a039c66900e5)) (q (w 0x18542f746278d3e 0x16ee35385ba8bdf 0x18622dcc6a90b71 0x1aa432946158d52) (w 0x166635485988c33 0x187a314c6a90c61 0x1a542e5461f8d2a 0x173e34a85ce8b97))) (q (q (w 0xa2cfc6830b3d 0x196c02c40038cb6 0xa9632d82a480b3 0x21522d2c6070b49) (w 0x1344156460786a6 0x54a318c1ad0c57 0x166c2f286330982 0x156c319415391fa)) (q (w 0x15d42b7838f0746 0x18de0c0800a8bcb 0x7542cd465390be 0x102429b465b83a6) (w 0x19f62b383808cd3 0x9b401484ed0361 0x19fe051890289db 0x171232ec5a70cb9)))))) (q (q (q (q (q (w 0x12ac3c645c58456 0x14cc1904683837e 0x1a360a281948d17 0x1a562c284750a9d) (w 0x9ba34bc84b01b1 0xb1e216842b058e 0x143a34fc46f080e 0x51443946a7838a)) (q (w 0x1ae601a88468d53 0x143a40ec3cb1039 0xc0c1f54855894e 0x11a416988610526) (w 0x1542181c11d006a 0x240e2c2887388ea 0x7b2492c2d10f19 0x16fc2eb4949814a))) (q (q (w 0x252e0ad81ea8baf 0x21ea4a6c3510a9d 0x2440ef487b8972 0x182c3878750929f) (w 0x254e2f7862c92a3 0x6524aac2e9060d 0x160a4abc03508d2 0x13842c14959894e)) (q (w 0x118c127887092b7 0x257e1fe843892bb 0xd444b0c4790aa9 0xe141c8863892c7) (w 0x259e127841e92cb 0x70c25c82d30f71 0x21404c871a8f73 0x13e627c844092d3)))) (q (q (q (w 0x189c2ea81ff0605 0xc0e30886670c1a 0x10aa426c1731099 0xc1a4b5c40708de) (w 0x1a3a4b6c08b072a 0x4ac0c1468f8cce 0x474181824492df 0x10724b8c1ff038e)) (q (w 0x1f0420e4973828a 0x1c744364975828a 0x1ed431249778ba6 0xe544bb888892f3) (w 0x165c31d48898116 0x112c20e463b85ae 0x5043f4497787fa 0x784296885a92f7))) (q (q (w 0x19dc33a86050e7e 0x1e7c0ee497d883e 0x157c269858092ff 0x98423884289303) (w 0x244e13089129307 0x26161738385060d 0x261e25483ff0839 0x12144c4c3510aa9)) (q (w 0x26361b188629317 0x63a4c7c36312c1 0xc0c12348819102 0xc0e0e381ff023a) (w 0x2dc4c8c16d03d1 0x108c12a86289327 0xc042974995930e 0xc1a4cbc1390802))))) (q (q (q (q (w 0x34a4ccc2e706ea 0x16024cdc1110212 0x267e37e899d89ce 0xadc18449a18dba) (w 0x1ea42a549a3860e 0x1bea3d4c467038e 0x162437b46fb89ce 0xf9a4d3c701134b)) (q (w 0x46c12043cf879e 0x4e609c841c9353 0x1b624d5c65b0c65 0x1bea36dc6db09b2) (w 0x13642bd46fb89c2 0x26be124842e935b 0x261c4ca84b70c51 0x26c602a802a932b))) (q (q (w 0x26ce017814b0329 0x9bc4dac40b085d 0x26e62788434936f 0x8fa4ddc2f70a6d) (w 0x100409c49bd8e4e 0xe9631a83a48273 0x18d636e82310d91 0x13244dfc2a50d01)) (q (w 0x270624c878c8993 0x1c7412b814b10e1 0x10042cd48718f6a 0x14a421c49c38c66) (w 0x271e1ff841a938b 0xf9a4e4c1b30319 0x25ca083c1070212 0x71c11f49cb87fe)))) (q (q (q (w 0xc1415782d6939b 0x273e08e839307d6 0x210a4e8c4070e89 0xe4c48849d38382) (w 0x1ac42d7830493ab 0x13dc13082ac93af 0x9fc2208339052e 0x1bc420382dd0696)) (q (w 0x98629d885f0dd6 0x1d9239cc3930e71 0x16fc3234765838e 0x8c405281f093b3) (w 0x277617c87d293b7 0x1afc4efc9490015 0x12141b185548d7f 0xe2c4eb857093c3))) (q (q (w 0x45c43049d785ce 0x1d124f1c1ff0116 0x14a418247458816 0x279612784630836) (w 0x16924f3c4c312e5 0xc0431c89970296 0x12bc296851f05d2 0x27944eb83050982)) (q (w 0x1aac127846310da 0x15c435886710b5e 0x8c40f549978726 0x4cc0c549d782de) (w 0x279603c818b83de 0x1d040ee49e981b2 0x12d40a4856f0e83 0x1c7c359856e93d7)))))))) (q (q (q (q (q (q (q (w 0xfec27784348d67 0x92416684290a26 0x9dc29e828f0522 0x171c28744ef88ae) (w 0x27b62ea86628a27 0x1c3c4f7c60b1399 0x27ce0a489f1907e 0x1e0c2ba49f583fe)) (q (w 0x27de29a83228f07 0x14560e782db0a29 0x167606380c50b39 0x27e617582ed0e35) (w 0x3624e5c4b11395 0x9c2017c02f010e 0x241c1f34087804e 0x5244be49078cce))) (q (q (w 0x27ee3fc81e092fb 0x5244be852b0a52 0x170c307497d83f2 0xa66124829893fb) (w 0x2086387871d1041 0x5844ffc22503d5 0x10d4280828c9403 0x190432387310b7e)) (q (w 0x14f413b88cd0f56 0x27ea280c24f07fa 0x7824fdc013002a 0x6c42d4a0382a2) (w 0x174c387871d03c2 0x27ee04689fb01b2 0x1fa412380130d2d 0xd1c3af4697811a)))) (q (q (q (w 0x28162e3860e8ebf 0x42c0744a078a1e 0x282e24885549413 0x39c072811f0181) (w 0x28362b189ac8183 0x115c392c725048d 0x5c40054a0f806a 0x71c4ab4a1182ba)) (q (w 0x16fc3324a1383fe 0xfac347850e8b7f 0x65444180d68ccb 0x8f2347c463006a) (w 0x14c42144a158c1a 0x1fee26c857d0ff6 0x285e218831b0aa9 0xe54169811b0cc9))) (q (q (w 0x2866159878c8ccb 0x255a4bec09112f9 0x1f041824a1b8bd6 0x19e633c84348f83) (w 0xc1a3b5c11d0ed5 0xd7444e4a1d8e3a 0x28863cf81de943f 0x288e16984690a19)) (q (w 0x1542512c6790a19 0x9dc21a4a2788f6 0x28ae014826e9453 0x25a61c2839112d1) (w 0x25324bbc14912ed 0x1cc421a494d8916 0x28be1d78320945b 0x10d2518c40d0a6d))))) (q (q (q (q (w 0x2b40f64a338a52 0x28de178831e946b 0xc1251cc2e50661 0x8d40f647798ef2) (w 0x25ac51584289477 0x28f60b087dc9457 0x65251fc1410329 0x17a42ea80d903b6)) (q (w 0x198c309824703b7 0xb4c1f44a418cd6 0x291610c823e9487 0x26a523c0b503dd) (w 0x19cc2ba4a498032 0x4cc107841d1497 0x150a526c1ef03da 0x147429187158e2a))) (q (q (w 0x29460b781ee949f 0xa42328c6510661 0x322529c44f04ee 0x13d45124a5580da) (w 0x284a512c44f04ee 0xd4450547bd8f7a 0x287650e866094af 0x231a4ecc9d90525)) (q (w 0x235a52cc2e50122 0x77a46bc2e50726 0x15524a0c1e51282 0x156c2b74a5b86ba) (w 0x6fc341878d14bb 0x29762558a5c8d07 0x143252fc49114b5 0x14da530c45109ea)))) (q (q (q (w 0x1e40f24a638622 0x20e4193813314cb 0x1fe40f24a6784c6 0x11740a4818c8ff3) (w 0x29ae03c80e894d3 0x18ca536c24f12f9 0x14943ad4a6f895e 0x24440d8571129e)) (q (w 0x18142d788ba8eb7 0x2443ad86b70d62 0x24c609989308eb7 0x15b2538c47f0aa1) (w 0x1542539c41b0a46 0x5244154a75890e 0x24fc0ee482b896a 0x196c03e81de94ef))) (q (q (w 0x16f42d1859914f3 0x1ffe1ae87fe94f7 0x77453ec08d0cb5 0xe0c1904a7f9186) (w 0x228c4614a8180f2 0x7d404481171147 0x2a16291841a9507 0x10e42e1c5c30c8d)) (q (w 0xf441e6878c950f 0x194632883e29513 0x1552545c7350c9d 0x1c844cb4a8d88de) (w 0x2a3e2318149049e 0x15bc15d83870c65 0x15742b84a918ae2 0x155254ac3871527)))))) (q (q (q (q (q (w 0x2a2c2b84a97890e 0xa32545c55d1202 0xc9a4bcc41b12f2 0xf4444d4a99815e) (w 0xe4c1f3489b939e 0x9241718304939f 0x2a7608e89ce9537 0x15c254fc1330859)) (q (w 0xf4a540c1df1502 0x1f3446343d38cae 0x195e39a871d0726 0x15ba3e6c11d048d) (w 0xc82259c55b0966 0x1552550c2f1068e 0x11542a24aa3868e 0x2a142b74aa58a72))) (q (q (w 0x2aa60e68850954f 0x250e27b840d1285 0x2aae1e384df0b01 0x1fc24e8c46d13a1) (w 0x4fc2cd4aad88da 0x774295841e955f 0x2ace04081de9563 0x4fc0a8865b0b32)) (q (w 0x11840a488a0956b 0x10da55bc51d0a56 0x158c2bf41b38366 0x9243e181e49573) (w 0x1f0e190831f00f2 0x1da40ef85210a8d 0x2aee305860d0e1e 0x84c0fb839511dd)))) (q (q (q (w 0x2afe3dd841c957b 0x185e47e861704b1 0x2b060c687d70a91 0x130c41e85270add) (w 0xe8c5374ac3829e 0x206c2cd856f071e 0x204049852703a6 0x29be11081e503ba)) (q (w 0x242a549c38f1525 0xe6c11081fd0112 0x2b1e1a48776958b 0x15224e1c3ff1385) (w 0x2b26290852b157e 0x2b2e18485290835 0x2b362ad84af0add 0xe02567c2310ea9))) (q (q (w 0x8fa03ac2fb00ea 0x8541c0c1c703e6 0x83c1c188f495a3 0x1b9a3fdc7fb135a) (w 0x1bf437586ed10ee 0x26b60fa824090ef 0x1f52536c46314d9 0xe4c2b84ad38742)) (q (w 0x38c00e80e695ab 0x1e1e1a1878695af 0x2b66046803101b1 0x2b6e08e81ff10c1) (w 0x24964928505093d 0x2b76248804b0335 0x10da56fc04d0335 0x13f221bc3fd088a))))) (q (q (q (q (w 0x146628c85170942 0x1642570c23103d1 0x6d456e4ae386c6 0x1554571855095bb) (w 0x83c03c88d695c7 0x2b960fa86e691af 0x107250eca1d07cd 0x1542573c3fd088a)) (q (w 0x2a40054ae98922 0x1aea576c32115d7 0x71436e4aef95ca 0x2bbc56e816115e3) (w 0x1c042c2870495e7 0x199c44d89ce95eb 0x15d435886b50b5e 0x130c0db82e50726))) (q (q (w 0x8ec57a86dd0dda 0x297c14386f70472 0x12442aa836302c2 0x2bcc37881690dfa) (w 0x1aec5748aef14ae 0x295c378423995ba 0x7bc46b81ea8477 0x1adc30982428d6b)) (q (w 0x1b7426182190aea 0x4740b481610dfa 0xad431d489b8726 0x1b241f585e101f2) (w 0x231c11386610c96 0x157403c820f0cae 0x1ad40f781eb0ab6 0x1bb417283931136)))) (q (q (q (w 0x1aec37b811d14be 0x8ec11c82870aae 0x12442a8870115ea 0x1ad60b381e8856b) (w 0x226e00580a50d89 0x1b244b68217101d 0x58400586dd014a 0x7ac0f6815702ce)) (q (w 0x124408e8ae30452 0xb9415a84ff0472 0xad61b18a0a8473 0xc1a11cc2390dee) (w 0x192604583a10c92 0x8ea407c22703d9 0x297c37642398472 0x2dc35a42398472))) (q (q (w 0x55c0b3800a8477 0x1e6246bc7750d6b 0xe5450e479986c6 0x8e435d49cf8236) (w 0x1140b5819a8473 0x1aec11c8ae4943b 0x27164e283348473 0x20dc05c85350649)) (q (w 0xfc0b1819a95bb 0x4cc0f74ae98396 0x1dec2ba4af380f2 0x1dee08c839b07d6) (w 0xc8c19082c504e1 0xe0c525841a95eb 0x2bde19183210492 0x2be61e183b10559))))))) (q (q (q (q (q (q (w 0x20dc1368add0812 0x1c7439a8916906f 0xbd435a81ee922f 0xe4c525887e95bb) (w 0x19e633c850895f7 0x14023bdc2d30ef5 0x2dc44d4afd8116 0x94c38d489b8d8a)) (q (w 0x2f40f74aff849a 0x2b345484b0182ce 0x11241fe88ae9607 0x8ac0778102960b) (w 0x7bc00e819a960f 0xbe41a0401d82ce 0x198403c86569613 0x208c54e8077102a))) (q (q (w 0x5fc1418b090796 0x205637b800b05f2 0x5ec40a81d10039 0x162c246823915ca) (w 0x161438286bb0e5a 0x123455186ed0e5a 0x1cbc1038536803b 0x1cbc3b042078552)) (q (w 0xf22397c2ab0ace 0x81c13843c9840e 0xbd439783c9064a 0x5a4113817f0016) (w 0x161457581ef03da 0x5ec1b68b010b16 0x162c24682390aaa 0x15d200ec01d0e5a)))) (q (q (q (w 0x11244af42078e6a 0x1aec00e8ae48793 0x1e8c0458874803b 0xcf2397c119072a) (w 0xbc41a3847b0506 0x12e457347619546 0x276418247a3829e 0x12845318428902b)) (q (w 0xa0422084f90946 0x28aa251c40706da 0x110427c82a90942 0x1d1c21642a9880e) (w 0x15f21fdc3fb0a52 0x1224416474789a6 0xbc41b8482d84c6 0xcd21a0c34111f2))) (q (q (w 0x21d632687311466 0x257e1fe84490839 0x2a3b2c1ff0ec9 0x8ee4a487b30476) (w 0x4040cd80bf0209 0xa6c02f806700ca 0x1c141c1822f0096 0x296418386c90492)) (q (w 0x12440eb896d10b6 0x334172809105fe 0x14ac222841e80bf 0x4cc4fd80150dfa) (w 0x1b740cd875702ca 0x91410881b5037e 0xb408e8185135a 0x2fe10a870480cf))))) (q (q (q (q (w 0x14640998585107e 0x1c0417081d10336 0x364063802d00ce 0x18142d8871f01a6) (w 0x17c32586470c26 0xa1c19482e5050a 0x8e4048817f0dfe 0x17e08e8491019a)) (q (w 0x19e1c982150eb5 0x124402f89890de1 0x36006800a80bf 0x107a170c5071249) (w 0x1bf2283c25302a2 0x113c146451988fe 0x134072492585a6 0x2766008809a9313))) (q (q (w 0x7ba4fdc1a50419 0x392515c0b102ce 0xa3c184802d00f2 0x107c33a85e30e7e) (w 0xb941fe8449049e 0xb45044a3384ee 0x10e42e183089413 0xff41728277049e)) (q (w 0x38c09086c88b87 0x77252cc079012e 0x16143d84a638bd6 0x2a7624286fc8f63) (w 0x188431c82791371 0x9e617382e90b4a 0x85410889a10e09 0x3bc00549b9841e)))) (q (q (q (w 0x8ac08280ff00aa 0x1b6e37d86da95d7 0x250a37dc4d91559 0x136c489494388ee) (w 0x260e20389829227 0x2872446c4071119 0x112443f4a1d8912 0x2aa62718aa890ff)) (q (w 0x1f4a0dec1bd14c1 0x8043d44a6186a6 0x140622785008f53 0x20aa541c2131505) (w 0x111457e482b88a2 0x21d629e8874955b 0x289234bc1f50d2d 0x7d43de4a258a7a))) (q (q (w 0x2bee2248afa8f7b 0x1ee2011c02309d9 0x7e40ed44ed88d2 0x1e1e178878683b7) (w 0x8a3d6c53b0f59 0x514276402384d6 0x158c1d7857a89db 0x98c1af89f68f73)) (q (w 0x14d42144afd9032 0x19f6079867c9603 0xe5404b82e511e9 0x134427b84a49617) (w 0x3cc0814b0d834a 0x1a36231868c961f 0x25ca50ac5e91429 0x166a3ecc3fd0fb2)))))) (q (q (q (q (q (w 0x296a588c147026e 0x2b44074b138916 0xe8417288b8962b 0x2c66100854a962f) (w 0x230c0ee8a7d1605 0x29f610a870f0e6a 0x130458dc3970ae9 0x29fe10a8a7e963b)) (q (w 0x2c7e2e085d10195 0x10aa0a9c14902a5 0x1c7445e4b21899a 0x2c8e02a81b0917b) (w 0x402592c4c70c65 0x93c5654b2781e6 0x1c561c987149653 0x150a595c16f159d))) (q (q (w 0x93c2764b2d888e 0x2cbe171830689db 0x2452598c3bf1571 0x19c43b4841d0a3a) (w 0x1f5c4ab4b3388ce 0x25523ebc4670a96 0x23c438407f80fe 0x21c60488306811f)) (q (w 0x1c224aacac903c1 0x159c4044b3586ba 0x1602404c22b01e6 0x2cde11b84e70ac2) (w 0x77a59cc0930cb5 0x2cee38787351036 0x17607f805d0205 0x15fa07fc51b0add)))) (q (q (q (w 0xa02164c57d0592 0x1fa259ec35506d2 0x108a59fc089022e 0x1440d74b41896a) (w 0x2d1627482ac9687 0x18c25a3c15b159d 0xab2318c1ad09c6 0x2d2e2758b4989ae)) (q (w 0x15425a6c3c50b02 0x13545a24b4f8b22 0x2d4609581ae968b 0x182c3da882b0df9) (w 0x2d140d74b5395a2 0x72c0aa41af82ba 0x1e262b1878882ab 0x251a5aacb530dcd))) (q (q (w 0xb2a4a3c5450f76 0x1c9c1c04b578786 0x1b4c45f86e48e4f 0x1b963dd87c68da7) (w 0xa2e00a828b0c2d 0x182c3da87350ff9 0x22fe10a845d0702 0x152a5a5cb4b0e09)) (q (w 0x20a452a4b5988ce 0x2d6e04c80851053 0x1baa5aec8fd0b65 0x1445a84b5f94da) (w 0x20245a5822b0342 0x1f2e1c187ca9697 0x1c6438f86b10ff9 0x22fc3714b518c02))))) (q (q (q (q (w 0x56c45fcb550df2 0x6045a584a70266 0x1440d08809035e 0x5243714b618456) (w 0x22fc371cb550df2 0x6bc0c08b6103d6 0x129c11580510342 0x7a25aacb4b1012)) (q (w 0x2d5436a4b61815a 0x1c04115805102aa 0x134640482ad09a2 0x12940e7818109f5) (w 0x10442b284d1035a 0x20240d08051055a 0x12d437c44d18456 0x1c0227dcb53117e))) (q (q (w 0x1b5237cc6d5117e 0x1b82369c6d30dc6 0x1be438084b509f6 0x6bc4a586d30daa) (w 0x6840aa8b4b1012 0x6b20aac22b00a2 0x13440aa81cf09c6 0x55611581a100a2)) (q (w 0x296c14041a18302 0xb4c40841ad9546 0xefc2bf41af88b6 0x111c4a344d18b0e) (w 0x13ee3b4854689c7 0x1f32369c1631645 0x84c4d446e38382 0x20260a081e48df3)))) (q (q (q (w 0x12d418286450ad9 0x11e44b74645849e 0x22fe05881e89023 0x5cc4a3c2f50015) (w 0x7bc2128b2382be 0x18ca212c0b50efa 0x29045214b4b9622 0x71c0fc8469006a)) (q (w 0x2ce40f24a41823a 0x2d4e0a489549673 0x15d25aac21b0ec9 0x28d21d1c4bb0746) (w 0x12ec2ba4a358462 0x12ee25d8b1a96c7 0x188258dc2770661 0x84438346218b4a))) (q (q (w 0x2d9611685808e0f 0x216a284c7b70a11 0x92454f4b67849e 0x1484048885b03c2) (w 0x1c7435286050a3e 0xd143e94a9f8d36 0x2da627085808fa7 0x2dae1f382b107d1)) (q (w 0x25fe290897f048d 0x1d925b6c5630b01 0x148404482131442 0x298c0ca4a2183f2) (w 0xb7414b4a638a42 0xe0c49c4b6f88ee 0x99c3f849398e32 0x2dce22e841c96e3))))))))) (q (q (q (q (q (q (q (q (w 0x78430085ad0321 0x7825bac1f90a42 0x52422e84b50e46 0x25aa5bbc51d0a42) (w 0x128a5bcc133094e 0x11bc5468aa314b6 0x2dee1a287088947 0x1f123e5c7cb1541)) (q (w 0xc7c3e2c0790492 0xbc428e85211542 0x15945864b7d868e 0x1f14190440d881a) (w 0x1f1628e8521063e 0x253a586c47b0aa9 0x1fce10881c50fe6 0x21a5bfc71f0835))) (q (q (w 0x21e18f83210fbe 0x2e0618f80270641 0x21e25c1c22f0f11 0xc9a43cc09103ea) (w 0x1b225c2c4210492 0x181442e4b87878e 0x21c4156864b1092 0x14841c18b870766)) (q (w 0x217604886c90a3e 0x1b1e10982150d8d 0x2d22411c8230675 0xe4c3224b498766) (w 0x1c8e39181dc970f 0x1c3c1e2894f0dd9 0x52430582371342 0x28844bf82470d92)))) (q (q (q (w 0x1bdc380811d038e 0x69c29085870b0a 0x2e2e17982ac9713 0xee45bdc2f116f5) (w 0x23ae28d88ea971b 0x9c25c7ca210e01 0x16045c0831f09d6 0x1d0a5c8c237078a)) (q (w 0x2cd23a1c165080e 0x35a5c9c2631602 0x129c06380ff0bb2 0x1504219896b0a7e) (w 0x71c0a4897e81ff 0x1766253842a8a7f 0xf525cac3c3064d 0x1bba5cbc3eb06ea))) (q (q (w 0x2a02377c6f50a7a 0x146c290870f0e6a 0x210c5bc897e8deb 0x2df2540c51b023a) (w 0x14840a481dd1272 0x127426449398a36 0x16741cb83870252 0x1ac406b856f0ae2)) (q (w 0x180c3008719109e 0x23428e851b03ba 0x168a094c5210eba 0x4dc588800301fe) (w 0x7040dd81290266 0x1f404684151502 0xe08e85210eba 0x1bba07fc2370f41))))) (q (q (q (q (w 0x8fa094c35106c6 0x298a24ec7190c1a 0x1f32377c1410382 0x14844f54a81838a) (w 0xf145be4b798a36 0x14f451086f10d92 0x1bf437f81f90292 0x121423c86d50e0a)) (q (w 0x2c4c52d87010886 0x296c3764b7d8dda 0x1e43e586f09733 0x12d45bb853d1056) (w 0x1c0437e86ff03f2 0x122c28d86d50dda 0x2df45cc848508f2 0x52438781e08f97))) (q (q (w 0x21743b589b90c16 0x1b2436e8b8900a2 0x47451081c70fe6 0x7e42c285630e02) (w 0x24429086d50e0a 0x22e242ec7cb1057 0x24442e8393042a 0x217628f851b0f96)) (q (w 0x2a725bbc8870e09 0x2fc571870113ea 0x15a436a86f70b16 0x1f2e42e87cb16ee) (w 0x76c2c0868910a9 0x2e2436e41db841e 0xf142b181db0dde 0x71c23482d30d92)))) (q (q (q (w 0xd4380811d1442 0x1bac0fc85850dda 0x1f2c36a87051056 0x175c35c41db96ee) (w 0xd4197832b01ae 0xcbe30582408657 0xc37e814914fa 0x146c08e859109fe)) (q (w 0x1bfc0fc83df0ad2 0x2a8c37882150a7a 0x1bc2001c6eb006a 0x1bfc49c85d78a7a) (w 0x110c23f84750dfa 0x20ae3bb86f08ddf 0x128c14186ff0a7a 0x1bbc38089eb0dfa))) (q (q (w 0x1484001854d042a 0x7e41ef80cd0a36 0xc03386ec8007 0x76c3e586d503f2) (w 0x1bd42f381928007 0x1bfc29e86f105e2 0x1bbe36a8359151a 0x1bbc376849d129d)) (q (w 0x27ac0e384690dfa 0x162c01a80bf0e02 0x1b5437b86eb03f2 0x15a43e5851b0a42) (w 0x1762001c00303b6 0x5fc37f41db8266 0x1766378853d093b 0xc377ca5f0ec2)))))) (q (q (q (q (q (w 0xfac1c189b88ec3 0x16bc3028663129e 0x10c4124885b0c96 0x148420a84e702ca) (w 0x1f2e08e85630a3e 0xfac253838316d9 0x1c7c331823710fe 0x1cbc32385af0d92)) (q (w 0x1f2a397c11d16ce 0x1bfc39786fd090e 0xb4c3f986dd02fe 0x16143808ae5023a) (w 0x148402f87050dd6 0x1f2e5bb81d70a3e 0x4241ea81bf0cb9 0x183443c8a430f9a))) (q (q (w 0x1c641c2884f0cce 0x14840ef88f50c06 0x197608e80910a3e 0x1d8437687cb0005) (w 0x594490885a8f97 0x12f425a86dd0dfa 0x1c042b784a71166 0x1c642c5873f0d62)) (q (w 0x19c4a786f70c06 0x7d410a87610dda 0xc28f851b0a42 0x175c37f40038f96) (w 0x1bf45c386ea8ec3 0x147c28d86ed00be 0x1bb41a386f080bf 0x1bf45208a6d0656)))) (q (q (q (w 0x7d436a86eb0e02 0x11ec23a8785023a 0xc2a9855108f2 0x1b742b187a08657) (w 0x1fcc382820f0f97 0x1e3c37680670cba 0x1bac380853d0de2 0x4740fa85210dfe)) (q (w 0x15442428a710656 0x2d7c376465d8006 0x14f4378878f06a2 0x154c36a86ff0dfa) (w 0x1976195865d0006 0x1fcc382872f0db9 0xb4c37786ed00be 0x1bfc37e87010dd6))) (q (q (w 0x4740fa851f0a42 0x124453a872d0656 0x17e00185510cba 0xcae37b83bf0d91) (w 0x85410988030afe 0x1c14001805f041e 0x11e4375465d842a 0x1baa377c0030aa2)) (q (w 0xc2a986ef0252 0x524531412980be 0x1c0437e8035038e 0x11d43c281f50daa) (w 0xc2a8844308f6 0x175a094c1290cba 0x1bdc32ec6ff069a 0x17c00185530252))))) (q (q (q (q (w 0x1bf453686ec8007 0x124436a405f8daa 0x17ac0c941298dd6 0x17e02f86ea8bd7) (w 0x217c377c27f11f1 0xc381853b0de2 0x10f421f85168e5f 0x1f4438082cd036a)) (q (w 0x163c05f86b90522 0x1b2447c880504ea 0x234403c80890dda 0x1a8c2d885e315b6) (w 0x11ac58c80350d4a 0x1bc442f872f0dd6 0x47400187030a76 0x26ec156443f8dee))) (q (q (w 0x145e4a184071226 0x14840a484611151 0x1cbe5ac87008b1f 0x11c42038517153e) (w 0x1c142b1858f0dfa 0xd14376809100ce 0x1c0c29d86f110be 0xdcc1ec47f38006)) (q (w 0xf2c30c83e7074e 0x9d413e83410c3a 0x924149828f059e 0xd0617f856911da) (w 0x1b241a080bf1359 0x199c56d80790112 0x1a8c30985b10bc6 0x11ac58c80350d4a)))) (q (q (q (w 0x10fc3f986eb06e2 0x14e406686f7023a 0xc381853b0de2 0x52423087c48683) (w 0xd2c1db87090dfa 0xdc629d86f105e2 0x2dbc12fc25f0559 0xe9e1a5827f1286)) (q (w 0x27ac3648b8d0df9 0x2fc1d38701171e 0x146c29083710e0a 0x217c13f834b0672) (w 0xc381853b0de2 0xdc619589b88673 0x119c510858f0caa 0xc38180910a42))) (q (q (w 0x11844be43a78ac6 0x2dbc28b82490dfa 0xf7c2b183a70e02 0x1bc41a5885f04fe) (w 0x10fe00187030a76 0x119c37e82610e01 0x2fc32a858f0886 0xce43768091087e)) (q (w 0xc3818521050e 0x2dd420388b48673 0x1e1c03c85630a6e 0x14ec37882f110be) (w 0x1a6a21fc0030e06 0x1c1405f830b0dea 0x1bc41788343087e 0xc381846b0a76))))))) (q (q (q (q (q (q (w 0xd0419c86eb006a 0x1c0423687fa887f 0x14842b183a7134e 0xc381885f0a3e) (w 0x2fc32a43a78122 0x1bb402f8091074e 0xce4375846b087e 0x1c0c36a834107be)) (q (w 0x1f4219cc0030a42 0xd14317434188ce 0x10fe1788536874f 0x209230cc2371339) (w 0x1876191838300f2 0xd02317c69b0a95 0x2d440ee4341838e 0x9a427484308deb))) (q (q (w 0x1e1e5c0800a8863 0x1bc417887d310bd 0x9a415647c58a76 0x1f463da862e84d3) (w 0x194c3e9c4d316e1 0x11c413f89dd09f2 0x14ec378834b0a2e 0x1fce2b1885f080e)) (q (w 0x14da3fdc8610dd5 0xebc156480585f2 0x1c0a42ac3c1104b 0xce4001885d923e) (w 0xce615b828c8007 0x15ba3d7c3830f5d 0x181439a81dd03b6 0x146c29086a50d36)))) (q (q (q (w 0x22a6269842e83b7 0xa45ac85f0e05 0xd84251400383ea 0xc35d44a3951a) (w 0xda459e82a891db 0x2a3423784a311da 0x23d614188f88947 0x1aec3b083551316)) (q (w 0x128e2c280030946 0x1b7405783c511fd 0x83c10982110d92 0x10f621e8ac69243) (w 0x18142f781d903c1 0x1bac127841f0cee 0x1474290855508f2 0x11740a481c703e6))) (q (q (w 0x27244e041d98e02 0x143c08a8391070a 0x1a2412283051446 0x19c430985ef0e7e) (w 0x93c20f86770cea 0x7641b486eb05a6 0x52422e86c9023e 0x1bf40f98213038e)) (q (w 0x1b5437b86ed0e02 0x128c2c2851f0a3a 0x29a208ac8ed1242 0x5240ee86010b5a) (w 0x1c0437e81f3038e 0x128c08a85210daa 0x47c36441158b0a 0xc35d821303b3))))) (q (q (q (q (w 0x1bf40f9853e870b 0x42c1c286d50e02 0x23e424a829501ce 0x1aec3b083550aaa) (w 0xc2c284a3022a 0x1bf426e896a822b 0x77436e81330292 0x15c435b86050ea2)) (q (w 0x1bdc382839303e6 0x23b43be86ed0daa 0x146c2908475017e 0x15521c2c1150b22) (w 0xd5447c82830916 0x16441c286bb0ec2 0x16aa08ac003022a 0x2d2436e4385849e))) (q (q (w 0x15fc164857d0d92 0x83c2b182130422 0x5241c244a3822a 0x1bf437686eb03e6) (w 0x110c28e85210daa 0x1d843c283690e66 0x15442a988ed06aa 0x15c21c2c4a3022a)) (q (w 0x7cc1c981490e82 0x1bdc38286fd0dda 0x146c29087850daa 0x21ac3b044a38e66) (w 0xe1447680bf0946 0xd9c35d4115822a 0xe1608a800311c2 0x17aa21ec43d1545)))) (q (q (q (w 0x296407381df005a 0x2b1c19f86ed07de 0x12143b084430506 0x2de437e8a8d0aaa) (w 0x2ddc38081f3038e 0xf7c29080bf0daa 0x162c1c288ed06ce 0x23b41b38553022a)) (q (w 0x118c4b34115822a 0x157c2b08268870b 0x10fe1db843f146e 0x1c0a1c2c51d0709) (w 0x12441414115822a 0x23e42aa84a388f6 0x176447683550a7f 0xfbc0cc80e68b57))) (q (q (w 0x15542a98283067e 0x17641b3817f14ae 0x45438185ab11da 0x84c08d897e822b) (w 0x16ae1d982ac87df 0x176628f824f0609 0x3a22f5c11f01d1 0x1dfc1234741807a)) (q (w 0x19a6334826891c3 0xbc438482630c39 0x2a30ec51b0a42 0x47c3a748ed8156) (w 0xb4c4bc474f839e 0x25f628d8ad49273 0x9a24bfc22d0af9 0x2ac4d849bb8762)))))) (q (q (q (q (q (w 0x1c6430682409363 0x148408d809703be 0x27ae16682929383 0x10ba4fac1490709) (w 0x412510c26d02e2 0x29661378057058a 0x18ca467c8cf0add 0xdc2531cb110496)) (q (w 0xcac30c43718426 0x1d4404b86dd0d92 0x1a9430283710caa 0x158c37686eb0616) (w 0x16341ef843f0fe6 0x1bc42a085210b26 0x119c27f81f70a76 0x13e23f9c415022a))) (q (q (w 0x2774238800b0fa6 0x101c29d86f104fe 0x1b2407f86dc8fa7 0x225c54ec75114fb) (w 0x143c253857d041e 0x1a9435086050b8e 0x1f4c375830b05a6 0x13fc0fb85210ac6)) (q (w 0x1f4e08a8467038e 0x11c454fc1db0a95 0x2b4256ac407022a 0x1bac18586a50c26) (w 0x1f4c05f870515aa 0x1fcc08a846703ee 0x181454e47d3880e 0x152c32a86a5012e)))) (q (q (q (w 0x158c21f83710dda 0x7dc29d86f10a42 0xdc608a86f7082a 0x17bc070802d11c9) (w 0x152c2c786a500f2 0x45423380030d76 0x2fc4be8704953b 0x27d64fa86fc92fb)) (q (w 0x247437b81810fa5 0x18343b4854a8fa7 0xdc405f838115a3 0x4540fb84670fe6) (w 0x101c3e983df123a 0x7dc0e38a9c86e3 0xdc437e891d022a 0x83c4e086c886e3))) (q (q (w 0x1b740fb87a101fe 0x25623d0c1150ac6 0x1b2420d8383046e 0x1bf443b824f0bb2) (w 0x1c1c4be86dd0f42 0x184c38e87b50e6a 0x11942a586a50d36 0x1bb437585930dee)) (q (w 0xdc41a48353069e 0x15040eb851d09fe 0x14ec37880030d76 0x2a1b8c11503ee) (w 0x223401485d9900a 0x101c26c86fb0ac6 0x1fce2358b188fa7 0x18740ed88058dd6))))) (q (q (q (q (w 0x4540fb853b0de2 0x774498830483b7 0x17f430285af0dba 0x25f41c986b70d62) (w 0x2fc38281db0dda 0x4540fb851f0a42 0x844388875083b7 0x57437586dd0616)) (q (w 0x158c3e9888d0a2e 0x1bc429081db09b2 0x11b420381f70a76 0x1c13741db822a) (w 0x1bec2b187d30fbe 0x10fe203843f0b12 0x2fc3828a9f0229 0x984143846b087e))) (q (q (w 0x5fc36a81db0dee 0x14ec378840708da 0x4541b8870103ee 0x84c42087ce887f) (w 0x201c53086c90dd6 0xc35d852105e2 0x4540fb853b0de2 0x1bac3a786dc8a2f)) (q (w 0x1b240ee83850422 0x1a6c04b86050f6a 0x1bb42a5858f0d4a 0xc35d85210a2e) (w 0x1bf40a4846103ee 0x1a6c58c4385822a 0xe1405f81dd0e1e 0x7dc29084610292)))) (q (q (q (w 0xe1648e81150dfa 0x10fe21f83710e02 0x1f4a28bc8a703b9 0x25f44fa85218302) (w 0x152c34d87b50e6a 0x1bb437586f708d6 0x10fc1a48353069e 0xdc4380817f0daa)) (q (w 0x1bc400186bb03ee 0x194a1b8c1150a76 0x5c42ec443f8146 0x158c273842f02ba) (w 0xc843d786ea8b1f 0x1e822ecc2f114c2 0x7ec1a080bf0422 0x2cc21f461d822a))) (q (q (w 0x164c30e86ed0bb2 0x1aec2a081db0e02 0x42c29d86f10006 0x45437b81fb06e2) (w 0x71c1f781d883b7 0x1bf41c281490e02 0xc35d86f703b6 0x49408a81fb06e2)) (q (w 0x7661b880030d76 0x148438085930c39 0x1cd44be810b0a82 0x1bac2358b190d36) (w 0x1bb41a786f706a6 0x1bc41b881d90692 0x45400186bb0a76 0x2c6434d87b513ea)))))))) (q (q (q (q (q (q (q (w 0xd4c37686eb08d6 0x14ec37881d90692 0x247408a80030d76 0x76626a842e8007) (w 0x76e25381c70a1d 0xa3a1b8c0ab0bd5 0x184c1c0427d84fa 0x11ac3938b18870b)) (q (w 0xf1c029810487df 0x10fe04b89ce80a7 0x217a2ecc0ef00ed 0x1b9c001c1150006) (w 0x18762c28550822b 0x1da3d0c55f1461 0x16423d7c2f91046 0x1f4e2aa855308ea))) (q (q (w 0x201e0f7816715e9 0x25ea411c21303c9 0xd5438148418382 0xce019865a914f) (w 0x19f248ec0ef01f5 0x27c476467d85e6 0x24c63d082ac91db 0xecc1e380ef05fa)) (q (w 0x14408f88ff01f6 0xaa207dc1a111da 0x3ec36e42a988de 0xaa437e84ed12b3) (w 0x1bb437589030e02 0x1e408f8a5892f7 0x92401481e302ea 0x14444b587f10266)))) (q (q (q (w 0x1e1415481810882 0x2a3c37e840708de 0x7cc4bd8705017e 0x1bdc36a86eb0dda) (w 0xd8459e83690dce 0xaa427686fc83c7 0x8dc48186dd0e02 0x5d24bec6ed0dd6)) (q (w 0x25ac3f880290456 0xaa422081810a22 0x1bf4203846f0f0a 0x7cc4be8705151e) (w 0x1bdc36a86eb0dda 0x78c373896b841e 0x78e1b08b3d06d2 0x1fe60a4824f0ff1))) (q (q (w 0x1ac42c285710e09 0x1bf42d787850552 0x2c2c3fc83070a4e 0xb941098097072a) (w 0x1bac37686c903e6 0xda437b86d50de2 0x1b9c0f18361167a 0x78e0bf88a70e06)) (q (w 0xe5412787790cdd 0x1bf438082e50236 0x1bc437586ed0d92 0x2cf41b082a906aa) (w 0x1de658a86f706d2 0x1fc412489171019 0x110436e85110382 0x11d42a8840713a2))))) (q (q (q (q (w 0x1b72288c9030e0a 0x107c4f3813313fe 0xc1429186470e3e 0x1bf4231824f132e) (w 0x46c1ca821b0a22 0x1bb4364870505ca 0xd5436a86f10dd6 0x240c1b08b3d06d2)) (q (w 0x1c0c58a87790dee 0x2a0f1c17f03c6 0x60401e805b123a 0x2232288c11f01be) (w 0x1bec26c826f0052 0x1c74496886c84df 0x25a23bcc24f0f6a 0x1de44ae83ff0802))) (q (q (w 0x1ed438e8149083e 0xb4c0ed47f9849e 0x14842c987010afa 0xfbc26441db8ac6) (w 0x156c2ae85fd0496 0xe4c48b857507df 0x76c05f870513aa 0x1cd43fc85c70dfa)) (q (w 0x11ac2a3869b0d42 0x1b9c36a86eb03ee 0x78c2a082ff06d6 0x7dc10086cc83b7) (w 0x15d41f785708a43 0x1c145478393122e 0x8bc37386d50dd6 0x83c2a3869b0e6a)))) (q (q (q (w 0x76e0f1852103b6 0xfbe0c088ed0a21 0x1604288c4e10b25 0xfbe11783ee8d9b) (w 0x15c415685591461 0xe0c1e183b1061e 0x247605788fe901b 0x1b74496c1c1047d)) (q (w 0x1c1405f880d123a 0x1cd435286130dda 0x1b540f185470d36 0xfbc0ed81e30a42) (w 0xcc31941db8dce 0x1d440ca8387072e 0x17f425981c10282 0x1bac38286dd08d6))) (q (q (w 0x18142f787350daa 0x83c2a386a50d36 0xfbc0ed86e70456 0x15fa019c1e30a42) (w 0xc3c49841db8d9a 0x1c02187c3af0782 0xd0418786dd16d2 0x84c08d86ed1116)) (q (w 0x1b5437586c9157a 0x78c29086e70ac6 0x46c445430f8066 0x17f659c81dc87df) (w 0x1bac36483ef0db9 0x78c107822d0daa 0x1b22187c30f0066 0x151c35286131352)))))) (q (q (q (q (q (w 0xc3c37383ef8d8e 0xce0f185210066 0xd4c107821112b1 0x2112187c03306be) (w 0x1c652a80c900e2 0x24b436e823701f5 0xd7c1a9830f0daa 0x151c35286130066)) (q (w 0x77207dc1e30a42 0x157404282b91696 0x190c40d85750ab6 0x1bb41c989d51216) (w 0x3ec05f86d50e0a 0x1a94302803306be 0x14842a3869b0e6a 0x2af437640fb83c6))) (q (q (w 0xd7c0f180fb0d92 0x2672019c6e70066 0x20442240fb845a 0x2c442fe430f83aa) (w 0x1b3608785a28d8f 0x26a019c0330ded 0x21140ee8147026e 0x1a94302852d05da)) (q (w 0xca176c1fb0a8e 0x8dc3c4403382fe 0x222e58a8032901b 0x247605080b10015) (w 0x7a2498c22903da 0x24c43824959841e 0x11ac395821b12bb 0x1b2437582010236)))) (q (q (q (w 0xd4c0c086f70daa 0x25a6445803303c6 0x8044bec1c1048d 0x26a60c08930932f) (w 0x83c11989970db9 0x6ec2ad8a189383 0x15c42ba83eb07a2 0x86c1cd87531016)) (q (w 0x199c38589a90e0a 0x80434d86a30e6a 0x80441a86c90236 0xcc0f186d50de2) (w 0x5fc37b89691116 0x78e108892c8067 0x15fa445c0ef1245 0x8dc47f45118a22))) (q (q (w 0x1b52491c3c5015e 0x2a6c2c7492d83c6 0xf1c15684090a6e 0x1b744d083830766) (w 0x1fe437e8563125a 0xd4c37686eb045e 0xcc37f84550692 0x1c7435286130daa)) (q (w 0x148437385470d36 0x71c53486fc8b1f 0x1d3c2c9870101fe 0x78c36e85630a82) (w 0x151c35286130bde 0x24b61e382ac81ff 0x150449180ff06d5 0x1a9430981e30dba))))) (q (q (q (q (w 0x1b9c2c786d50a8e 0x1be436440ff8a42 0x1a9430980ff0b1f 0x1bdc29086e70a8e) (w 0x15fc26c859281ff 0x174406446f98b02 0x21453188a09247 0x149c2ad855d0c86)) (q (w 0x1bac4ea83931676 0x151c34d80bf0e0a 0xd4c48c80ff0a42 0x24661a486ed0066) (w 0x21445082b91695 0x156c2ae87ad0aea 0xe4c59d84550a4e 0x1c1437f86f113aa))) (q (q (w 0x151c34d8735017e 0x273e0dd823e92d3 0xf4403885d10b82 0x1bac13b8331066a) (w 0x1bc437682ed06be 0x24644b480bf0dfe 0x193407a8033019a 0x151c35286130d32)) (q (w 0x1b9c36a80ff0a42 0x1b9c29083ee80e3 0x1c637b80ff00e2 0x3fe387871d1175) (w 0x60a1f7c56312fd 0x17a40c6452182aa 0x7040a081e30c1a 0x115c29086dd0ba3)))) (q (q (q (w 0x10e2290c6d50dfe 0x2c2c07f852b0cf6 0x1b241098395012e 0x1bfc22b82770a42) (w 0x1bc437586ed0daa 0x1c0c1aa836906c2 0x1b52038c0710066 0x1742038c07103e6)) (q (w 0x73c0d8452183e6 0x1c437341b189ba 0x4ac49840718dee 0x7aa2e8c22903d6) (w 0x83c45dc1830256 0x93c3e0841e9233 0x70431a47c187fa 0x83c395823f0236))) (q (q (w 0x1a9430980711176 0x115437b82010a96 0x22ee01986ff0daa 0xc1c03c89c103d9) (w 0x2c54364811b072a 0x25fe10d872a92d3 0x60a45dc8bb0e05 0x4cc3e086fd02be)) (q (w 0x1b5437f845703de 0x27562918a869383 0x270403c88b9118e 0x174448c87050726) (w 0x1bb4172845704ee 0xda41b086f10dd6 0x1b5437f88bb06aa 0x1c601980710dee))))))) (q (q (q (q (q (q (w 0x2ac45cc17b0015 0x8fa48cc09f1177 0x151a4e0c1f71576 0x2bc48249f58e26) (w 0x2866055890493ff 0x7ba518c0ad1209 0x24644824a558162 0x298655e8a598d92)) (q (w 0x298e37b87030dce 0x2c2400586b514a9 0x28c4364876f0796 0x150c351866714c6) (w 0x1bb414186eb08a6 0xd241a9817b0e06 0x28c637f86f706aa 0x1bdc3818a6100e1))) (q (q (w 0x1016202843894c3 0x184c2c789ff0dd9 0x29840fb85470d4a 0x27fe37b870300e2) (w 0x1a64530c7311609 0x7bc0b486fd0a86 0x1bac1b58453016a 0x15c2531c7030de2)) (q (w 0x12d410346ad8d5a 0x150c38086fd0d36 0x81e221848f0912 0x5a43218b2d0df9) (w 0x81c14d819b0492 0x1942e887050436 0x1b241ca828500c6 0xd7c376804d162a)))) (q (q (q (w 0x1c0c4ff86e714c6 0x1c401986ff1462 0x298c02680df0dee 0x1b9c01986ff1462) (w 0x22e2103c07113fe 0x298e050829b8162 0x1c44ff86e7040e 0x17342ee80ec840f)) (q (w 0x242407b806f0192 0x1904325864d0bc2 0x10fc18383cd07a2 0x46c1098097072a) (w 0x93c492406f85ca 0x121c24686fd0e02 0x3b6246861c8193 0x1bb4066806f14b1))) (q (q (w 0xda4375827706c2 0x24141ca86c880df 0x5a437e84490f82 0xda437581ef0266) (w 0x1b9c1b086ed05ca 0x1bc3738a6300de 0x1bfc51886f1040e 0xce01980710dee)) (q (w 0x17aa037c21112f9 0x28240ca40718092 0x81e0e0814100de 0x276221fc07111e9) (w 0x6540f281d303aa 0x17360e081410ea2 0xaa2eecb6b0c65 0x158c29b426584ca))))) (q (q (q (q (w 0x46c10b89968bc3 0x25f615c861691eb 0x16024ecc48115f9 0x27fe1e282370d16) (w 0x394504c06101c5 0x28fe0e08a3e9463 0x4ac02487730181 0x60c1418009000e)) (q (w 0x844404400791f2 0x98c24082968183 0xff422589e694b3 0x298e1cd8b3a93cf) (w 0x1b1e36381d51565 0x8440a087e703c5 0xdfc17e4a6983e6 0x1442106c537041a))) (q (q (w 0x8dc1e289ff0d16 0x60448e42fd815e 0x2449b437f9462 0xa54073811f0306) (w 0x155447c82831462 0x1a2e2c885528a23 0x83249bc0af1461 0x240f5812f025a)) (q (w 0x24c41148563000e 0x2d43b840079352 0x149c2918722825f 0x1c8e45d8a30841b) (w 0x122414f806501cd 0x122414e48bb809a 0x1c8a498c04d04c6 0x39a391ca31013e)))) (q (q (q (w 0x2cc00549a9823e 0x20741f349ff8f3a 0x9e0138272903b 0x20a23f0c48d0fc1) (w 0xcc4184810900da 0x1894326871d1212 0xa3c09f81510c46 0x334172824f1466)) (q (w 0x392414c2770892 0x2d40724a878142 0x5a44a38af49537 0x10405a81ef02ae) (w 0x26c20abca9b009a 0x99e13389b182e2 0xa323d7c09f0f5d 0x26823d6c7ad07c2))) (q (q (w 0x83c05f83830ac6 0x7540428845060e 0x1eb41258251080a 0x9dc3fc89010662) (w 0x1c7434c87310c9a 0x115435185e30d36 0x151c352861303c6 0x1b223d6c2e50402)) (q (w 0x268254dcabd02aa 0xe4c3828563046e 0xa624d0c6dd0706 0x26841f58305059a) (w 0x2c04f80e10216 0x1a6c38e841504ce 0x99e36e86a30cce 0x92414e874f0925)))))) (q (q (q (q (q (w 0x99c37e81490f8e 0x1b2434d87b51536 0x184c0f186dd157a 0xa1410085470d4a) (w 0x1bc43d686eb05ca 0x99e38186d50dfe 0x2ac0aac1550015 0x1baa14cca310f5e)) (q (w 0x1bc413387ad0092 0x2af436480330532 0x184c37f81e30dba 0x1bdc10085470d4a) (w 0xc12133c7030daa 0x384124810b103a 0x1a6c38e80ab1362 0x268431b86a30cce))) (q (q (w 0x81a055c6fd0dba 0x386108814114ca 0x384055803d0c6d 0x804375846b0ff2) (w 0x17bc30286130daa 0x1ebc377869b0d4a 0x1e42f540ab8dee 0x1fe40f189a11126)) (q (w 0x184c34d86eb08d6 0x1b2410085470d4a 0x1c2070c6f1157a 0x6841b8800b013e) (w 0x78c55e86c90dba 0x151c352861301c2 0x222c00540718402 0x1e4115811f007a)))) (q (q (q (w 0x1b744d08181060e 0xb9455e86c90e3a 0x8042a3869b0ff2 0x1bac2358a3f08d6) (w 0x8042a386a50bde 0x1c4024802d0de2 0x2af436482670156 0x1b5410085470066)) (q (w 0x2cba01ec6f70e06 0x1c6518833b00f2 0xb944b4897f0e09 0x1dbc1e580710de2) (w 0x2c54364811b072a 0x1a9430986ff08aa 0x1a8c333869b0e3a 0x1bdc36a82010a8e))) (q (q (w 0x3860e08a448157 0x81e08d821b0481 0xdfc05542678d92 0x1c0c019803d0dce) (w 0x2ae0a781e4807b 0x1b2401e80330e45 0xa6637b8703157a 0x3921b8c1c51015)) (q (w 0x2c5437344938066 0x2a1c14d84928c6f 0xa64373803d0066 0xf2c038891a8537) (w 0x1a8c38e866707ce 0x127422985430d36 0xa6c02680610dd6 0x18dc364811b072a))))) (q (q (q (q (w 0xcc381803d0532 0x110c2aa403d8dee 0x68406086dc80e3 0x105429089a08533) (w 0xcba14dc6d5092a 0x84c08d81f301fe 0x1b2424ac395012e 0x1bdc01989a90a43)) (q (w 0x18de37686e70daa 0x1c47346ef962a 0x1d3e47c82830e47 0x1c2e185190b21) (w 0x154c2aa86ff00e2 0x124c03c874f0de2 0x1bb4019803d0c6e 0x12e44ba83068a33))) (q (q (w 0x1c0437e86dd07fa 0x239c24584850fd6 0x2c400585190dd6 0x1bfc038849300f2) (w 0xe5454385550daa 0x1d3c37882e50d92 0xf437b86370dde 0x2a3a28cc6ed0066)) (q (w 0x25ac4bd8705017e 0x1bf437b86eb0502 0xcc376803d151a 0x258436a86e703e6) (w 0x14641bf86368ddf 0x21420245198066 0xf34398871d060e 0x188c312824b04a2)))) (q (w 0xb4c42388150ca2 0x155423f87010536 0x1bac41482770dfa 0xb9436a86ff00e2) (w 0xf401686f70092 0x144437885210066 0x1bdc376803d0dce 0x92e28c86d50066))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,974901),(3,76472823204864397071941785),(6,10872832005),(14,1121528809709043769),(17,5111761502069097577110358390579333),(19,4706083593994918255770734557307016),(23,84626873593025476553809925),(25,123159866187894),(30,1117015863158816853),(41,9334975842585475784852),(44,27179466782),(46,990895282651873428),(47,8412670170694995583001),(51,4612122914324245553177),(55,11806168437893324152864),(56,16711876713),(57,129660319644891343849947155),(58,9224371956933029175443),(63,1531274456545304595),(67,5192923331760982463072209833967816),(71,126034354072502717410123781),(77,25388696716618210033680388),(85,93091014622876103306747924),(95,16911933493),(96,11363446580124294914068),(100,6653246914563476474404755078717510),(112,1441220603993759785),(118,139104932995241),(125,1139548160047939757),(127,126033911278573611454472212),(131,1585320401322631191),(138,1474679),(148,136904834613288),(151,139102516584601),(156,13134568226422339739683),(169,170159296342097310288254824220715179458564),(170,1035923032588304516),(171,972894629648474265),(187,1026915284316102803),(197,89467189039400776183914504),(208,11611168925),(214,136904768659655),(215,107900798851210603804565552),(216,8892362071208375910540),(217,108203214755541699262816303),(222,13577312601638340780073),(236,8671001163216125796516),(237,76473782579678017731657901),(241,1441182670641274921),(259,1441220606745313309),(261,8707655931443618734220),(262,304565894498710806495960145956),(284,1121506819476488249),(285,103366241099933),(293,69521499724048287749316726),(303,1053962173867958469),(304,72846340952479626855112776),(306,64382716224268346938425477),(307,1441237651054927928),(308,1053968221517553861),(311,76473450461726245536760008),(313,574473094970082794893887996036),(316,32702415033070578003113039550061421117133556039684),(318,812187197062890234389042069512),(325,25390430926758660729356297),(332,93093302455990407146053652),(338,222658218901580),(340,75264487748623468942917830),(346,136904298799273),(351,990912329042010260),(355,70126147164364328548991108),(356,1153060609606656188),(368,562166743172481012388667231381406129405982),(374,20106966976007040815077943960746033176),(382,626472621544332765758779269273),(384,107598235323379625314517013),(385,34155733455309678366236697),(389,1693419985244192809),(391,36574359745190695513858067),(405,139103052759068),(407,228702445568032),(412,99135754550045674891190342),(416,4464621005584711622688),(440,36574359983883674989207584),(447,127008090005657),(448,1441214007192494121),(450,1950120765085360169),(465,14020088508100255383581),(466,32040076413534074370097180),(467,127008023158985),(484,13208400238163696099398),(487,12986944727639021322271),(489,1765463836863447070),(491,1085496718383702214),(503,140754468831405),(509,102767254987908162347769876),(514,7261394823392441106143287466672132),(518,132506923622573),(530,9482747976102301835417),(536,8560320691627646886052),(539,13208400243661858463845),(542,1121523315238412441),(543,69521499742081926974087316),(569,8707903660214080315556),(585,1008890439103742070),(586,436895896656224285),(590,1384550),(591,124826092376219787239112746),(593,136904835653801),(601,1711436585058664493),(605,14020088508101597700156),(612,33853944816854227697106988),(616,9335178538108174434461),(625,36574359961389319372341284),(630,34155881083312061513310249),(631,3992279883542566323808570193092847004763365384),(636,8855491125252242292934),(637,231455318786104),(640,34155954888303855178162196),(643,107598235323386771469148165),(644,13171484235866900856912),(649,15680241428791619616816),(650,1153054011731583149),(651,36573843236356631646584868),(652,8265096200512127172726),(663,15237560108916392214578),(671,1121519467014840489),(683,136905372737737),(711,1441237649175543861),(714,30224768984008544149979140),(715,213862125879372),(716,216056316706820),(717,218255339962372),(718,3209940653101696606212),(719,220454363217924),(720,220459195646028),(721,26575487006),(722,224852409729028),(723,27447902238),(724,299612925304997153128940077076),(725,1139539363417915549),(726,3481897),(727,3449173),(728,3547417),(731,3252489),(732,3219725),(733,26105724958),(734,26307051550),(735,2892105),(736,26911031326),(737,292185285143143915815728390164),(738,1062946280693858461),(739,3481969),(740,37783433413508830937448504),(741,3252501),(742,419277059592018819716502193465081100206104),(743,3252503),(744,16980025497),(746,3449113),(747,14362271847),(748,115459258220691),(749,117110136283164),(750,119696643127111072944439328),(751,3416349),(752,16980394194),(753,3514697),(754,14611532742963090653213),(756,3449129),(757,972863841443676296),(759,3547433),(761,3481901),(762,20468580382),(766,119997251061348118198255645),(767,111225344855152483302449200),(770,3547445),(771,7933045818128042238071),(777,3547457),(778,3219781),(779,25390246441303525124358148),(780,9335178527112722489501),(781,3252549),(782,139104932995304),(783,3252551),(784,179772432990212),(787,3449161),(788,216061149134924),(789,1085497816955584685),(791,228706539601976),(792,72845824258971043720675468),(793,217710416576588),(794,103915995889692),(796,224307486343244),(797,4132548103554900525128),(801,13909408032113662918716),(802,309521886228262389718572482633),(804,37782916742528135302717465),(806,3383639),(809,80273208189047),(810,36573843236356631646584852),(811,15385147560759206051860),(813,218256615301124),(814,1121522766153719927),(818,279807093712985200344504336413),(819,3514721),(820,9224403481030506987717),(823,12987016787981905764384),(824,3449189),(825,3121509),(828,2393604140929220610521119094079558),(830,999920078253891741),(831,959359640101134483),(833,940872212958121492495334776862),(834,299617156656127351709348855844),(837,1135044011402985688),(838,732891031327367254858969456648),(839,2048704126141286925042070294044694),(841,14020088513048594579485),(842,1139547611097522392),(843,2213848006015823585285),(846,37783396506507135253184568),(847,75264155698213596261810308),(851,13577312604388730732589),(852,107598567378293647781240873),(854,37783433413511579918106684),(855,36573400627088853301493785),(857,1607853794636169276),(858,99517145063570),(860,99136086609449551411879961),(863,56826192017950459277180956),(867,119997251061348118198296605),(870,217706389577757),(873,71333560125763489614766213),(877,1139541005369638956),(881,96717644507767400617549849),(882,13909390023763541131300),(887,338959623455427605055650245284063580725366),(890,2535568626940742267662800018358308),(892,76473782579680766779424956),(893,1139543212379906244),(899,1441214006924058669),(900,8449599696438547857609),(901,12986944727088997072925),(902,12987016787980898795549),(903,3416373),(904,3088693),(905,3088727),(906,309521886523486864888958820437),(907,309521886523486864888958517304),(908,3449141),(909,3911115109376611991556),(910,3416405),(911,3481957),(912,304564685462062108636824903716),(913,616561847379966109610142924953),(914,257509664124904848196626546696),(915,1697919185952612393),(916,207261968826400),(917,4464643547772372844576),(918,140754200436905),(919,1693485409407270953),(920,3383655),(921,140754200207513),(922,3416445),(923,3121473),(924,37783433305407043966271513),(925,2924865),(926,209460992081952),(927,3514709),(928,972865490711117957),(929,8892375605650516189353),(930,8892375604547783336099),(931,9445872513899741094076),(932,9187564042126802395300),(933,1391678813230661688),(934,93091014622876103306788909),(936,93089501971846011145265193),(937,12987070831177568092189),(938,959370086870974621),(939,2656538334189280370692),(940,990910679572750483),(941,37782326446705681700921369),(942,148569731631300307184785719304),(943,1121518367436087494),(944,15436791927),(945,9335178530960543547549),(946,11806425146920106434585),(947,137454121820307),(948,3449209),(949,1441205210294067225),(950,1441205211099430941),(951,1585320401457291293),(952,16980025492),(953,16980025508),(954,117110606307475),(955,118761685950662),(956,126034354072506568654004260),(957,309519165960682791220285775897),(958,136904768659609),(959,2892097),(960,1445708813008863264),(961,37782916774041237798125600),(962,140754200355045),(963,8117540287063797285010),(964,1153060607123488925),(965,1153058409979617496),(966,477431043625173022),(967,140754200223957),(968,117110606307481),(969,1153058409308528856),(970,117108324335763),(971,13872496543863264829496),(972,1139547610493493449),(973,3088725),(974,959377231817367688),(975,2629941),(976,139103993389266),(977,13134590743870720876589),(978,103366240968851),(979,12544222866020157857812),(980,66528037117984),(981,1531271707766587412),(984,9335178538109248176301),(985,103366241099939),(986,3416421),(987,3023205),(988,1153060608667246805),(989,3088741),(990,279800141245657632876211240985),(991,299612924972964776347271864349),(992,257522661737870854670061740068),(993,299484376366985252406441711015806212939812),(994,117111478231159),(995,13134626772667739963428),(996,8560320698775009566884),(997,1153060608197230636),(998,11806353089327075295257),(999,1693478812337643576),(1000,196270946582584),(1001,1135044010799005912),(1002,1531274456680013844),(1003,299615644354943002531531620377),(1004,2454463748535957987331103617556521),(1005,1139547610493493401),(1006,139100369035428),(1007,1153060609606656197),(1008,9187564011336651538568),(1009,8892375578158967365768),(1010,1153060609605869661),(1011,11843079942089057009684),(1012,18135953568272864036257812),(1013,139100369035427),(1014,846776247359135892),(1015,1139510223138218132),(1016,1062977070912282820),(1017,206716306792489),(1018,1153058409375408281),(1019,1085493415888887944),(1020,1032473428561996328411739889705),(1021,84632186322877647318884372),(1022,940942028867007175288410308644),(1023,1153058409979486409),(1024,1153060609606779037),(1025,2056316),(1026,206721608785961),(1027,564565947767651436614762438804),(1028,93089501971846010809688084),(1030,1153060607123366045),(1031,12147990676),(1032,1121524413810147493),(1033,117108525662355),(1035,8117526774614708166803),(1036,8707908163813708046537),(1037,1711436584052031539),(1039,9335178533710127923373),(1040,126033652947595385855451161),(1041,11363446580123690835988),(1042,1139539363417989324),(1043,1391681012522385468),(1045,118761551609942),(1046,8707921674611717644457),(1047,1085496718383685828),(1048,990912329042010308),(1049,77380587593335932066791632),(1050,206716306907192),(1051,8560320691625230835845),(1052,1040457422299799716),(1053,1139531116543770772),(1054,93091900048575593386975268),(1055,93090424327065744601022489),(1056,18135953568271215104360468),(1057,309521886043776916988835004441),(1058,36574359745190695514030100),(1060,1139539909952176268),(1061,2629913),(1062,8560320698774204096645),(1063,3514649),(1064,71334187369106840803901597),(1065,972895731106521190),(1066,139103926198485),(1067,13872496543862593495096),(1068,1693419987257598008),(1069,12544168821175362166809),(1070,16644382839),(1071,15436030071),(1072,84627500849882925092773908),(1073,1153058409174204617),(1074,14361993299),(1075,279792584832064211142947635220),(1076,693275741144415467583658205204),(1077,140754200223897),(1078,12544240884268099248148),(1079,12544240881519320178708),(1080,12544200348022960726041),(1081,140754200436967),(1082,124825649627337670324174870),(1083,102767107337414175651274781),(1084,10330613577174004998166),(1085,107598567364772951415431204),(1086,136904768561305),(1087,13134568225872584286281),(1088,13171443669380897210376),(1089,2433305),(1090,1441184869865725977),(1091,141304224751712),(1092,250093207523047756379608817689),(1093,6936754982421794029715),(1094,1085497268072390820),(1095,1031427680908976276),(1096,125906699329705),(1097,36573843380488864300204052),(1098,15436415123),(1099,36573843402992017083858973),(1100,76472122102469014796402845),(1101,8412530538214551486492),(1102,1153058409308422345),(1103,117110606307485),(1104,299617156655933672185353617444),(1105,148569731631237256790002532360),(1106,36574175475910540509052953),(1107,119311441272952),(1108,9335110973118714773668),(1109,56826007514468830065565797),(1110,14056905430107817787460),(1111,108203214755541699263127625),(1112,9187509997279993208996),(1113,1121524411662311533),(1114,16644882551),(1115,140754200305879),(1116,11342594180),(1117,8449581673792694198425),(1118,1032535083446701222033088610324),(1119,846776246755074181),(1120,99136086640987943144554504),(1121,11363464594522200285204),(1122,1531291499445788692),(1123,12544348973407935283220),(1124,574474001664461016664517189785),(1125,9187383881097264046233),(1126,267426484283635823224025587732),(1127,309521886043808464729033637924),(1128,84629271867924987473240072),(1129,12685058076),(1130,36573843236356631109640224),(1131,959370086871015589),(1132,545000430124859424),(1133,99516809453716),(1134,16980090924),(1135,990910129817329812),(1136,1589803657569108000),(1137,139104932864201),(1138,732894659137843769623208861704),(1139,1135044010329178313),(1140,99517413490836),(1141,14020088511400132444189),(1142,89070979195029),(1143,299617156213324406606233247773),(1144,116551789551637),(1145,122060287959187),(1146,11806461196058359046173),(1147,12080095261),(1148,123159799587014),(1149,3088753),(1150,213857293451268),(1151,8117414164280441512084),(1152,12618104424505784590406),(1153,139104932995303),(1154,92919269892244),(1155,129665264115498196629422112),(1156,12618104419007823659030),(1157,37783396389387154246508564),(1158,228706539716664),(1159,4464485897595890606100),(1160,37783433413511579112538168),(1161,1085493419445952713),(1162,13872496543863264444457),(1163,15385147558010427047996),(1164,92919269892245),(1166,99516675203221),(1167,11342389367),(1168,1139527813981249589),(1169,1801456345233416210),(1170,99136086636484343517200452),(1171,1040453574210543817),(1172,8707908163811694452905),(1173,8892375604548789969065),(1174,1139539363418030237),(1175,8892375604548789969060),(1176,69218973125754597615673497),(1177,7969898756287098986644),(1178,309521885453314471244691963924),(1179,118761551274137),(1180,2292179711696922393734760173715524),(1181,13872496543860580089897),(1182,7221300422609028972431230869209108),(1183,13134568226422339821604),(1184,119997251061348118198296596),(1185,1085496718316462281),(1186,114860497212360430753120276),(1187,117112149655684),(1188,103366241001619),(1189,103366241132707),(1190,1153058409979502793),(1191,93090424327065744601137177),(1192,97018510885593555963060265),(1193,2695465),(1194,6247281772059056059858950535020564),(1195,732894658104826098746225098777),(1196,99516809379901),(1197,9445872508950931800237),(1198,99516675203196),(1199,13134568225872584187940),(1201,136904701567177),(1202,1837526928593756245),(1203,107598235323386772274618404),(1206,12544222866021097381913),(1207,15436415141),(1208,4169401056556357066777),(1209,107598382910851810972770345),(1211,13134568225872584024105),(1212,267426484283635819374929559620),(1214,32946327961800136819097604),(1216,1139539913710731452),(1217,1062976521022054601),(1218,1531277205727518740),(1219,13134590746069945851940),(1220,972888031773270164),(1221,136904567349449),(1222,1153058409174278345),(1223,136904701649097),(1224,846776247359012997),(1225,846776247359086725),(1226,973128469445687188618243383332),(1227,11806461175717393932320),(1228,1531276106215890964),(1229,10330604554030355259412),(1230,9335178527112722612397),(1231,9335178522162772680804),(1233,1531270608053706772),(1234,141304224686176),(1235,141304223629408),(1237,3911115109377887330308),(1238,1441184869664423961),(1239,1062975421308764229),(1240,69218235075823471862808709),(1241,732891939054749633958316810245),(1242,1062975419295498403),(1243,584376917368210758811641995396),(1244,1126020859833065525),(1245,8634107672321068671133),(1246,207261968826416),(1247,200667986346060),(1248,544968543817826324),(1249,3726688208735562776580),(1250,886468435639809360009598910486),(1251,13134568228071808999492),(1252,89464606297072073175277604),(1253,13134563722822712401961),(1254,1441214007192518697),(1255,1441184869865873449),(1256,1085494519158710445),(1257,2535603290470620503972536155185177),(1258,12581233465902246977606),(1259,125906229502109),(1260,72846488526425624830746772),(1261,815246651317002387),(1262,1040450275608436883),(1263,846776246620889220),(1264,136904567431369),(1265,10330559527380601511961),(1266,89467188625065211949391880),(1267,13134644787066249257001),(1268,6004286543808853847535879765303304),(1269,12102005421855090442248),(1270,2892057),(1271,1873559571420086313),(1272,279800140766024272561253416985),(1273,279804977391657950812012093465),(1274,188574365302840),(1275,1022435876964696212),(1276,3911101602428839280644),(1277,1126029112076771482),(1278,2941249),(1279,7859218287996081184904),(1280,12148121769),(1281,93091014604860055328292869),(1282,3023169),(1283,11843318661460032880688),(1284,118757524668553),(1285,136903694819497),(1286,1153060609002873052),(1287,2089268946557811264937719763304473),(1288,125905692565650),(1289,10920981438528873594905),(1290,1337602078436360224),(1291,75264340179174478960689301),(1292,92919269892229),(1293,765081099126245985893602328601),(1294,1031434827398979717),(1295,1153058409308397769),(1296,8707894651364685750405),(1297,111225344864155832655675433),(1298,279805582334304714428468559919),(1299,140754200354985),(1300,886400735498763035597200875593),(1301,99517144965253),(1302,124825944802264998271008838),(1303,9335038908376978964628),(1304,14496768148),(1305,534836342184368728903346888740),(1306,99517413433497),(1307,990910679707459780),(1308,12618104422856248696902),(1309,139100368904340),(1310,139100369035433),(1312,34155733495842074542809113),(1313,12987016787982039982112),(1314,1441220603993784365),(1315,117110136406169),(1316,25389988015727166691123218),(1317,1607853793696514108),(1318,448179029088805865161474457692),(1319,4612231013362907766876),(1320,125906229502100),(1321,99136086636478846428848136),(1322,99516809420933),(1323,136903627710633),(1324,72846230213461798211363014),(1325,136904768659657),(1326,1711436585461702716),(1327,136903493492905),(1328,15237542086271746891849),(1329,1032479775274808703494756999188),(1331,51179963641380741525400291212349866037),(1332,29140078370836),(1333,972865490711019541),(1334,3726625148993387438105),(1335,940927521757140248149421752349),(1336,140754200436965),(1337,940942028867007175288410570820),(1338,140754200338601),(1339,7221300422609028972433430093930532),(1340,983017480694563784279371964420),(1341,6247130727656345772869639519543300),(1342,9445872513899336925212),(1343,119997251354082093977337881),(1344,96718234970213145297395737),(1345,238710573406298120),(1346,13134635782615975370820),(1348,3911146645022921293870),(1349,309520676712106431784424095804),(1350,136904701681880),(1352,119697676230361338300080188),(1353,1711436583984922653),(1354,1711436584387829820),(1355,136904567357609),(1356,8117540287062857719961),(1360,1121517267924459668),(1361,136904768676053),(1362,1693419987257458729),(1363,940942028867007175288410374204),(1364,72845344643623477736407197),(1365,9335178533708785746077),(1366,279805582444985181619504783385),(1367,14647169687227289714692),(1368,7221300421399992323735570958688292),(1370,8053089726611606090079232778870813),(1371,36573732731534774081331241),(1372,140754468700348),(1374,4464643543925759844381),(1375,13909331477518141374500),(1376,36574359943349078782713892),(1377,940927521757140250348646473773),(1378,4612231007312170688537),(1379,118211795796121),(1380,36573991008492344140259364),(1381,881516070650823149021578166292),(1382,1711436585059000380),(1383,959366238043406493),(1384,176479737282616),(1385,12544348967910376710164),(1387,118757994471557),(1388,84627500849889522162540549),(1389,10330613570576129925140),(1390,959382731254734996),(1391,8560194570494699405465),(1392,815246651317002388),(1394,12080062489),(1395,13134590746619634556964),(1396,127554960040069),(1397,8117346604238918361236),(1398,66498890031626628634001540),(1399,12080840761),(1400,11543650353),(1401,12147007509),(1402,68916741670855888258367620),(1403,35893476559417857741561012497716887612),(1404,128657693253789),(1405,309517654618958859791048974396),(1406,71335183677954748685951124),(1407,32040260867454665727688722),(1408,1062977070777917636),(1409,119697676230361337964535868),(1410,13208400238163696214089),(1411,8117346601489333903500),(1412,122060220711059),(1414,136904701575337),(1415,8117553784115227164812),(1416,1787958191875989522),(1417,136905372639433),(1418,12147990681),(1419,37783433260371047692345364),(1421,103367511472574634396368969),(1422,14020088501504527933500),(1423,387334858734755858),(1424,8892389116999154548900),(1425,1031441426817654949),(1426,14610384316261884182573),(1427,8117553784115428565132),(1428,881516070650823149021578207252),(1429,1031441424804323485),(1431,1531339877957410836),(1432,1153060607928795293),(1433,1042382087253784138944807772196),(1434,9187509993982599512265),(1435,9335083946572678275229),(1437,126035128795207673676472340),(1438,136903761911961),(1439,18135953568272864036233241),(1440,107599010140684363212816420),(1441,8707709974640019669149),(1442,130307497607341),(1443,959366238043398301),(1446,76473782444563979448983709),(1447,1135044011403051232),(1449,6247281772059056059858950535061524),(1450,11806479219252693016601),(1451,71334482607099957166186636),(1453,25691629174821564790792213),(1454,145687572529156),(1456,846776246755106969),(1457,14020088508101262155836),(1458,1139548160517701805),(1459,102762421292397422382063641),(1462,139104060407996),(1463,72846304040972138493558980),(1465,107598567396306946577735716),(1467,141303955292256),(1469,1031445275377049801),(1471,15680218908594258329668),(1472,990910679573217413),(1473,140754468642973),(1474,7221082577807133477003678033133604),(1477,128657156366540),(1480,5132068668660256978251992396046493),(1481,75264340179174479430852809),(1482,7969952819276252684436),(1483,871615572245220233130392420382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1798905,get4 s1798905 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1798905 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a2a14ac2950505 0x170c37e847f000e 0x1c437580e300f2 0x23e437880610dfe) (w 0x14641258555052a 0x1c8c3768033007a 0xcc376803d0496 0x93c312828e800f)) (q (w 0x9fc37584630ff2 0x1bf437b88f904ea 0x125436486ef151a 0xb436a86f70dce) (w 0x1bb401e80070a32 0xcc003837f0066 0x3245308622800f 0x2a5c37e82770aaa))) (q (q (w 0x14fc37886f70dfe 0xcc003803d02fe 0x4a42aa40718dda 0xf4003818500e2) (w 0x17aa003c0330dda 0x163c0038033015e 0x1bfc55286a50c26 0xf60f987030dee)) (q (w 0x184c2c780af087d 0x7cc37f8aa50d4a 0x552038c6d50dee 0x2922064c32305ea) (w 0x22840f281d303aa 0x55637e81490f8e 0xcd403680190809 0x2fc1c182ed1676)))) (q (q (q (w 0x2bc17e83270e0a 0xbfc01980cd01ea 0x1a6c3988455000e 0x1a9430981e30dba) (w 0x2a9434c864d1202 0x92437b81f30e06 0xa3c14882cf0b1e 0x1a94309845504ee)) (q (w 0x1bdc55286a30bc6 0x322125c1f30e06 0x2fc0aa80af04c6 0xcc06680f505fa) (w 0x1ed422a800705fe 0x184c0f186dd0d36 0x1bfc55286a50c0a 0x10c2c7870303e6))) (q (q (w 0xf4016824b0dd6 0x1a9430980710de2 0x1c01986ff154a 0x1c0c37b86d503e6) (w 0x10e49080be807b 0x10bc29b831311fd 0x129c2ac81330456 0x206c2ba857103ba)) (q (w 0x9b44a34071815e 0x1c41c183270642 0x1b7417e81810e0a 0x33420380430b9a) (w 0x2bc07a81f305fe 0x74c0ea809a80e3 0x2adc45081e50a0e 0x11ac03886fd0292))))) (q (q (q (q (w 0x3d417f80cd0dd6 0x1ed435285ef0c0a 0x7cc2a3869b0e6a 0xcc00380430e06) (w 0x129c2ba870480e3 0x299c57e8383078a 0x25f2064c0af08e2 0x10740e981d50032)) (q (w 0x2adc45081e5083e 0x32437e84610292 0x1cd40218071050e 0x1a9434d86050f6a) (w 0x1c17f80330a8e 0x2362021c70303e6 0x32608d80718426 0x1b220aac6f703e6))) (q (q (w 0x1c0c01e81550086 0x24dc003403d8daa 0x126454440438066 0x143c0de8a430e1a) (w 0x18442e386671446 0x71c16982470c1e 0x2cec19741558236 0x92e10981f3037b)) (q (w 0x92c14ac0791461 0x1c042c287050736 0xa0c47c86f102aa 0xcc39981f30dd6) (w 0x1bfc003877d0886 0x1b2410986f70236 0x74c25b861682ab 0x1ed40ee8ae7083e)))) (q (q (q (w 0x182c00880810e1e 0x52412387250fd2 0x1c0437e81c707fa 0x5541438b13090a) (w 0x10c364811b0426 0x1b540f982ff0dfe 0x1c3be84430dee 0x18ca021c6e7007a)) (q (w 0x1b1c4c3870b0e1a 0x184438787b50cce 0x1b2408d82470c16 0x1c040a481c7126e) (w 0x11d437e86f11242 0x10c546843d0fa6 0x7cc01e877d0886 0x1c37b80330dce))) (q (q (w 0x89436e403d8daa 0x83c44b81c10087 0x2e2c19141558402 0x101c1318913099a) (w 0x1bac37f86fd15fa 0x110c235845508c2 0x46c1a0870102aa 0x1bdc1008b150d92)) (q (w 0x55605a81ed041e 0x130c526839b11a5 0x89437f86dd07fa 0x110c37e87050fa6) (w 0x1ccc3be8425025e 0x2d40f681550e06 0x1bdc01986d5007a 0x5ec4ff403d800e)))))) (q (q (q (q (q (w 0x2cc45c41559462 0x140c21a424b8146 0x2824249429b92be 0x1c01e824b0066) (w 0xce17c85d8800f 0xf642c824f0dc9 0x92e0b9815f0015 0x2dfa176c257083d)) (q (w 0x107a17ec6470a46 0xaec21143138266 0x8444a881e2865f 0x9ee310827a83c7) (w 0x132a1bfc16f03d5 0x52c1764405937e 0x9cc014829c8297 0x5c442482ac84e7))) (q (q (w 0x26741d983c700aa 0xab214ec563045e 0x21f2176c0ef13f6 0x2b451d443d88f2) (w 0xecc26782ac887f 0x124e2bf82c90afa 0x264224ac5850f15 0x8dc4ad44b78162)) (q (w 0x101615984048a23 0x178228cc4851031 0x8443a84521881e 0x7140d7887a8a7f) (w 0x134c21541af8972 0xb4c35345598812 0x2d822e6c45b0972 0x2ad42fe45d982c2)))) (q (q (q (w 0x201a2f0c5bd0b46 0x7b22f5c1ef02d2 0xbcc51745fd841e 0x76e11681da8c43) (w 0x7ba312c4091151 0x43c2f046378142 0x20e45918322821f 0x22fc005464784c6)) (q (w 0x19463d987a50d6a 0x1e32345c1330845 0x176436e46a78376 0x176610d82190d92) (w 0x1b96020826d1361 0x86c2fe80ad0d91 0x1c360568ae08ddf 0xea197c2b7065d))) (q (q (w 0x7545b385990b6a 0x2d72391c52d03a6 0x22f23a7c03b0186 0x1ed449e47ad8e1e) (w 0x1174122860b0e1e 0x13ac2c047af838e 0x10aa3fcc3c70fa7 0xb441f5442b8812)) (q (w 0x17d40e443918722 0x201e1d98b268beb 0x230a3d6c3830f59 0x7040a0823d0f3e) (w 0x186c12c479f83ea 0x158c11784929017 0x77c1c589aa8927 0x171240ac70f1676))))) (q (q (q (q (w 0x29e458841cf839e 0x12ac38787351522 0x51c3e688430c16 0x12cc3c644ab838e) (w 0x20062b18800903b 0x16022acc4870ab1 0x139c494482989ca 0x7043464847890e)) (q (w 0x29405b800a9143 0x1af436581a1016f 0xf1e1e388288d7b 0x1b2e01a846b0329) (w 0x1afa0d8c1710361 0x239a35fca010f66 0x9435f435186a2 0x86c2fe81eb0d7a))) (q (q (w 0xbb235ec20f0432 0x1dc02b853305f6 0x21fa17dc0ef160e 0x11242e146bf896a) (w 0x20a62c588728b87 0x2c6a1c5c38b0ae1 0x86c349487385ca 0x22a60b0870c8d27)) (q (w 0x93c25a86b31681 0xf2639883c88d67 0x2b2a45ec3bb0af5 0x15bc35885af0ce2) (w 0x1aca45fc4b5049e 0x1e445f46b388b6 0x22fe22d86bd03de 0x2052349c7370d25)))) (q (q (q (w 0x94439bc73514ba 0x1d6c1ce80911042 0xbb42b282ac84a3 0xeb61d683bd05db) (w 0xeb61d68051160d 0x2a1dec01b0cb5 0x226c474816d075a 0xeb636286d90342)) (q (w 0x168a362c5e90325 0x1b1430646d98222 0x20560b688e88eb7 0x160a410c3bf1001) (w 0x1aca1ddc3bb09d6 0x160e35e88bf0266 0x8fc12081bf021d 0x7ba087c6130c0a))) (q (q (w 0x298403c866d0626 0xc4e12783fd0b86 0x2272359c4910f31 0x13841f746bd86c6) (w 0x226e2c38a748f33 0x34a44ec1d314f5 0xc2245fc1170116 0x20fc296889d0036)) (q (w 0x1c743528605108a 0x227604885470d36 0xb52038c11700e1 0xb56285850d0566) (w 0x214285c1d503bd 0x239e0018abc91a7 0x2cda033c1f500cd 0x12145c948e98766))))))) (q (q (q (q (q (q (w 0x1d0e23687429237 0xbb2475c21b11d5 0x8941bf42ed8456 0x2486053881286ff) (w 0x201a439c53d10e5 0x8dc3fc4807845e 0x170e29e85c28ff3 0x2322271c53909c5)) (q (w 0x7cc03748c986a6 0x14fe0f9853e80df 0x2baa422c0031089 0x8143eb49298342) (w 0x24de1098b3e8faf 0x2102445c22b1115 0x7cc0f148418422 0xc3e001830e83c7))) (q (q (w 0x282a2ecc20f0bb1 0xc477493d86d2 0x25460fa8a7e91df 0x1e7a3ecc44b0fb1) (w 0xc038479f8422 0x256e1c38a8a80e3 0x9e240ec2191039 0x11f446442798a3e)) (q (w 0x1abe0fe86ae88fb 0x24da464c1fb156d 0x8041a0493783ea 0x21060f988408683) (w 0x2cca4b0c21f1585 0x14e43ec4969896a 0x1f0622487c08fb3 0x43a038c1f500e1)))) (q (q (q (w 0x6dc40e410f8426 0x9e61728278903b 0x106a255c2150955 0x1dfc337496b8a56) (w 0x90e1ca811b0486 0x5ce058817303dd 0xff420f86730ae1 0x8cc3d846738896)) (q (w 0xf0c1d882ec8eff 0x454003497585f6 0x2cc3a0497b86ce 0x167e2cf89228e83) (w 0x604491c0290015 0x101c236888d0852 0x9b40598326911b 0x3ee2b180fa92ff))) (q (q (w 0x2c824c8c56316c9 0x22dc3b049a18812 0x274a4d4c58b1052 0x26ae0ff82190986) (w 0xbae1ba82eb0661 0x227a3bbc3470eed 0x29c005489f844e 0xa424dfcb811363)) (q (w 0x2bb22dfc3e90b7e 0x70439249d39702 0x2243f3824093ff 0x4123f3c1f5022e) (w 0x26fc1904a098172 0x2c4403e8940937f 0x1144367494192a2 0x11a437446cf889e))))) (q (q (q (q (w 0x1d22367c6cf0da2 0x100c21a46d182ca 0x8540fa89408807 0x1ba626d8428886b) (w 0x27fa4a0c2270ea9 0x53c49b4a2f828a 0x2244204a3f838a 0x299604488a29493)) (q (w 0x1a360e08a150d19 0x1b5a50ac47b0a9d 0x1b5e31a86c10456 0xc7a533c1491185) (w 0x16144a64a7984be 0x7ac408855494f7 0x28b651686989023 0xc223f1c04d0fc5))) (q (q (w 0x1a6c38e890f921e 0x29fe22f824f0a8a 0x150a411c0971045 0x123c3f14a8788be) (w 0x196c09d883c8fc7 0x5340f24a8b8b36 0x2d4a547ca8b0132 0x1b6e25386db08c2)) (q (w 0xbb2288c5890a21 0x40a54dcb0700ae 0x15944fd410380a2 0x14461df851093f7) (w 0x20fa4e1c9c3083d 0x15741c543bd877a 0x2a761ce8b628717 0x15d254fc4610a95)))) (q (q (q (w 0x2b343c6839d0982 0xeb43794ab38716 0x12d43fe43ad8c6a 0x4cc0b783ad08ba) (w 0x1b221d6c63503d6 0x131c2ba4635901e 0x1b24113823a8de7 0xe761ce86f2901f)) (q (w 0x1bce0d0899313bd 0x277e29d89f51471 0x1bc2371c1ff0dc5 0x6242a543138626) (w 0x1bf422183128313 0x1bac37f8551116e 0x26a4414858b14e2 0xef43d543138aae))) (q (q (w 0x1ac430285af129e 0x1c6a1dec0910d6e 0x181421a47ab8716 0x94432788729053) (w 0x1cd454e87369353 0x21120a3c60b028e 0x3da39bc09103ea 0x14a417040f7872a)) (q (w 0x1d5c00a83090a4a 0x3641ea83e91486 0xb862e08659130a 0x67c52180010075) (w 0x3644c282e107aa 0x170432c85a30b6e 0x632000c0590be2 0xc1a02cc45d028a)))))) (q (q (q (q (q (w 0x8d4598419f85ce 0x17061bc853685c3 0x145a209c4130a6d 0x1fc22f8c14f1592) (w 0xab23efc7df09ca 0x1eec59444eb89d6 0x151a4fac45f0a92 0x235251cc96d0a3e)) (q (w 0x138437e86dd08c2 0xd061a0870109b2 0x1cb453d84d900bd 0x151c3cd87d491ab) (w 0x1e6e29d85810706 0x207211dc2350475 0x1cd411f839d0716 0xe2c341481d8c26))) (q (q (w 0x13ec3064683953a 0x47439c82410a36 0x8fc088868289f7 0x102c4d74a7b8482) (w 0x119c568823e935f 0x1cf42b74ab5838e 0x12f436b81ec8e7b 0x114622886a88daf)) (q (w 0x1b62354c1bf1139 0xef60df8683077a 0x93c59487e50619 0x4744d6468388be) (w 0x1a4e3498240913b 0x8f611e884b13c5 0x1a4a26fc4df1179 0x1a4e08b88d90a36)))) (q (q (q (w 0x1da4305871d1471 0x71c11e484b8c1a 0x22c569423d822e 0x1e063c08240917b) (w 0x19c430986b114f5 0x47446c49e38cee 0xde61bc83dc9473 0x1cb42ab8a7100bd)) (q (w 0xc4c373858b05fe 0x1e404586348627 0x182c03386570dce 0x47407682410e0a) (w 0xf7638183130dee 0x1b2436e82310de5 0x1bf401a88890d1a 0x4744a68a710dd6))) (q (q (w 0x1a9a2abc3130dee 0x27a406b82cf0212 0xfac2ad855d006a 0x17542f486670f02) (w 0x18441c987390dd6 0x90438283510c1a 0x1bdc08e85570b0a 0x23541f743518626)) (q (w 0x1e7c38286dd0b0a 0xd44373809100ce 0x47417f83dd0daa 0xd4638183130dee) (w 0x15442a9848b06d9 0x25b403c863486db 0x1c14305871d0cae 0x3341b685850482))))) (q (q (q (q (w 0xc4c37b811d05fe 0x1e621b6c6f105ca 0x1e7c38286dd0b0a 0xdb4373809100ce) (w 0x4741ee83510daa 0xc4e38183130dee 0xeec26b83ab0559 0x21fc37f43518afe)) (q (w 0x2a5c45981290dfa 0x1b121b6c18502fe 0xe841d643bb806a 0x12d422885750dba) (w 0x27844c786fd0dfe 0x183439a83bb0dd6 0x1b540e389cd0c16 0x2ddc22189e306da))) (q (q (w 0xc4c38088b70aaa 0xeb6381834d07be 0x22dc5bb89e306d9 0xf7c18987010aaa) (w 0x27c21b6c703069a 0x24438089cd028e 0x8f40a08a7c828f 0xbfc375805f0f7a)) (q (w 0x1bf202fc5630daa 0x2ddc02f898d13e6 0xdb436a81470e0a 0x1c0438183ad0dce) (w 0x1b721b6c3df0626 0x71436483ad93ae 0x1c04120823f022e 0xfec21c43dd8626)))) (q (q (q (w 0x182430587310e3a 0x121c0f7807907ba 0x1c04227870302d2 0x1bf21eec6eb0626) (w 0x1bac13b83dd0d7e 0x5fc15a86ff0ec2 0x1bc4189870113c6 0x1bfa1eec70306da)) (q (w 0x1b2437e86eb155a 0xb8444d86b3144e 0x1c0c1ee870516ee 0x1bc41ef83130e02) (w 0x11a41dd43dd86da 0xd8c11388108777 0x22f436483bb0dd6 0x2734305860d0e3a))) (q (q (w 0x71c1b686f10e06 0xc4c38083dd0daa 0x8f447186ea8777 0x1c145bb82e10d92) (w 0x1c0c1ee86d50776 0x8f61ef83130e02 0x26b411f899b0779 0x26a4128860b0ba6)) (q (w 0x140437e8a7516ee 0x5fc15a86ff0dd6 0xf7c18987010e06 0x1bc411e86e70122) (w 0x1f944bb425186da 0x180439f871f10e2 0x1bf437f8a670c06 0x17c1b188630d7a)))))))) (q (q (q (q (q (q (q (w 0x51c3828b770ac6 0x1b9c04882510daa 0xdb437882e5047a 0xc4c380870307be) (w 0x15d4459855080bf 0x1bdc2b483930b22 0x674279849e828f 0x13c12d83ff0962)) (q (w 0x16d42dc86150c52 0xddc007803b0eae 0x266c337830d118a 0x3dc07c876f01b2) (w 0x177c304808b072a 0x18342ea860b0e3a 0x90430886670722 0xa2421d400f823a))) (q (q (w 0x5fc37f84f10076 0x216c38d85990b6a 0x14ac29681d30026 0x20fc46980d9130a) (w 0x1b9c0018091129e 0x1c1400786c90476 0x1cc43818185028e 0x1cd438e870f0c12)) (q (w 0xe4430685d50c16 0x1c0412086110cce 0x17c37b811d0626 0x1e404586d6801f) (w 0x182c1c986570f06 0x17c37b811d0482 0x1c0400786d5038e 0x2a027c1d70626)))) (q (q (q (w 0x1fac3ee816d112a 0x1bf437f84510dba 0x1b54380898b12c6 0x4ac012800a81ef) (w 0x8d44a481eb03da 0x3e44b686c881f3 0x1c1407b86f105ca 0x1ed438e8703009e)) (q (w 0x1bac08e82410c16 0x1c0400786d50606 0x13e02f86f70626 0x158c1168383133d) (w 0x3fc53387050dba 0x1b9c04880670f3e 0x1c3c00786d5009e 0x1bdc08e82410c16))) (q (q (w 0x44440e400f80be 0x151c46c86a50d36 0x1a4c407404f801e 0x129c2e2405f801e) (w 0x1cd441f856f0266 0x1a9434d86dd0c0a 0x151c0278527036a 0xc04887371382)) (q (w 0x1a4c364805f0dce 0x26dc005405f801e 0x13740b780a510a2 0x8c44c986fd111e) (w 0x6d40dd86dd1566 0x90411f80e10222 0x1a9434d86130e6a 0x1b2417f86eb0616))))) (q (q (q (q (w 0x1b5455a87010d26 0xeb2033c00f00be 0x1bdc2408261009e 0x1c0434986c909f6) (w 0x3c02f86d5156a 0x2a027c067050e 0x2dbc14f81810042 0xb741a5827f13ba)) (q (w 0x6ec559402188ee 0x1cd4120823f0222 0x152c352869b0c26 0x1b62033c00f08c2) (w 0x23640dd86a51052 0xc04889c10a8e 0x19c37e804f0dce 0x13e007805f0daa))) (q (q (w 0x1c743da86830dd5 0x217c30586f10042 0x22c46c82410a76 0x162417086c9022e) (w 0x13c3828563001e 0x45c48f88d880bf 0x1c14007823b0d92 0xb843644067809e)) (q (w 0x236437b89a7022e 0x1bf2052c00f1472 0x137c02f802104de 0x1c042b182ff0b12) (w 0x29429d86f110be 0x1c1403386d5156a 0x16aa010c00f009e 0x1bac55585811286)))) (q (q (q (w 0x1da4364830b046a 0xd04120860d1096 0x1bc401086f7023a 0x1c04052853b10be) (w 0x1c142b1800f156a 0x8603386d5009e 0x44441086a9134d 0x1c44e088d90d92)) (q (w 0x1bdc048804f0e0a 0x8437380031472 0x9dc4ea400f801e 0x1e43788b17117a) (w 0x16440f7834d0d92 0x22440b48a97044e 0x1bfc227870514ea 0x86375870102fe))) (q (q (w 0x12d42928649101d 0x1bac3808ae50b06 0x7fc36a801d0472 0x3c1018703019a) (w 0x8432e8590809f 0x13c37e8a75152e 0x74572870502fe 0x3340ff86d50472)) (q (w 0x8600782030e06 0x1bac44d82430ded 0x22da027c23b0d92 0x199437886f716ee) (w 0x13c37e84b90a02 0x71404586ff089e 0x8ec36e86c902fe 0x1bac0108569147a)))))) (q (q (q (q (q (w 0x1c0c00e82390e02 0x7fc1018ae50daa 0xaa007c0cd001e 0x104a010c03f02c6) (w 0x68407782f913f6 0x13e2918b72807f 0xea02fc107163d 0x16cc4ca886f0026)) (q (w 0x26142dd85bd0002 0x4e09f874e8003 0x1c1410c86f30db9 0xee07c800f041e) (w 0xfba02cc1c100b1 0x28f436a406786a2 0x19c2c387030f52 0x45c107881f0e02))) (q (q (w 0x1c1410b86dd1006 0x3c01d86c90436 0x3dc3ea86f080cf 0x914305871d0f6a) (w 0x1b544b881c70dd6 0x45c3bf8a010e02 0x86c40187050116 0xe5400782170dba)) (q (w 0xec36480670dee 0x199c02f88be814b 0x151c35286a30b62 0xe544b6807f0a3e) (w 0x1a6c0c480d880bf 0x17c325871d0b62 0x6ec38084e10f36 0x91451e86d50f52)))) (q (q (q (w 0x1bdc05287031096 0x1c1440186dd00ce 0x45c10d808b042e 0x3c107803b0d92) (w 0xa74176800a8077 0x200202fc1a111d2 0x23e457483830a9a 0x1bac141800b10da)) (q (w 0x13440d08a57007e 0x158c3fc805f0dfa 0x1d417d403f82fe 0x2ba426b800b055a) (w 0x21bc1c1812916da 0xfc37883db0faa 0x17c37e84d10342 0xfe2b186d50ff2))) (q (q (w 0xfa44b2899b0b4d 0x4740df850507d6 0x10dc27885af0cc6 0xc3fc805f0dfa) (w 0x5fc37f86410e62 0x24401f864b0b62 0x84c36484d10dee 0x1b743d887010daa)) (q (w 0x1b9c05f85630422 0x914007820f0076 0x24401f864b0c26 0x1bdc10886dd023a) (w 0x158c10986c909a2 0xec37380bf041e 0x1eb45b6403f801e 0x1ebc12284a70c16))))) (q (q (q (q (w 0x1bf401f8149038e 0x1c043fc811d00be 0x83c26887b10dee 0x1b2405f85630122) (w 0x1b9c10886dd0426 0x2aba01fc00f0076 0x2124275406782a2 0x3bc00581630da6)) (q (w 0xcac0918101100e 0x1b2402881a10dee 0x5442d40758396 0x78437e852d0e46) (w 0x1b54048813302ca 0x412b80128117 0x2b2c4fa81bf12aa 0x138437e870108b2))) (q (q (w 0x22c2e284a709ce 0x72c048824511a2 0x1c7430286130d32 0x1a8c333869b0f6a) (w 0x151c35285b110f2 0x1d4001803f0e06 0x84436e86d50d92 0xec37380bf0426)) (q (w 0x1d408e800f041e 0x84c05f820f0daa 0xec37382110dba 0x272416a4001801e) (w 0x78432d863f0db2 0x116404787a9038e 0x26e4380814914da 0x24437b832b0a22)))) (q (q (q (w 0x17bc302869b0ac6 0x151c35286a10b8e 0xfc38180010006 0x84c36482110dba) (w 0x3c01d86e7017e 0x1be401281788027 0x1abc10583830206 0x1c0436d8187039e)) (q (w 0x1dac3d488d1036a 0x14400983df023a 0x1a9430986050b62 0x1c0c00081850a8e) (w 0x1b2436e81a1007e 0x24410982110ac6 0xec3738003017e 0x1b22000c00f041e))) (q (q (w 0x58405b86dd042e 0x1b540f581ed0f66 0x83c00081ff15ca 0x53c4af4001801e) (w 0x77c03e8a8a801f 0x149c1cb86330027 0xee259856f0aea 0x1c3c39a81df011a)) (q (w 0x210c30585270aba 0x86425e81c51502 0x4e32d8012807f 0x1d6319855d1521) (w 0x714540844f140d 0x9a4374408b85a6 0x29625a877a811f 0xe6c1fe84491499))))))) (q (q (q (q (q (q (w 0x594131892e816f 0x11413240ef891e 0x3cc3ca800a808b 0x20dc00540f78342) (w 0x40626a842a81f3 0xac01181a50355 0x112011c22b00aa 0x2c3a015c16300aa)) (q (w 0x8ac4ba40458762 0x44608e8240820f 0x15620a3c3111601 0x14e43cb416382ca) (w 0x61e309811082ff 0x25420c4c0031471 0x1a009c013029a 0x1ed4210419d824a))) (q (q (w 0x26ac37185230c16 0x1ff20d5c1450986 0x297c57a41cf8986 0x23ac2a341e186c2) (w 0x182c30687350ed2 0x89e1cd86ac8417 0x2a4211cc0a7020d 0xd1c51b423b8966)) (q (w 0x9162538990847b 0x9462a2871103c9 0x11640fe820d0e2d 0x7f42a2425b8006) (w 0x1512130c00308b2 0x12d412d426588b2 0x1bb400086ba84b7 0xa76242887c8513)))) (q (q (q (w 0x91a15ac4470d09 0xb8608d82d5842e 0x18ca176c4f10805 0x76a17dc575072e) (w 0x14ac5c241db8ac6 0xc0e0f281dd00f2 0xc4638e87351289 0xc4e2ad84af0ad9)) (q (w 0xd0625e82230ae9 0x15b21a5c4250e65 0x102c163434d915a 0xd8e205874886a3) (w 0xf921b6c47f125d 0xc9a16bc63d05ae 0x6321bbc0b904da 0x14ac467418d8282))) (q (q (w 0x1c0a106c6f5041a 0x437686f10f1e 0x152c47d850e8723 0x11642f843ad838a) (w 0xef610880aa8777 0x946221813304a1 0x40a1edc0a90bd5 0x122c3fa410381e6)) (q (w 0xf9617c833c87bb 0x4d609a81430e35 0x12cc1ce838b0c65 0x1341a481548287) (w 0xe76203847282ab 0x1eaa1fdca4f0839 0x1f4285440391a6 0x10861a48a308827))))) (q (q (q (q (w 0x9ea08cc11914c9 0x9ee1998331018a 0x73a198c06712a1 0x73e39a87b5028a) (w 0x26d211fc613047d 0x136c1564333968a 0x20ec1564425899a 0x10de2c380068857)) (q (w 0x91a239c0551411 0x18ba23bc11b0426 0x81a24fc461039e 0x130c553420b8416) (w 0x7a605e81e889a3 0x137e430888312ad 0x13ae2ae83870ad9 0x172279c4811031))) (q (q (w 0x7dc088405d81e6 0x13ee01a8a6481e7 0xdc211dc0130475 0x7f4001811d0422) (w 0x14160e387cc8a03 0x18ca285c35301cd 0x2a2c0a1451180ce 0x243c00d81e48a3f)) (q (w 0x71c23b45578132 0x15661af893088ef 0x1d8a2c1c2371699 0xc0034599846e) (w 0x16ae470866e8b4f 0x1d340a784b9127d 0x110c43e86ce8b6b 0xe3c59d869a8b73)))) (q (q (q (w 0x54420b871b0a8a 0x104c0ef88c303a6 0x22425784c10006 0x181439a851e871f) (w 0x1a9434d8099010a 0x8ea042c547108a 0x2345014099843e 0x5bc20481d88477)) (q (w 0x191417e830483b3 0x1bfa17ec24f0726 0x11d437f45bd8f0a 0x11b623686fe88eb) (w 0xa12141c4330505 0x101c37f42858866 0x110622086fe880f 0x1bfa0c1c4330305))) (q (q (w 0x11e437f447188e2 0x11ee23d86fe88f3 0x1bfa237c46f0dfd 0x13dc37f440f881e) (w 0x9fe13f86fe89ef 0x1bfa0c0c1810dfd 0x1e4c37f417d82fa 0x17ae41c86fe8bbf)) (q (w 0x1bfa2f8c6950dfd 0x277437f462f9306 0x18f654686fe8c6b 0x1bfa31fca270dfd) (w 0x287c37f46458df6 0x192e4a186fe8c93 0x1bfa32bc7f10dfd 0x274437f44f989f2)))))) (q (q (q (q (q (w 0x1a0e34f86fe8cbb 0x1bfa206c40d0dfd 0x249c37f4685961a 0x11f623e86fe8d1b) (w 0x1bfa349c4331169 0x1e8437f46958e86 0x1aa648186fe8d3f 0x1bfa1d3c3a70dfd)) (q (w 0xaa437f426f84de 0x148629086fe8553 0x1bfa323c6470dfd 0xf5c37f46ad911a) (w 0x1abe50a86fe87af 0x1bfa359c7df0dfd 0x10f437f439d873a 0x1af6219896e887b))) (q (q (w 0x13f235fc4331129 0x10cc2dc44fd8866 0x1494294834c8867 0x116c12784b505fa) (w 0x23142b942fd8726 0x15ce10a8844869b 0x8ec2ae813f02a5 0x206c2b8857503ba)) (q (w 0x54e566841312c2 0x202211dc26b16ad 0xe4c34e45b9843a 0x1b1657f841a8d3b) (w 0x1b3e32687311389 0x1b5e26984090a31 0x1a9436cc6130e0d 0x1ba600181f70f2e)))) (q (q (q (w 0x8fa379c2110b69 0x70c0c6423f8422 0x2ae10e80aa831b 0xef237ac22f0ec5) (w 0x7dc00184470e96 0x1bee20785368df3 0x29e237fc4d31059 0xebc02e471190aa)) (q (w 0x1cde1a288528e47 0x21ea39cc2171149 0x57c1a8473f828a 0x1a14525887e86a3) (w 0x1d2e29184388e87 0xb0616282c10541 0x21610f80030109 0x191a162c1cf0d35))) (q (q (w 0xe84405464786be 0x15d41d185e50036 0x1ed439a841b083a 0x151438b869b0a46) (w 0x2afc2a145e588b2 0xd323a6c51b0a46 0x1cd438e82230742 0x1d3e20384f2869b)) (q (w 0x185a3abc0f10f29 0x106c2098153056e 0x148c30287b50e6a 0x1a9434d8151027e) (w 0x854130825b0e2e 0x116425a80010006 0x1dbe2478ade8ec3 0x18f23bdc2850939))))) (q (q (q (q (w 0x8323bfc2a9167a 0x1e0625a845d0292 0x13a3c1c0bd1029 0x884532404f8f6a) (w 0x144426447858292 0x184c10a80f28a23 0xc0fb85470d4a 0xc00386bb0dee)) (q (w 0xc00386ba842b 0x184c10889ac8f27 0xc0fb85470d4a 0x1e563c986f7023a) (w 0xf143ca81db0db9 0x1e4c00085410dda 0x3ca0edc2150e0a 0x184c0ed86c90426))) (q (q (w 0x1bdc3c985470d4a 0x1e020edc00303ee 0x2e0c10ac705017e 0x5240e389370d92) (w 0x153c43181290dfa 0xa1c3ff835d0e02 0x1e4e38181d715ca 0x69427e85150559)) (q (w 0x2c02a80450c62 0x1b740d081070456 0x28bc3808079036a 0x2fc3c088a30e4a) (w 0x2a0c3648b830e0a 0x75c5728149006a 0x1e4c3758449023a 0xc00382890d76)))) (q (q (q (w 0x2a27ec1db0dee 0x8ac11c81cd0da6 0x12d436e87010342 0x1b4a28ac4a70986) (w 0x18ae0e68aa90c56 0xb4c4bc82490041 0x154022862b0e02 0x8ac11c800b0172)) (q (w 0x4cc0a786dd0342 0x2b941448515041a 0xc00386bb03ae 0x2fc13b83fd0892) (w 0x1c02315c6f70e0a 0x1b22052c0a50e5a 0x1c1405f80a50c56 0x13f41c886d50e06))) (q (q (w 0xa2435d87930dd6 0x76c37b8003000e 0x15fc26b8824814b 0x8b4315c3ef0592) (w 0x2e0c3648a3f0dba 0x1b54381872d0e02 0x1e2436446d38ac6 0x13f436980a48f13)) (q (w 0xc00382890d76 0x1e2405f40a583b6 0x22a27ec20f0426 0x28342bd8701094e) (w 0x158c40683c50dba 0x1b4e53a86d48117 0x22408e87031082 0xc6441782ac8f13))))))))) (q (q (q (q (q (q (q (q (w 0x283423f83c1075e 0x58c36a4495892a 0xf042d582ad038e 0x139c3dc857b0706) (w 0x125438087890dba 0x4742b1808b0d92 0x71c369408b8e06 0x1c0a24ac11d0b56)) (q (w 0x144a3c4c1db0da6 0x1f34255860f0ad6 0x1e2401a81c70e4a 0x1c0c169844f092a) (w 0x13f40458705023a 0x1e4c37580a50dfa 0xa2435d81d715ca 0x1bdc0ed8003000e))) (q (q (w 0x1cc431384ee8117 0xd408886090c1a 0x1b740a089fe892b 0x115c01a849509ba) (w 0xd1c37886d3023a 0x22c380847f0f16 0x1bac05286fd09fa 0x1aec0eb8ae50f26)) (q (w 0xc00382890dee 0x442045c1db0e06 0x125638c80a58c1a 0x1cd432f84b30bb9) (w 0xf4419b864f0c9a 0x125400985a3018e 0x474001827712b6 0x2a8c37841b7836e)))) (q (q (q (w 0x70436a848d036e 0xea0dbc6bb0dee 0x12cc04c855d164a 0x182c38787350026) (w 0x4740db87cd0d2e 0xfaa009c6bb0dee 0x1b2201dc2cf072e 0x2684136826901ee)) (q (w 0x123449580790112 0x4cc36a81df0dfa 0x254421a865b0662 0xa2438186f700ea) (w 0x75c57284130dba 0xc00381db0d76 0x2c18d87568133 0x14d41368269137e))) (q (q (w 0x3de3a4836306da 0x4cc0b28a0f0da9 0xe0c1cd86c901ee 0x2b342ad86fd0ae2) (w 0x199c01d8099092e 0x182c308870f0e6a 0x1bdc08e87cd0d2e 0x15a42c880130dba)) (q (w 0x75c57287030116 0xc00382890d76 0x8e400541b783b6 0x1c144817102ba) (w 0x26ec07b41718006 0xa240b880f786da 0x76c3818003000e 0xe6c0448934866f))))) (q (q (q (q (w 0x1124257820c86db 0xdb436483370dfa 0x164400986dd0dee 0x2b94381808b0ad2) (w 0x1c14486bb03ae 0x156c24b81db0006 0x474257873c866f 0x2240de436d8ab6)) (q (w 0x3dc36481bd8736 0x4cc1b686fd01ef 0x1bdc08e8497066e 0x15a42c880130dba) (w 0x75c57287030116 0xc00382890d76 0x268407b433783b6 0x3de37b811d08fe))) (q (q (w 0x4420dec11d0379 0x180a0d9c1b313fa 0x1f407582ef00e6 0x166c31484130186) (w 0x17d42fc85f70cb6 0x1ce08e803b0392 0x1cd40a983970131 0x1cc33586610c0a)) (q (w 0x52409f81510366 0x3dc37e844907fa 0x1b7427f86f70266 0x22c2b485910026) (w 0x1aec0eb8ae50e06 0x76c00180070512 0x1b22039c337036e 0xa2436a81bd0a2a)))) (q (q (q (w 0x75c572820d0dee 0x1f600180070d76 0xab41e182db0595 0x22ac3188029034a) (w 0x8ac0058055008a 0x1b2403c81070342 0x1f401a84fb1146 0x474224820d094e)) (q (w 0x164400986dd0dee 0x2b94381808b0ad2 0x1c14486bb03ae 0x6dc0da81db0006) (w 0x13ec364402980e6 0x3dc0b281710daa 0x1c0c0eb8ae50512 0x1c0ed86bb023a))) (q (q (w 0x1bf203ec6f70006 0x1b74039807d0052 0xa242b485910026 0x1c35d81d715ca) (w 0x22c0ed87030006 0x1c64306889c8027 0xaec4bc402983ca 0x290c3378a89056e)) (q (w 0x1ed414d407385a6 0x1cc32f86610e62 0x1e455086f104ee 0x1f9c36483c50052) (w 0x6fc227811d0006 0x13c4284402987fa 0xb4c01484a9130e 0x13c433c4029889e)))))) (q (q (q (q (q (w 0x1b1203ec3fd0952 0x1ed448085030826 0x198432688750c0a 0x1f4039865f0cd6) (w 0x1ddc37882770b3a 0xff4014813f02a2 0xa0c35d811d0006 0x113c37b82d3050e)) (q (w 0xebc07d4029837e 0x1bf40b1884704d2 0xa240e386d50052 0x91428740298e06) (w 0x91c1c1860f0b8e 0x47436e80290b56 0x113c37b82d30d76 0x1c0c38285850e02))) (q (q (w 0x1d7c54486f08053 0x12fc25684f50796 0x199c287850d1486 0x2a0430786110b8e) (w 0xb4c2278029038a 0x4c38285850e02 0x75c57282870506 0x1aec08e82890e06)) (q (w 0x1bdc001800703b6 0x215448d40138116 0x2e2c59a40298dae 0x1b5c014857709ca) (w 0x6c09f86168053 0x143c20d8ae705a2 0x1b52039c44507fa 0x224533807d9416)))) (q (q (q (w 0x1cc25385990d92 0x171c3d184130dba 0x182c307870f0f6a 0x158c08e82ff048e) (w 0x1f2039c6eb06ba 0xa437e8073038e 0x75c57284ff0b22 0xd7404586f70d76)) (q (w 0x1c14480130dd6 0x1ce0ed87030006 0x1f60a4844b0419 0xa240398b130e01) (w 0x4c3758003000e 0x40a009c1db0e06 0x135c156800b0172 0xf143fc81a10472))) (q (q (w 0x1b7436485630dea 0x83c1088213017e 0x1c144801300e7 0x1cc14440138006) (w 0x1bf2039c003000e 0x1b54099814f1162 0x1b7457888410fd2 0x148417983170b06)) (q (w 0x2e4053800b081e 0x75c57280790ac6 0x1c0c2c28701023a 0xd74375408b8e0a) (w 0x53c25c85cd0606 0x183c38787b50b8e 0x1b7204cca810c16 0x101c27c40eb8b06))))) (q (q (q (q (w 0x3de15382ab04e2 0x19a436e80990df9 0x153414080f70b06 0xbd4192832106ba) (w 0x1c0435d81810016 0xf1455085630b0a 0x3de14487030e0a 0x110427c84a10cad)) (q (w 0x11bc203826d0502 0x160a014c5850052 0x1b7411b8055008a 0x3dc01486fd0132) (w 0xf140458aa10ac6 0x1aec0eb8ae50dee 0x4c00180070512 0x1c0c2c2870100e6))) (q (q (w 0x219a022c1db0e0a 0x22424e86d50292 0x1d9c005408b8d92 0x1c0c14481810052) (w 0x22c37e8563080e 0x161438086bb023a 0x1a7c15640298e06 0x3de5c083c1075e)) (q (w 0x1b5207dc3470c69 0xf2c5208103893a 0x2c07d86eb0676 0xbc41a3852101ee) (w 0x161438080450052 0x1bdc35d81d715ca 0x1c0c00180070512 0x76c38280730026)))) (q (q (q (w 0x1160a487248053 0x11207bc3290721 0x1b5437e81c7006a 0x1abc2ef87010886) (w 0x11608e85f10a9e 0x20341e280990db9 0x195a045c11d0116 0x13e4269857b0632)) (q (w 0x22c37e846f080e 0x1bac022856309fe 0x1aa438040458c92 0x192407b8281008a) (w 0x75c57287050052 0x1c14486f70d76 0x4c0ed87030006 0x2b3417d402980e6))) (q (q (w 0x22e0c386b6808b 0x1c642098331008a 0xcc2022c373014a 0x18cc24a80998826) (w 0x1bdc02284c1095e 0x1c35d81d715ca 0xdcc01480730006 0x159c29b40458dfa)) (q (w 0xbcc0098045080e 0x11600180070512 0x1c04274803f0db9 0x101c134808f0cae) (w 0x13e201fc2ad08de 0x1b543c7847b0502 0x1c042c882150c92 0x11401f86fd0ad2))))))) (q (q (q (q (q (q (w 0x2b9438180130052 0x1c14486bb03ae 0x23e0ed86f70006 0x2e52052c0130939) (w 0x1e1445186c900f2 0x97c16c82a1005a 0x3de0a482ad06ba 0x214416d823b02f1)) (q (w 0x6d40d0822b00ae 0x28bc39284a70dba 0xd423186c9041a 0x52407b86eb09f6) (w 0x1cc08e80a50daa 0x11401f86fd055a 0x1aec0eb8ae50052 0x1bdc00180070512))) (q (q (w 0x1c0c009808f08ea 0x1cd4581408f83b6 0x149c0ea85d300ce 0x3de3ae80d91146) (w 0x1b540d581070db9 0x924135800b093a 0x22436483c3064a 0x1cc08e80f700f2)) (q (w 0x11401f86fd055a 0x75c57287030052 0x23c20785350512 0x1c0ed86bb0026) (w 0x1b5207dc6f70006 0x1bac07d8035014a 0x29600180070d76 0x1e4160802d01ed)))) (q (q (q (w 0x11e412f89f7063e 0x23c29a80a506ba 0x114156803f0dfa 0x1aec08e81d715ca) (w 0xc00382890e06 0xa4039801303b6 0x1e0437e403f8dee 0x11d423786d50e02)) (q (w 0x15a45a7404588f6 0x4c0398029008a 0x1aec0eb8ae50e06 0x23e0ed8003000e) (w 0x11404781ad07ad 0x4c0398029007e 0xa2435d8ae50e06 0xc0eb800703b6))) (q (q (w 0x2c6c3898856800f 0xfe10f88268027 0x11624887db0b4d 0xa62a885870051) (w 0x1c42039c1650739 0x23e299855f0ac2 0x83c25388c90839 0x1a052c57f0af6)) (q (w 0x52405240078b12 0x11842a2869b0f6a 0x20ca052c00303f6 0xd5c37b40f789ee) (w 0x41e1ac86f681f7 0x1bda0a8c3670ded 0xd6c37b4153876e 0x5c62c586f682c7))))) (q (q (q (q (w 0x1bda0bcc3bf0ded 0x48437b41238246 0x61e1dc86f68243 0x1bda0d2c3b50ded) (w 0xb7437b41ab87da 0x6ce16f86f6835b 0x1bda0dac3650ded 0xfcc37b41b7869e)) (q (w 0x7261a186f6837b 0x1bda0edc3a90ded 0xeac37b423987e2 0x49609286f68477) (w 0x1bda122c3f90ded 0xfdc37b425f87ea 0xa061ef83d884d7 0xdba14dc3df0b25))) (q (q (w 0xf7c1b542ab87be 0xb061ef8590856f 0x19f2165c4831255 0x3ec04742d18762) (w 0xa62b48028811f 0x215a16cc2190dc5 0x14f458d42db8a7a 0xb7e0ff850485bb)) (q (w 0x11da177c4b90775 0xec402e42fb83e6 0x4e29e80128607 0x179219bc00314fd) (w 0x14f4530433b896a 0xd1e0a9857e8687 0x97a1a7c1c70fad 0x2182032c26b00ca)))) (q (q (q (w 0xdec2e0425f840a 0xc2e102830a84d7 0x25621abc1690c6d 0x14321acc5750266) (w 0x26ba0dcc4f50372 0x1c741a6830d094e 0x68c5a1434d8742 0x50450d85b88347)) (q (w 0x9121adc1f90386 0x240ba43658216 0x5442a94175800a 0xdae30d863286cf) (w 0xc2a3436d84b2 0x1e9c38e836f8d36 0x12f43804373812e 0x294432b86dd08da))) (q (q (w 0xc4412484a700f2 0xc4639a89170aea 0xdee4ab89530d71 0xc44364860b0ed9) (w 0x16143828393162a 0x16f43bf820f02e2 0xa240e0843d0f4a 0x1afc36a87030dda)) (q (w 0xd2c2a0863702d2 0x5cc1a8800a8623 0xc461a5847f0622 0x1554182835510c9) (w 0x2bec35884750b5e 0xe5438284c30aea 0xd4612781710b0a 0x1ac436a86710e7d)))))) (q (q (q (q (q (w 0x5441d083410e86 0x116c25c866516ee 0x85c1a88701038a 0xe4658a86c886a3) (w 0x10fc160439d86a2 0xc9c11c80e88753 0x4ac0c78923005a 0x1b540bb81cf0bce)) (q (w 0x2d40f781570266 0x544377839d0dda 0x116c0e281a716ee 0x5de37586fd0e02) (w 0xc9c124868b03dd 0x1e4405a83610af2 0x1b243da83510dda 0xb042e683a90d0e))) (q (q (w 0x1c0422d84b902ee 0x279a0bbc6fd0dd6 0x1ac423a86d50ce2 0x15d43be836102ae) (w 0x1b241a8839b0dda 0x1c1437784c3162a 0x1bf40bb81710b0a 0x63e18881778dd6)) (q (w 0x10fc36482170485 0x7141a586ed0582 0xdfc36e42398e02 0xcf2121c3a10682) (w 0x16bc3ea86f1165e 0x1b241d082430d62 0x1c040f78079015a 0x1bb42a98b7702e2)))) (q (q (q (w 0x5cc005815f0696 0x54454b863d0d7e 0x90e0a8863d0506 0x2c188c7eb0db9) (w 0x11fc35f82c10472 0x5cc2a98555152e 0xd060b486bc8473 0x2c5c22187310e95)) (q (w 0x231c36482c70c82 0x2b410787050816 0x7ac2e8800b00f2 0x9dc1a0863703de) (w 0xd5437885d705ca 0xd2c37682430472 0x1b7211cc1730dd6 0x1dfc2de816f031e))) (q (q (w 0xd2c0b982390d06 0x90e044835a8473 0xb1e3b1820f05bd 0x26140dc81130f19) (w 0x1bb4154809109be 0x12b437e8563058e 0x143c15c84a70972 0x178c30686890526)) (q (w 0x17b42f487030e3a 0x1b243eb82750bce 0x11a4169837b12ae 0x7e427f82430386) (w 0x24601a82870282 0x1b6c0fcc3ef0db9 0x1c0400382050b72 0x136432b42438112))))) (q (q (q (q (w 0x115423086fd04c6 0x24ec2a486eb0886 0x1c04121870f0d36 0xc00086ed040a) (w 0x90c24986c88487 0xab2121c701000e 0x2aac3b184cf0606 0x1c0411a80bb0ac6)) (q (w 0x90c37380010dda 0x76c15642438e06 0x98c5bd882f034a 0xbcc0ed8708834b) (w 0xaa6102872e83b7 0x9ac584884d0015 0x192c4898181055a 0x1b9c37886eb04fe))) (q (q (w 0x151c001853b0616 0x814552840708da 0x2a7c37e426b8552 0xa02135c20504d6) (w 0x181c346827f85ee 0x194a154c53906a6 0xb1e5188ad70142 0x2012140c37d0501)) (q (w 0x1aec29d86f10552 0x8042a342a984d6 0xb1a154c2a905ef 0x14ec37386f1036e) (w 0xbdc163c1250006 0xaa613586bb0552 0x10340ba812d1245 0x20bc2668565094a)))) (q (q (q (w 0x4b620384f71342 0x5d615d84990991 0x2dca14fc1ad053d 0x146c29182650f76) (w 0x12d44b486b10ada 0xc0e10d888485ef 0x3a2185c1c10d95 0x184c52243418242)) (q (w 0x28b21a5c5450d4a 0xb6e22982db04ee 0x9bc15681ad01ed 0x11b435981530476) (w 0x15ea07bc563141a 0x3dc37e426f82a6 0x23ba07bc45508c2 0x15f41c1832b041e))) (q (q (w 0x1c2b18a0d09b2 0x774042851086a3 0x15d440d855b0572 0x1cd41c589110c86) (w 0x1a9430288d30d36 0x24a2042c0030a8e 0x50c36e81a111da 0x435d88450cb6)) (q (w 0x1a6c38e85570e6a 0xc2a386a50c0a 0x24a436e435b83ee 0xd6c03c851f06f7) (w 0xe0c1d086c90242 0x2fc4698557010a 0x1c7439a83510e0a 0x151c352869b0c0a)))))))) (q (q (q (q (q (q (w 0x1aec27f81f70006 0x234c54743518002 0xdbe387836e86b7 0x6e00d801903c9) (w 0x22e21bec151152d 0x1b221abc35702e6 0xd0c34c4227844e 0x1274375853d150e)) (q (w 0x55c210835f0de2 0x55e05a83570dfa 0x59c0ab81e10e05 0xd5c05a8add148e) (w 0x5440d7870082af 0x1bf40bb85530e5a 0xd5c49e86eb0dda 0x58436e813302ae))) (q (q (w 0x7860a8874282cf 0xff413b84b91271 0x1bc40a88701088a 0x21ac2a9872d0c7e) (w 0x24f4375824f02ee 0xd5c37e81570dda 0xbf425a81e0873b 0x155406e81ee83c3)) (q (w 0x78438087e1091a 0x8cc36487050742 0x59c1ce86dd1152 0x24f43758651041e) (w 0x55c37683570dfa 0xc0409e871a81bb 0xc3417382e9012a 0x25638e87b5060a)))) (q (q (q (w 0x194209ec0dd10b9 0x78638281678452 0x1bf422f813d0a85 0xb9e06e870306ae) (w 0x1b2445484d10db9 0x93c2ec86430742 0x1bb41ab86fd08be 0x1ed406e870302ae)) (q (w 0x18e2180c69b0e6a 0xc142d2838d073e 0x14a420080170106 0x106c5948423138e) (w 0x15ea041c45f049e 0x2541c18395134a 0x12e426284b10e02 0x1b743648083094e))) (q (q (w 0x158c3288233046a 0x1c743da83010e0a 0x93c22f82e70d36 0x55c37683570dfa) (w 0x392041c0dd0e06 0x8d4328409586a6 0x1b74261870505cf 0xc061ab86fd1152)) (q (w 0x39204ac04d0129 0xb941828395036a 0x55c37680950de2 0x4c429b4095809a) (w 0xe8417187050ac6 0x2c418683090016 0x1bb404a80790142 0xe4404186eb02ae))))) (q (q (q (q (w 0x5f448e80e4812b 0x1bf406e8703088e 0x1272098c04d06ae 0xd5c37e817d888e) (w 0x236a184c0dd0e06 0x1c1438a874d0266 0x1bf4056830105ce 0x1c0c0ab86ed06ae)) (q (w 0xfea173c13d01ba 0x1f8c380430186b2 0xc0426184b50dba 0xc0634d87b50e6a) (w 0x1e41acc19d01bd 0xb9c36483950faa 0x6d41a986f10612 0x13409e81570dda))) (q (q (w 0x142a184c0830dd6 0xba438d438d833a 0x24740cf8307024e 0xc4c072819f80f2) (w 0x1c142a1869b0e6a 0xb9c364839502ce 0x13409e80dd0e06 0x1bf404a825704aa)) (q (w 0x4c40ab86ed06ae 0x39604186eb0612 0xd5c37e83010a85 0x59e09e80dd0e06) (w 0xa8624781ad0541 0x4c40b387710e09 0x59e04186eb0612 0xffc378827908f9)))) (q (q (q (w 0x67c3ea8307024e 0x1cc40b38079123a 0x37438185430d32 0x1bf412b8255027a) (w 0x4c40ab86ed06ae 0xc2407282a10e02 0x1bac02680950492 0x2b41a040958106)) (q (w 0x2541d081e08263 0xc2407281310d92 0x1bac02681570dda 0x5f42a140838106) (w 0x1bf4041871d0d36 0x4f406e870306ae 0x25617e81288107 0x37611488d70ee5))) (q (q (w 0x2a072c1870d91 0x1dd43d986b503d2 0x2f405488b88253 0x1aec00086ed03de) (w 0x138c24e41318106 0x4cc04186bb0406 0x1bf40b086dd0986 0x127209ec13102d2)) (q (w 0x4a40f386c9016e 0x1bf40b086dd0986 0xf6c08386eb02d2 0x4c435a82f514be) (w 0x20c35d80010dda 0x1bb444f813d0e06 0x2de04186bb0002 0x274c19280fb04e1)))))) (q (q (q (q (q (w 0x1600280090152 0x1bb405b80dd0e09 0x2604186bb0002 0x15bc24d849905b5) (w 0x12243e440838ab6 0x4a6387890c81bb 0x1bb435d835f1311 0x79403c80970112)) (q (w 0x117c36a86eb06de 0x4c6110820d08c2 0x1fdc0998a6f0df9 0x734247804d0336) (w 0x1cd435286050dba 0xc0fb85450d36 0x1bf41c78716827b 0x1bb40ef80ef0a4e))) (q (q (w 0x4f435d80010112 0xc2a286a50c0a 0x3be0fb82130dba 0x4f60a784c30261) (w 0x1c140d3817d01dd 0x2bfa077c1490daa 0x1ed432a841b0102 0x149c291855b0aba)) (q (w 0x117c2a287170d36 0x55e0fb82210006 0x1bac19d80ef0e01 0xc098813f02ae) (w 0x3be0fb87050442 0x14440ea80810ca9 0x151434d87351526 0x7dc1108003082e)))) (q (q (q (w 0x4c626084af096a 0x1a6c302873514dd 0x3bc09885470d4a 0x1c140fb813d0dba) (w 0x1c02077c5690006 0x139c26c86dd0a02 0x10a2098cac50e0a 0xc64204862504a2)) (q (w 0x15f42bd820f10aa 0x7f404480030262 0x4c656287050ac6 0x4c409ec0070535) (w 0x4c63818ac50e0a 0x1c0c562813d0e09 0x7940a781f8827f 0x15f410781fd0112))) (q (q (w 0x7f400181290ac6 0xdba094cac50e0a 0x215455c415783fa 0x2ac36e84d7045a) (w 0x1bf409f812902ae 0x7f456287050262 0x16d2055c7030112 0xecc496412988b2)) (q (w 0xa244bd85528263 0x90c58a86ba827f 0x1c37380090daa 0x55e27f84930b0a) (w 0x17542f489e515b5 0x7fc01a82e10c1a 0x58600486d50382 0x91c30685e90315))))) (q (q (q (w 0x17f400486d503fe 0x4740b086c90176 0x2436a81c1006a 0x76418e888e82c3) (w 0x139c119858110aa 0x53c10641678ac6 0x11cc4a389be82d3 0x5f61188107168e)) (q (w 0x46c35d8a350d91 0x252c005418b823a 0x8940cfc7a5096e 0x1b240c3817c839b) (w 0x73435d8289022e 0x18aa0bec10b0316 0x95438d418b8ac6 0x15b4291841b0296))) (q (w 0xa220a5c3130272 0x1920ecc55302a2 0x54c04382f106f2 0x2ddc2b181d9020e) (w 0x1963828287082a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,696345),(1,974901),(2,564567156693471053442960220256),(3,141304224686133),(4,1482921),(6,10872832005),(7,107598382906348209667743789),(9,36573806496007915934654520),(13,11363505130768479723525),(14,1121528809709043769),(16,7231902892548345135237),(17,41875550172945382252318836693843116165),(19,4706083593994918255770734557307016),(20,139104932921397),(21,64382716264812289597800581),(23,84626873593025476553809925),(25,118208037290131),(29,12987070831176427577376),(30,36573806527532013210501156),(31,11400650854583381696557),(33,12685058092),(34,9335174008116509614133),(39,126035055102833362311913508),(41,9334975842585475784852),(44,10920981453923043090473),(46,990912327162503316),(47,1139536613497741469),(50,1121464483714957385),(51,1787984580960362514),(55,1441181020836929568),(56,66524010487833),(57,1062975417752035430),(58,119697676230352541602906172),(62,309517654618958839448137539625),(63,1531274456545304595),(65,63140865400601117188541637225087467576),(66,309521583959873461667244736565),(69,1715924788369096729),(71,1139548708729856096),(72,626431815611803674585671737369),(74,616564564105306909766318727208),(76,983017483092843179695216697369),(77,25388696716618210033680388),(82,633901773896568221343680995369),(85,74961407662355049278054425),(91,12148088957),(95,16911933493),(96,11363446580124294914068),(100,4464643543923813687325),(110,8449626716386238996644),(112,1441220603993759785),(114,121510329843740),(117,9335178521064938643500),(118,139104932995241),(119,563016480653221917),(121,11806461196059365777433),(123,77380587593271601911300137),(124,70126147105793891342983314),(125,119311307448416),(127,126033911278573611454472212),(128,1058473471150235812),(129,835624),(131,136903762026592),(135,15975389330119460298781),(136,1441205211099496473),(138,1474679),(140,240178503574932039596926771208),(144,88521223381088),(145,10805813344),(146,10805780576),(148,7221300426538369927574301683654701),(150,72846451646457070977613926),(151,139102516584601),(152,139103926198429),(154,32039854976019254292553746),(156,13134568226422339739683),(158,1157564209098924085),(159,140754200199348),(161,14611532742961547149357),(163,8707908163813104066771),(165,517288350901207520161416034507152096043026),(168,136903761535072),(169,139103053717600),(170,968391031363281049),(171,16980517021),(176,7859128180264036311065),(177,119311307055200),(179,1139536614101786797),(180,309517654655852327595556642861),(184,141303956250720),(185,125906229338245),(186,33854018617341321618866220),(187,77682671415719310182785069),(188,139103053258848),(190,136901345779745),(191,1693419987928932408),(192,1335398),(193,11275616359),(195,121510330343520),(196,4464548947990673793049),(197,1153060607123488941),(198,89464680084048368416170025),(199,77682671474266105338601517),(206,10805780598),(207,103366241132697),(208,11611168925),(209,71335294173749613505568925),(210,72846340952474135471661152),(213,141302211256416),(214,132505178546272),(215,34155881083312061513310244),(216,8892362071208375713925),(217,14027399264),(218,119310501748832),(219,119311441272928),(220,111225344837137533896089645),(222,141301808111712),(228,119311441764448),(230,12148121753),(231,126035128849273409461657641),(236,140754200199264),(237,8449595192838920413280),(241,29140413947945),(259,1441220606745313309),(261,563016480384811037),(262,309517654655852327595556642852),(266,9297667975436602613801),(275,386275075690452157348444905532),(284,1121522214719889561),(285,139103053766752),(286,1121517267924459716),(287,1950089428534165549),(290,9445723876418527690848),(293,125906229436562),(301,309521583996807468466944901145),(303,84629271813875194875027476),(304,13872496541113680044057),(306,13872496543863264813112),(307,1441237651054927928),(308,1053968221517553861),(309,206716306530329),(311,9445872513899808071776),(313,574473094970082794893888233608),(317,56826890396706565444829101047270285316),(318,812187197062890234389042069512),(319,122609976631393),(320,14966546529),(321,13423403111),(322,14362927207),(324,1736856),(325,25390430926758660729356297),(330,14496768021),(332,93093302455990407146053652),(333,141303889133665),(334,136904567234713),(335,72846340893919642727284832),(338,222658218901580),(340,25233924137),(341,9150562459340244189281),(346,36574359938870219509268516),(347,9150562459341049888865),(351,990912329042010260),(352,141304157569121),(354,113945870653127117714595881),(355,84120760672352),(356,1153060609606656188),(357,1085493417432424617),(360,122060489269405),(362,11806168435144545009693),(363,7951576108272613754849715640926240),(364,11806479210456868528153),(366,12618036868861838114889),(367,11806425167262346715161),(368,11806353087127515144221),(373,12618104422306761334854),(374,108203214796076295335501894),(375,36574175462399742365311021),(379,309521583996807486059332313124),(381,11806425167261876953117),(385,1441220603993628697),(389,732897075956465326355307069465),(391,4464382312605236305939),(392,139100368953388),(393,1711436585059000412),(405,139103052759068),(407,13134550210374026240036),(408,119997251354106832988872722),(409,8449590678241492107427),(411,299612018020282584204778577940),(412,99135754550045674891190342),(417,1860043277731553353),(419,9445872513898264363104),(421,37783396506504933813911597),(422,8458331830832712076716418747572244),(423,4464621012730530529305),(424,8892362034369568350261),(428,84122572750966),(429,983017483092771122101178769453),(433,9187564042123245551779),(434,9445723876418527166497),(435,140754199715936),(437,178677753790540),(438,32039855012065095822385156),(440,36574359983883674989207584),(441,36573585094536187668242461),(443,8449599696438547423365),(445,990879889489035308),(446,1121522212639285344),(447,15369412781),(448,1441214007192494121),(450,1950120765085360169),(453,1711436583985127484),(454,968384431072018550),(456,12147957788),(465,14020088508100255383581),(466,32040076413534074370097180),(467,118211795820646),(470,36574175493949130623352877),(478,11363649243757330931732),(483,9335178527111715979421),(484,15237542086271746777158),(487,12986944727639021322271),(489,1765463836863447070),(491,1085496718383431782),(494,1153058409979388057),(498,118761685827731),(513,517280375533227853162701345636634838974468),(514,37480832969676654895570988),(515,15369789542),(521,11363464596172608577555),(530,132507057823962),(533,9335106460721517985940),(536,8560320691627646886052),(537,9187235237564978634855),(538,14648101971933647937561),(539,1157564209166491766),(542,136902687793254),(552,13134590743870720811049),(566,132506789388390),(568,128108474212454),(569,66498779238551853317988485),(570,136905372803174),(590,1384550),(591,37783396429919550892777513),(593,136904835653801),(601,1711436585058664493),(605,14020088508101597700156),(612,33853944816854227697106988),(629,1711436585126076507),(630,34155881083312061513310249),(633,8892393618949313044681),(640,4464621025925475442713),(643,107598235323386771469148165),(651,36573843236356631646584868),(652,9187541524128665870537),(663,15237560108916392214578),(671,1387137825644060713),(683,841892318466663818173002194949),(684,8449568162993812086937),(697,4612230984772182491156),(705,9335178521064938774685),(711,1441237649175543861),(714,30224768984008544149979140),(715,213862125879372),(716,9335178530960543424669),(719,1254513718196753809412),(720,220459195646028),(724,299612925304997153128940077076),(725,279803768724151302209151565856),(726,3481897),(728,3547417),(730,7221300424120186246951716562313261),(731,3252489),(732,93089354384378223936118804),(733,26105724958),(735,257520848090832965900962103304),(737,3800484190580992712724),(738,1062946280693858461),(739,3481969),(740,37783433413508830937448504),(741,3252501),(742,13577312600539970215981),(743,3252503),(746,3449113),(749,117110136283164),(752,762601591790601038288946184221),(753,3514697),(756,3449129),(757,1031441426146426982),(759,3547433),(761,3481901),(767,111225344855152483302449200),(770,3547445),(777,3547457),(778,3219781),(779,25390246441303525124358148),(780,9335178527112722489501),(781,3252549),(782,139104932995304),(783,3252551),(784,1139531116745236628),(786,1139539913710534820),(787,3449161),(788,216061149134924),(791,1062975419899781222),(793,217710416576588),(795,99516809420947),(797,4132548103554900525128),(798,136904567357542),(799,140754199847014),(802,1139543212245418086),(803,69218862391235961693569126),(806,3383639),(809,80273208189047),(810,36573843236356631646584852),(811,1062977070777794662),(813,218256615301124),(814,1085493416425791590),(819,3514721),(820,9224403481030506987717),(823,12987016787981905764384),(824,3449189),(825,2535603288959610947528625515470884),(831,959359640101134483),(834,136903694557286),(839,2048704126141286925042070294044694),(841,16643973223),(842,1085493415888887910),(846,309521584181306454744544804920),(851,3911115109377618812958),(854,1085497267937493094),(860,99136086609449551411879961),(862,11275640935),(863,11275493479),(867,119997251061348118198296605),(869,732897075956465328004574511129),(870,217706389577757),(871,124825944775242849677000726),(872,9187564042126802395305),(875,9335174026812234309833),(876,1950120764816924717),(882,69218862265128575325905029),(884,544997684231446573),(889,881506399428733672723329753133),(890,1139548160517644445),(892,4464575992128224993300),(893,137453047668838),(895,9335110973117842399401),(899,1441214006924058669),(900,8449599696438547857609),(901,12986944727088997072925),(902,815246651317002393),(903,3416373),(907,309521886523486864888958517304),(908,3449141),(909,3911115109376611991556),(910,3416405),(911,3481957),(912,304564685462062108636824903716),(913,9335038906726033367188),(914,257509664124904848196626546696),(915,1697919185952612393),(916,207261968826400),(917,4464643547772372844576),(918,140754200436905),(920,3383655),(921,140754200207513),(922,3416445),(923,968391031967522918),(924,36574175475902293299404825),(925,2924865),(928,972894628239057029),(930,8892375604547783336099),(931,9445872513899741094076),(934,4538444037068069576740),(935,8892393618948440531046),(936,93089501971846011145265193),(937,12987070831177568092189),(938,959370086870974621),(940,990910679572750483),(941,11843278100472325808136),(943,1121518367436087494),(944,309521583996807475064216133657),(945,9335178530960543547549),(946,11806425146920106434585),(948,3449209),(949,1441205210294067225),(951,8892235963821471334553),(953,16980025508),(954,117110606307475),(956,126034354072506568654004260),(957,14362927273),(958,136904768659609),(961,117110136479877),(963,8117540287063797285010),(967,140754200223957),(968,117110606307481),(972,140754468872365),(974,959377231817367688),(977,13134590743870720876589),(984,9335178538109248176301),(986,3416421),(987,3023205),(991,299612924972964776347271864349),(992,31133566511757491043901476),(993,299484376366985252406441711015806212939812),(994,117111478231159),(995,13134626772667739963428),(997,1153060608197230636),(998,11806353089327075295257),(999,1693478812337643576),(1000,196270946582584),(1001,9335178522163913654445),(1004,36573991003988744512839721),(1006,139100369035428),(1012,18135953568272864036257812),(1014,846776247359135892),(1015,1139510223138218132),(1017,206716306792489),(1019,1085493415888887944),(1020,1139548158436941981),(1021,84632186322877647318884372),(1024,140754468700317),(1027,1139531112986681484),(1030,1153060607123366045),(1033,117108525662355),(1035,8117526774614708166803),(1041,11363577186163292930077),(1043,1391681012522385468),(1045,118761551609942),(1047,1085496718383685828),(1048,990912329042010308),(1050,206716306907192),(1051,8560320691625230835845),(1053,1139531116543770772),(1054,93091900048575593386975268),(1055,93090424327065744601022489),(1056,238715522013986836),(1057,309521886043776916988835004441),(1058,4464382312605236477972),(1060,1139539909952176268),(1063,3514649),(1066,139103926198485),(1068,1693419987257598008),(1072,84627500849882925092773908),(1076,693275741144415467583658205204),(1077,140754200223897),(1079,12544240881519320178708),(1081,12618036868861838139465),(1083,102767107337414175651274781),(1086,136904768561305),(1088,13171443669380897210376),(1091,141304224751712),(1093,779210707002622099),(1095,1031427680908976276),(1097,36573843380488864300204052),(1099,36573843402992017083858973),(1100,76472122102469014796402845),(1104,89464237222579010401542152),(1107,119311441272952),(1111,108203214755541699263127625),(1113,1121524411662311533),(1116,11342594180),(1117,8449581673792694198425),(1120,99136086640987943144554504),(1121,11363464594522200285204),(1124,4464566983829928452137),(1125,9187383881097264046233),(1126,267426484283635823224025587732),(1134,16980090924),(1135,990910129817329812),(1138,732894659137843769623208861704),(1139,544988886930464797),(1142,89070979195029),(1143,36573400627091052526215197),(1144,116551789551637),(1145,122060287959187),(1146,11806461196058359046173),(1147,12080095261),(1150,213857293451268),(1151,8117414164280441512084),(1152,12618104424505784590406),(1154,92919269892244),(1155,129665264115498196629422112),(1156,12618104419007823659030),(1157,37783396389387154246508564),(1162,13872496543863264444457),(1164,92919269892245),(1165,9187541524128263217353),(1166,99516675203221),(1168,14295474323),(1169,108312969625746),(1170,99136086636484343517200452),(1177,7969898756287098986644),(1179,238717170945859609),(1181,13872496543860580089897),(1184,117110136406173),(1187,117112149655684),(1189,103366241132707),(1191,93090424327065744601137177),(1192,14648101971933647896601),(1197,37783285731457754636795964),(1198,99516675203196),(1200,114859316620744659197927469),(1203,107598235323386772274618404),(1205,13134568226422339960883),(1209,107598382910851810972770345),(1213,136903761756313),(1214,32946327961800136819097604),(1215,8449599696438547390597),(1216,1139539913710731452),(1224,139104060407981),(1227,11806461175717393932320),(1228,1531276106215890964),(1230,9335178527112722612397),(1232,1085496718383685796),(1233,1531270608053706772),(1234,141304224686176),(1235,141304223629408),(1240,959355791609077892),(1241,732891939054749633958316810245),(1244,1126020859833065525),(1246,207261968826416),(1247,8117540287063797285021),(1249,7220795340956863731536012347850756),(1251,13134568228071808999492),(1253,13134563722822712401961),(1255,1441184869865873449),(1257,8117540287063797440674),(1260,72846488526425624830746772),(1261,815246651317002387),(1263,4464535452037144952888),(1266,89467188625065211949391880),(1269,12102005421855090442248),(1270,2892057),(1271,1873559571420086313),(1276,3911101602428839280644),(1282,3023169),(1285,136903694819497),(1286,1153060609002873052),(1288,125905692565650),(1289,10920981438528873594905),(1291,75264340179174478960689301),(1292,92919269892229),(1294,1031434827398979717),(1296,8707894651364685750405),(1297,111225344864155832655675433),(1298,279805582334304714428468559919),(1300,886400735498763035597200875593),(1301,99517144965253),(1304,14496768148),(1305,534836342184368728903346888740),(1307,990910679707459780),(1308,4464643543924082147353),(1309,139100368904340),(1312,34155733495842074542809113),(1313,12987016787982039982112),(1316,1955557556338580234265),(1321,99136086636478846428848136),(1322,99516809420933),(1324,72846230213461798211363014),(1325,136904768659657),(1326,1711436585461702716),(1327,136903493492905),(1329,1032479775274808703494756999188),(1332,29140078370836),(1333,972865490711019541),(1336,140754200436965),(1337,940942028867007175288410570820),(1338,140754200338601),(1339,7221300422609028972433430093930532),(1346,13134635782615975370820),(1348,3911146645022921293870),(1349,983017483092640513862955843588),(1353,1711436583984922653),(1354,1711436584387829820),(1355,136904567357609),(1356,8117540287062857719961),(1357,8117549272269262586003),(1358,14020088508100792393788),(1361,136904768676053),(1368,7221300421399992323735570958688292),(1370,544997681345789993),(1376,36574359943349078782713892),(1379,118211795796121),(1382,1711436585059000380),(1383,959366238043406493),(1388,84627500849889522162540549),(1389,10330613570576129925140),(1394,12080062489),(1399,12080840761),(1401,12147007509),(1403,35893476559417857741561012497716887612),(1404,128657693253789),(1408,1062977070777917636),(1409,119697676230361337964535868),(1410,13208400238163696214089),(1412,122060220711059),(1417,136905372639433),(1418,12147990681),(1422,14020088501504527933500),(1423,387334858734755858),(1429,1031441424804323485),(1440,107599010140684363212816420),(1442,130307497607341),(1443,959366238043398301),(1450,11806479219252693016601),(1453,25691629174821564790792213),(1462,139104060407996),(1467,141303955292256),(1469,1031445275377049801),(1480,5132068668660256978251992396046493),(1483,871615572245220233130392420382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1798905 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b2436e82d10b05 0x290449b80910796 0x1aea043c149038e 0x16143808087086e) (w 0x10dc14440878006 0xc2b180870123 0x5840bb86ba810f 0x8cc36e84ed0dda)) (q (w 0x16143808287082a 0x1aea0b0c0870dce 0x1a443c885ef1426 0x13b42e681450dda) (w 0x1a44309876a83c3 0x2bcc50941e7838e 0x7a62d885ef15b6 0x8f4347832d0de1))) (q (q (w 0xfa412484190706 0x19ac35c82930cde 0x79c28781e90c5a 0x1e4435d803503fe) (w 0x5f40e382d308b6 0x5f637381e10dba 0x1b740be819f0511 0x21c0b086e703c2)) (q (w 0x242043c5850e02 0x1b5400486e70006 0xbcc5c84091810e 0xa20b0c5630b06) (w 0x3c342417d8a9a 0x173425c86870f6a 0x2892007c0090dce 0x43c335419f837e)))) (q (q (q (w 0x46c2f083d11486 0xb4c1fe819f0426 0x9342cb85b2821f 0xbb4283828d006e) (w 0x1cc43da86271202 0x197c33086630c9a 0x116c1e885bf1486 0x9dc1fe800305a6)) (q (w 0x294c2838036837f 0x16cc1a186230cda 0x1b9c169845b0b76 0x6fc1fe86d50012) (w 0x1b9c08d810f15ca 0xff40cf86d50012 0xd0c2fd403785a6 0x1274141882b006e))) (q (q (w 0x3c36e81610d92 0x24373809102fa 0x161438080870daa 0x5a2007c287082a) (w 0x61c54c40378986 0x92412786ed02c6 0x1c140078b76810f 0x2460da8932801f)) (q (w 0x43e0b181530eb1 0x50a0b0c3930109 0x1a6c302873506b6 0x1dec2ac41438d4a) (w 0x56406e415582aa 0x5a6124896a81bb 0xd1c13881bd08e5 0x8dc0a985611076))))) (q (q (q (q (w 0x1340da80e6833f 0xff42248966837b 0x78622986ea837f 0x79e0e985570b29) (w 0x155c19b81d30b29 0x1b24109882303be 0x27c302871d0dda 0x1a9434d80790146)) (q (w 0x69c0ce854501be 0x11c03581f7030a 0x239c1a88700834f 0x1bb436486fd0dd2) (w 0x1e4051809f0df2 0x14e436e819d01be 0x78429c8047034e 0x1edc3d1409f8dd6))) (q (q (w 0x23b448240a38b9a 0x246436441a78d82 0x69c001819d01be 0x2447b804702f6) (w 0x1dc1408b08833b 0x69e51881b705f2 0x11c0f4c12501cd 0x39a0fcc6f1036e)) (q (w 0x14e41c64047808e 0xa0c2518703045b 0x36c012819b093a 0x11c03186f11462) (w 0x90c13f833c8487 0x1b82121c6f103f2 0x10e412083fd03ee 0x1a6435287310c26)))) (q (q (q (w 0x287438185390a86 0xcfc13a82830946 0x940cd84430486 0x18c085819d0162) (w 0x12740238a3101b6 0x282c38140258de2 0xa0c116849d0506 0x12740238a3101b6)) (q (w 0xf9400540478de2 0x1bc40bd8025008e 0x11e37888a7004b 0x7e447380090dcd) (w 0x322058c0470d92 0x28ac36f800303ee 0xd240fc80b10d86 0x28643788047004a))) (q (q (w 0x1b9a023c17b0016 0x28424e8353013e 0x1bc40128047034e 0x1bc401283550e06) (w 0x11c141849c808f 0x96378802506a6 0x11e02681b5053d 0x2664050c62907a5)) (q (w 0xa7411c40b19346 0x11440a288808193 0x73436e40db8896 0x1c040e380db0337) (w 0x21f4073848b005a 0x36e36a8369087a 0x67605a83611461 0x4940f582290581)))))) (q (q (q (q (q (w 0x122c2a980db0d7a 0x1bf41b4843d10fa 0x5dc0cd40db8192 0x170c0c041778192) (w 0x29540f7800b00f2 0x4ac48e41a78c6e 0x1c040d786dc8257 0x4cc35e8475044a)) (q (w 0x1bc40d3812b03da 0x15442a9886b02a2 0x1bb406d86eb02ee 0x32606486fd033a) (w 0x6043bc839312b9 0xf423087f30d36 0x37a01ec7030402 0x17bc0c8802d024a))) (q (q (w 0xf4163893b0d4a 0x118410085a900f2 0x36e381824f0266 0xd6206fc12b1461) (w 0x1bc409580490a76 0x36c06f86eb06a6 0x36e06487030daa 0x1f7438682670e09)) (q (w 0x8040e080df8dba 0x4ac29d8ac08257 0x8042a586a50c26 0x1bac0da83530de2) (w 0x86c44b417788c2 0x1f7438687050d92 0x4ac0bb81450dba 0x6d42a586a50c26)))) (q (q (q (w 0x4ae23082010dd6 0x1a940a2861301bd 0x4ac10087f3007a 0x69c378403d8e06) (w 0x1c0c095803d036e 0x1dcc1d08704807b 0x2b418686c901bf 0x1a6c38e8a3100f2)) (q (w 0x4ae100824f1276 0x7a20bbc0490719 0x80455a40498092 0x4ac02486ea833b) (w 0x36c01e8703058e 0x1c12024c6d50192 0x2b43648773040e 0x152c35286131462))) (q (q (w 0x118406d803d0092 0x1b5406487030402 0x194c22a872a807b 0x1b2408d82010302) (w 0x7ac00580ad041e 0x20d2024c63703de 0x14da06dc201137a 0x1afc03b84070412)) (q (w 0x83c06d86f105f2 0x247400581c103da 0x1240b7815f0dba 0x5cc06487030daa) (w 0x2b02024c03d0dfa 0x28c40da86eb08d6 0x57c36e891d0382 0xb1c100813302de))))) (q (q (q (q (w 0x115406f889280ef 0x36e0f780790402 0x1a6c382834d0db9 0x1bac49d877306fe) (w 0x60406d86f102ee 0x2c03c80ad0d92 0xb1c03b863703de 0xf437e81730092)) (q (w 0x1b5406487030402 0x12612482b4807b 0x4bc38282c50551 0x56c37e86dd08c2) (w 0x83c05a81ef02be 0x191c37540778f22 0x118423584550dfa 0x80407040ad816a))) (q (q (w 0xaa406dc6a50c26 0x248c19340df8086 0x225c0b1810f02a6 0x8cc36486dd0382) (w 0x2b406f8705162a 0x1e440f7820f00ee 0x80401e86ed016a 0xf636a80c90e06)) (q (w 0x10c408081db0559 0xa0a03bc48901f6 0x20c2056cac702ee 0x31c1e940b5875e) (w 0xbac19a82dd0c52 0x41c2a940df84ee 0x4ae2428a5a8203 0x25f2097c1bb163d)))) (q (q (q (w 0x29dc0e981d50036 0x1bd20afc1dd1562 0x26fa0b7c56509a6 0xbc40e485370816) (w 0x5de0e48a3682e7 0x2a4c3638a5d0c65 0x18ca0d3c3a30442 0x6de2ad81af8aba)) (q (w 0xf3a0ddc0071419 0x5406c41138226 0x76a00cc2590032 0x72419040d981f6) (w 0x1ed454241cd85e2 0x12d422c869b0e2e 0x11c432b41db84ca 0x260421541e984c6))) (q (q (w 0x109c3aa41ed878a 0x1d8c1e380bb03da 0x157c3a341ed8ac6 0x1e40fb8654840f) (w 0x86e0a185468413 0x5e430c42258006 0xdd41f441798ac6 0x8a41a3422d87d6)) (q (w 0x8e61b5825c8453 0x1cd403f84eb0295 0x1fe1c9871d0f6a 0x16aa0a5c4650a85) (w 0x90e0ff811d038e 0x1b720b2c1650db9 0xfc41e415d82ba 0x88c0e7403f897a))))))) (q (q (q (q (q (q (w 0x1aec28087028447 0x1b22128c7010dce 0xd7c1ae86bb0156 0x137436e40ab81f6) (w 0x9664ce86dc84ab 0x154a12ec0fb0e11 0x8cc36e4265910e 0x69e39a81a68467)) (q (w 0x1b72133cb9707d1 0x136413742718666 0x2d1c4ed800a84f3 0x15a405f427f88e6) (w 0xc141e486408503 0x9dc1728393049e 0x50e10f81428527 0x87e2638a8b036d))) (q (q (w 0x127a02ec3b300b9 0x1b7214fc2010432 0x8ac36e42318462 0x72e0e586dc8457) (w 0x1b720b6c16d0db9 0x139c36e415b82b6 0xb1627086dc8543 0x1b7202bc0570db9)) (q (w 0x15436e4237846e 0xb1e26a86dc80ab 0x1b72168c4d70db9 0x1fdc36e405180a2) (w 0xb763f786dc85b7 0x1b72173c8490db9 0x171436e42e991fe 0xbf63a286dc85f3)))) (q (q (q (w 0x1b72180ca110db9 0x2d1c36e4307959e 0xc365a286dc8613 0x1b7218ec88f0db9) (w 0x1a5436e41a18342 0xcce40686dc865b 0x1b7219ac88b0db9 0x6c436e43378f62)) (q (w 0xcee3fc86dc8363 0x1b7219ec6d10db9 0x17c36e433f9656 0xb2e16586dc80bf) (w 0x1b72010c0210db9 0x1fb436e40238046 0xd1e1b186dc8683 0x1b721a4c9910db9))) (q (q (w 0x11cc36e434d9132 0xd5632e86dc86a7 0x1b721abc94b0db9 0x166436e407380e6) (w 0xd6e3c186dc86b3 0x1b721aec6e50db9 0x59c36e41a38346 0xd7e3cc86dc82cf)) (q (w 0x1b721b0ca9b0db9 0x67c36e402b8056 0x62e0c586dc833f 0x1b721b1ca210db9) (w 0x1dc36e43698fa6 0x5e60bc86dc80ef 0xc8213fc27f0db9 0xdae0c380bb020e))))) (q (q (q (q (w 0x7621b7c15b1245 0x5b44a341d98202 0x2ec1bac34103e2 0x56c4a343798462) (w 0x5b4005415b82da 0x10c0f583570eea 0x19bc4f688608087 0xd5e1ba832483d7)) (q (w 0xb7c421804f0c15 0xa22027c1ff038e 0xa4a021c0430336 0x120c4d0419b8a7a) (w 0xa341f087c08527 0x28cc172887302a2 0x19b4326824f04ee 0x5240df86750bc6))) (q (q (w 0xdd622b8a28837f 0x1b9a1bfc08914c5 0xd1a1c6c2190086 0x84419b434782ba) (w 0x6fc37e4337841e 0x21ac37841bf88ae 0xe7639986ec871f 0xe0c1c987c30dd9)) (q (w 0xc297857105c6 0x77438c86b10bf6 0x1bac58286f085c7 0x6421cfcb13015a) (w 0x1bb412782570072 0x1ac403a85b7073e 0x180438c87310b5a 0xc06681dd0bf6)))) (q (q (q (w 0x1304257844b0292 0x1c1405f81f300fa 0xa540f241918b0a 0x5242b886b70c0a) (w 0x2fc0f981d712f6 0x95e29385850e0a 0xe6c3768a990d91 0x64412b83830726)) (q (w 0x1c140eb897b0492 0x68400641918b0a 0x1bb4364871b0eb2 0xe6c1c381d303aa) (w 0x19cc17183830726 0x12bc26081910e42 0x1c140f9807d006e 0xff42c2897b017e))) (q (q (w 0x360a481d70896 0xe3c1ce81bf0dd5 0x3637e800d07ba 0x61400680c90dcd) (w 0x9cc0e8876e801b 0xa140cd86eb009a 0x1df419487050dda 0x123401280ed12f6)) (q (w 0x3437e86d50012 0x1f600480c8801b 0x11d403e897b0aa9 0x5c41b3400d801a) (w 0x63c021400d801a 0x15442aa829d12f6 0x2182006c00d08fe 0x18342ea85e913ca)))))) (q (q (q (q (q (w 0x7fc01a82d90382 0x1f608e80090daa 0x2b6401d8a8b0c65 0x199c2098a950966) (w 0x184438787350baa 0x2b94088860b0c1a 0x1bac10c807d0dce 0x187438282891626)) (q (w 0x29c40b8811d08fe 0x1ab203ec00d0d76 0x21841ba80791026 0x2b9412a811d0512) (w 0x1cc400686bb0086 0x63e30685d50c12 0x1b5419682770875 0x15bc0ba849b031e))) (q (q (w 0xec03a81b70ae2 0xdfc3338a950d92 0x182c30887310e6a 0x2c4c37584ff0c12) (w 0x5c408e86f1082a 0x45435d8ae514e2 0x1c1400682891546 0x1f402186e7017e)) (q (w 0x5c4088847f0c3a 0x3435d8ae514e2 0x1f402186e7017e 0x5c208ac47f0c3a) (w 0x1aec5728a710222 0x10c37380bf001a 0x5d623f861d00fa 0x16c078c0f101f9)))) (q (q (q (w 0x14c418c866900c2 0xb6c19e82cb142e 0x1b2436a813301f2 0x1c3c1bf843512a2) (w 0x2fc08a81750c16 0xd1c3738ae5028e 0x1c1403e804304aa 0x29c42aa861d02e2)) (q (w 0x3414486bb08fe 0x1b9c05f809880b7 0x1cb400480ed001e 0x2c4c37586bb003a) (w 0x16c37e800d0512 0x1c14007835e80c3 0x228402186e7086a 0x18436a81ff006a))) (q (q (w 0x182c306870f0bd2 0xa2458986eb0d76 0x18602d86fd001a 0x7fc0a483370231) (w 0x55c364800d0d76 0x10c0e082d480fb 0x474364807d0dce 0x1c14032856302ae)) (q (w 0x1bf435d803503fe 0xa2458986eb00b6 0x5c40ec4065801a 0x3b614081108133) (w 0xb6402180fd8dce 0x1aec04c81ff00ca 0x3a08ac061001a 0x74396800901fa))))) (q (q (q (q (w 0x1bf403081150daa 0x1bac35d809900b6 0x18600682891626 0x3f65818b1d036d) (w 0xa04076860b0e6a 0x1cb4004800f0dce 0x1bac35d86d5003a 0x1bf400682891626)) (q (w 0x76030809900b6 0x22e0ff808b01f9 0x15a404580bf0719 0x1b9c45080428117) (w 0x158c306807d0bd2 0xd4045870500ca 0x264030801d03fe 0x2c4c375805b0dfa))) (q (q (w 0x3600682890d76 0x1c3c39a833101f9 0x18ba00ec70f0826 0x20bc156828509b6) (w 0x98c52c80d9034a 0x16e07d81ad0902 0x34030c5470e05 0x1c0c0fe80030e52)) (q (w 0x1ed40af4065801a 0x22e00086ec80fb 0x83c10e82c50af9 0x55c36480070ac6) (w 0x19603282810e0a 0xd8204cc219132d 0xd5c1b78005054e 0xcfc118830706f2)))) (q (q (q (w 0x9ac35286130132 0x61c0ab80bb0e0a 0x3438180090daa 0x3b603286e70116) (w 0x184c07683030d91 0x3b6102826b0d4a 0x22c4d285630451 0x26207ec0650dce)) (q (w 0x1c1204cc6a50c26 0x3438180fd01da 0x19437380090daa 0x6414382aa81db) (w 0xc94193861b05e2 0xe0c1cb82490c66 0x272c21184eb0176 0x1cd4364856d0dda))) (q (q (w 0x1d3403f85b10f6a 0x9ac352869b0446 0x1c0c2308205019a 0x1fe00486d5028a) (w 0x1b5410280351141 0xabc1f540fd8012 0x9ec1e6836d0732 0x1b2407683a70de2)) (q (w 0x1bac00086ed02ae 0x17bc333802f01fa 0x1a94351864d0b62 0x147429485490d32) (w 0x272c4b984230272 0x8143ec814508c2 0x1fc38281570d92 0x1b54006870301da)))))))) (q (q (q (q (q (q (q (w 0x1f4403286e70012 0x2436a8461040a 0x3438180650dce 0x1184102854a80ff) (w 0xe9a08ac0090daa 0xbc41a283230092 0xe241e682d68093 0x6600c836d0c2a)) (q (w 0x466062807b01a5 0x14a420083cd04f5 0x643e3841f1386 0x1f1402486f10232) (w 0x1a8c32687b50cce 0x118408a86990d36 0xbc00086ed028a 0x1bac00486d5040a))) (q (q (w 0xf34326827a8033 0x185c38d8699056a 0x14ec08c89f90a92 0x14dc20888548093) (w 0x1a4c15a8249063e 0x1bc417883450e6e 0x2a400581270092 0x1bac00c80bd0ac6)) (q (w 0x12c4262814508c2 0xbc27f80010dda 0x1c140ab86c901da 0x1b54102807f0986) (w 0x1c0c03286e70012 0x1a8408a4019801a 0x1b9c00c80fd0b5a 0x66006870300ca)))) (q (q (q (w 0x6442786a30229 0x3438180650dce 0x11ac0f486ea8033 0x85c0e0889708aa) (w 0x426c86c90dda 0x2436a820502ae 0x1bf4006870301da 0x6603286e70032)) (q (w 0x9aa024c07b0269 0x1b5400c87050132 0x1c0c03286e70012 0xd143754019801a) (w 0x1fe1788861120e 0xd4365812f01ad 0x2c47983450dd6 0xb740f8813302da))) (q (q (w 0x1bc403f807900f6 0x44c1f3870b0796 0x1a9435185ef0cce 0x59c37e84610a96) (w 0x436486ed0712 0x1b5410281570466 0x3b403286e70012 0x26600c800d0e06)) (q (w 0x82c00580330d91 0x1e41a081f102da 0x9ac351820500fe 0x83c00486d50e06) (w 0xf9c1e686f10116 0x1a8c39a8667152a 0x1c1413583870d36 0x1b9c00486d50132))))) (q (q (q (q (w 0x3438180ed00ca 0xaa436a40338032 0x30c133407f8012 0x46443080d30c76) (w 0x118409c871b00f6 0x59c36486fd005e 0x81438284cb02ae 0x1a6c3da80090daa)) (q (w 0x168432c86a30cce 0x16c401982a50d02 0x3b400c807f0d4a 0x3438180650dce) (w 0x4241f4402f89fe 0x2184069863b04ce 0xfaa03dc5a10cb2 0x1bac46f83830c76))) (q (q (w 0xf52045c6f109fe 0x1f1c13e40998212 0x1d4c04e801704a6 0xd406b806d0132) (w 0x81403d80790116 0x199c2f1869b0f6a 0x18cc2e5861f0d46 0x16c401985a10cb2)) (q (w 0x13fc076807f0d4a 0x1b5423086ed005e 0x1c0c03286e70012 0x26cc4e14017801a) (w 0x31c0f881330d4e 0x1b600486d5018a 0x1b406b80350c75 0x8c405d83570492)))) (q (q (q (w 0x1d4c1f386c90706 0x1b600486d507d2 0x2436a86a70ed5 0x118400b806d07a2) (w 0x1a6c3da85ef0c26 0x199c01986ed005e 0x1fc35285b10d46 0x1b5410280ed0032)) (q (w 0x3438186e70012 0xc7200bc4ff00ca 0x2f418e406d8152 0x1e424087fa80f7) (w 0x1ec005834105fa 0x2436a820500da 0x1c0c03f86a50b62 0x6403286e7001a))) (q (q (w 0x15d41cd86c880db 0x1324036820f0462 0x1cd401780170dfa 0x1a942d880330d36) (w 0x1b9c076801900fe 0x13fc006870300ca 0x89a00bc0010dda 0x1a4c22a820f0462)) (q (w 0x2436a835500da 0x6407680650dce 0xd5a017c00d0e06 0xe0c1cd820f0bb6) (w 0x271c1898acd0492 0xbc37e8461095e 0x1ed400486d50ab6 0x6403f869b0e6a)))))) (q (q (q (q (q (w 0x1bb4006870301da 0xbe03286e70002 0x8cc162885516d9 0xbc3824033892e) (w 0x6400086ed0066 0x29ca017c0650dce 0x1bb403686fd08c2 0x15b41078525060a)) (q (w 0xfac15982af0aea 0x1c7400486d5072e 0x199c34d87350f6a 0x1b9c076807f0d46) (w 0x5c006870300ca 0xc5437d4033805e 0x2f405485810016 0xff409981f10ac6))) (q (q (w 0x1014157841b0846 0x1b437e846107d6 0xb1436486ed0732 0x1c140ab82330002) (w 0xbc00b82a30066 0x1a6c35187b50cce 0x1b54076801900fe 0x13fc03286e70012)) (q (w 0x1b2200bc00d0e06 0x5c0ab8019822e 0x45c07286ec805f 0x19600b80338002) (w 0x27aa036c0a701e1 0x7240bb82450492 0xa3c06786ce80f7 0x1bc424e845304ee)))) (q (q (q (w 0x1a8c2f186990dd6 0x2dc37380030a8e 0x159c0b9407f8406 0x1b24124826900fe) (w 0x205c005408b822e 0x22c21685350816 0x1c1400687030526 0x20dc02d8065005e)) (q (w 0x45c36480010dda 0x1fa045c483002e 0x1e40e483250492 0x5644618947137e) (w 0x1a94302808b0266 0x1b9c00182810a8e 0x1c1405b8483106e 0x1bb402d8065005e))) (q (q (w 0x3438182030002 0x1fe00b81170d92 0x1b40c981c100a1 0x6041eb800b04d2) (w 0x734378827708da 0x1c0c02d86eb08d6 0x1b613a826d001a 0x2ec4df82990dcd)) (q (w 0x1b403c831b062e 0x1bac2358249051e 0x1b6006870300b6 0x29c37382990015) (w 0x22e03c80b90176 0x80c070815d04e1 0xd8c099830a8133 0x2640058425085e))))) (q (q (q (q (w 0xc9429a82f305ea 0x17bc2f1806d0116 0x1a9435186130c0a 0x1fc36a826b006a) (w 0x42c10181170d92 0x1940178705002e 0x4376805b0dd6 0x26c202dc00d0e06)) (q (w 0xdec0d0822b06a6 0x1a6c302873512c2 0x437681fd0d4a 0xcc2a380658d92) (w 0x1b9c00181fd022e 0x42c0068703016e 0x1bf40178705002e 0x141b7406d80b6))) (q (q (w 0x4141ab815b00ae 0x1b9c14f823104fe 0x1bb436480650116 0x42c00081170066) (w 0x1a9430282050dfa 0x16c03686d504d6 0x1c0c0178705002e 0x1600b811d001a)) (q (w 0x13a00bc219039d 0xbe10c84b5028a 0xd4019c70f00f9 0x71c16f87250c16) (w 0x52422e811d0002 0x16e08480a0809f 0x145a032c1f70435 0xa2a036c13703a6)))) (q (q (q (w 0x4e45a082f7065e 0x1f623384b50a1e 0x440ea80d10135 0x30429f806f032a) (w 0xac419c40118282 0xd2a037c2eb074a 0x1fe29c844d038a 0x152c35285ef00b1)) (q (w 0x23d40a9409988c2 0x158c35280a50c26 0x1b9c00180070a8a 0x6140ab86c9007a) (w 0x27600286bb08c2 0x1c1415480170d35 0x16204ec461013a 0x7fc170860d0bd2))) (q (q (w 0x12b402440598386 0x21a4509822d0732 0x11a416982430bfe 0x16437e812b0dd6) (w 0x17542f485c70cce 0xb84306860f0c22 0x1c0402181c3042e 0x3341448703001a)) (q (w 0x47400486d503fe 0x16611a81ec8093 0x12f416c8a050bfd 0x1bac23480590e0a) (w 0x3438081c30256 0x28602180090daa 0x1bf40178a3b0e09 0x12436480bb0142))))))) (q (q (q (q (q (q (w 0x10c00486d50512 0x334381800d0e02 0x1264438100805f 0x1c1400b821913dd) (w 0x33414481ff0092 0x1b5422e8043005e 0x1c0c00687010012 0xbd412581ee802f)) (q (w 0x1d92024c0bb06d6 0x1bac23480350eb6 0x7fc00687010386 0x10c10b80090daa) (w 0xa2409580490d92 0x33401780170dfa 0x32435d40178e06 0x5e0048703002e))) (q (q (w 0x274a017c0090079 0xb4415682f30622 0x54c047858106d2 0x8cc0c5829b01f6) (w 0xbc35d80050a82 0x1f40ca4035802e 0xd6c005813300d6 0x2d5436483091282)) (q (w 0x184c2f787b50b8e 0xaa4352869b0d42 0x80423080350e0a 0x2436a81c705fe) (w 0xbc35d80050e02 0x143808099002e 0x5c100802f0d76 0x1aea01ac0090daa)))) (q (q (q (w 0x1bb40008043807a 0xd600486fd006a 0x2d5409989410d91 0x438086ed069e) (w 0x184c01a86eb000a 0x2436a82a90d4a 0x2402180170e0a 0x2ec00c825e8087)) (q (w 0x8cc2d881f100f2 0x152c09981450d4a 0x438086ed069e 0x80401786bb000a) (w 0x2436a86fd08c2 0x10c01a86eb002e 0x1b2408b87388033 0x4376816700b2))) (q (q (w 0x1438084670032 0x5c00486d50d76 0x36c19f402f805e 0x6435d80010dda) (w 0x1b5401787050552 0xe4436480170012 0x145aa87008033 0x184c00c803d0d76)) (q (w 0xbc38282a90d4a 0x2600486d5002e 0x181436386cd0481 0x88415486a50c26) (w 0x273c00486e703f6 0xaa4352861303f6 0x5e00486e70442 0x151200cc8ef0dd9))))) (q (q (q (q (w 0x672017c4670e4e 0xd600486e70426 0x1d3c12483730dd9 0x1bf437584d90c8a) (w 0x1154230846b01ee 0x24373800703f6 0x10e236812c807b 0xf4400a859f0d9d)) (q (w 0xb3c1f18291051a 0x1bc413b89010c66 0x1b40218283158e 0x102427986eb061e) (w 0x23bc3768855092e 0x1435d81850006 0x199c2f186990c9a 0x6ec1c1803d0d46))) (q (q (w 0x158c2be820f0d8e 0x1b9c0fd84d9000e 0xaa435286050012 0x5c38280350e02) (w 0x540a98018802b 0x13642be8383041e 0x1c2b181fb0376 0xd438080090dce)) (q (w 0x23c200ac0170e0a 0x83c46e81e5013a 0x2437381fb0292 0x1c1415486a50c0a) (w 0x2740c54019802e 0x52400c88230dda 0x1a9430280150dfa 0xd438080070552)))) (q (q (q (w 0x1b9c0fd80170e0a 0x1cec17d40078012 0x84c0078b7702be 0x1c0422e85690316) (w 0x243738149001a 0x3c01c401585fe 0x17bc2d9873311ca 0x74c33b88fd0d76)) (q (w 0x16d404080930112 0x70c10e85b90ea2 0x1c0422e8569002a 0x5600486e7001a) (w 0x34380845d0319 0x5e00486e70dfa 0x5c0c582fb16ed 0x180438c85ad0c1a))) (q (q (w 0x1c0400486e7002a 0x7cc37e8569001a 0x1b9a00ac0090dce 0x4fa00bc00903e6) (w 0x1fa200cc7030012 0x2ddc10981c70236 0x1bb404b80170032 0x1b9c37e8149002a)) (q (w 0x1c0c00687010012 0x3fc30540158ad2 0x84c0f982fb072a 0x1c0c006870116ee) (w 0x1b9c37680970ad2 0x46c42040178012 0x81c156823b0033 0x5c164857f0f96)))))) (q (q (q (q (q (w 0x2437386ed012e 0x215201ac0150ac6 0xe62b1857f040e 0x215436b866f0dd5) (w 0x1844333811b0706 0x1b9c006870105f6 0x292435d403d8012 0x46c01e843704b2)) (q (w 0x158c01a803916ee 0x1b9c0018569002a 0x69a00ac7030012 0xe0201ac2210e1e) (w 0xd60f980350c16 0x884381800d0e02 0x2437380150e0a 0x2401a86e6802b))) (q (q (w 0x83c381800d0e02 0x246a01ac007002a 0x304021c6eb0542 0x1b9c0f9808910d2) (w 0x6c11c40498012 0xb4c2ff828d0932 0x1bc451182770866 0x18f414e80ad0dd6)) (q (w 0x189c2e380490d76 0x1834307870f0baa 0xbec1cc83890c16 0x61400182ff04ca) (w 0x71c00486e703e6 0x10541c1800d0e02 0x12400b85528093 0x5e3818015041e)))) (q (q (q (w 0x1aec1508141126d 0x5c0be897b0af6 0x71c00486e70ac6 0xe0c381800d0e02) (w 0xbec019860a802f 0x154c0078b77072a 0x52449b86bb12f6 0x83c00b86fd08ba)) (q (w 0x1b9c0f98705002a 0x3438081c70012 0x25c0af40178e06 0x182c3f4870f0f6a) (w 0x3c5bb82fb0236 0x24dc35d897b0aa6 0x1b9c0f9845d0292 0x3438081c70012))) (q (q (w 0x1bac08d85aa8067 0x7cc2a9829d16ee 0x1c040e380090dce 0xcc37e8017001a) (w 0x1263818015041e 0x6401e81eb0085 0xa24044811704ca 0x3438080490d76)) (q (w 0x2437381f30e0a 0x83c01986fd002e 0x1baa00cc703002a 0x45c08380ab0b56) (w 0x644bd86bb0512 0x1b9c0f981c7002e 0x3438080f50012 0xd400a820f0e06))))) (q (q (q (q (w 0x8441c24007800e 0x25ec21b8552802b 0x5435289150e06 0x55c38081f30006) (w 0x1c36480090dce 0x15bc29381e2802b 0x7cc25e823f0d6e 0x1b9c38281c10422)) (q (w 0x276437540178012 0x15bc00884a708d6 0x258429381d30dfa 0x1cd4376853f0116) (w 0x50c30986050bde 0x1c0c15486a50d36 0x1c1400b8701001a 0x1b2410881c1002a))) (q (q (w 0x2437381f3000e 0x1b9c0b083508023 0x1c0400687030012 0x2c02a81b0802b) (w 0x1bb411581a11242 0x1b9c05f81f3002a 0x1c040ab87050012 0x100c04d40178d92)) (q (w 0x6c0e981d50982 0x2b340f281dd083a 0x52446484611562 0x1ed439a80170dfa) (w 0xaa4352869b0c0a 0x55c3818705017e 0x7cc3648701001a 0x5e06680090dce)))) (q (q (q (w 0x1c0a00cc97b01d1 0x2c00f80191582 0x14419a82ad05ce 0x23b402e811f00a6) (w 0x52410a82370342 0x7cc364800308ba 0x5c0e380090dce 0x5a00dc0070022)) (q (w 0x1b9c00181f3005e 0xcec02f40178012 0x2437380bf0ac6 0x1f2c09e8178803f) (w 0x5c381402f846e 0x60a00bc6c9003e 0x18f436481850342 0x1bf400b800912f6))) (q (q (w 0x4600380110036 0x8dc2b183c504b1 0x146451c8702802f 0x90c20482c70dd6) (w 0xc1c18af9030e 0x7c002870103e6 0x2437380010dda 0x297425d80748037)) (q (w 0x182c3878735086a 0xce0e381f30f9a 0xd6123810b06f5 0x7c38c860d0701) (w 0x2437380050e02 0x1c040e38034807b 0x22c00d801f000a 0x1bb400486e703e6))))))))) (q (q (q (q (q (q (q (w 0xc040d140358002 0xbd44a38269061a 0xddc1908327057e 0x1da41548703020e) (w 0x7cc04580350c1a 0x5c38280330036 0x1c0400f80010dda 0x5e00486e7000a)) (q (w 0x5a00dc03d0d91 0x5e364801b0456 0x22c02e856301d5 0x8dc00486e703e6) (w 0x1c0c3b588868037 0x1c3c306869b122a 0x854199801b0e32 0x1b2400180170dfa))) (q (q (w 0x1bb400486e703e6 0x1438081c70002 0x1c0c4438800802f 0x85404c804f078a) (w 0x437681f30d92 0x5c10880050e02 0x1b9c00380110d76 0x1e4534401b8012)) (q (w 0x8bc27282ad0e46 0x1bb42b1816f0dea 0x2437386bb0002 0x15d415e83a4803f) (w 0x156c2f986b10352 0xfc30087190aba 0x1ada01ac4bd107a 0xd4293856f0db2)))) (q (q (q (w 0x7c38284bd0066 0x504108801b0dfa 0x438081c7002e 0x7cc00886bb000a) (w 0x2437380070d92 0x149441381de800f 0x6ac11e40118a5a 0x1bc420d875f0492)) (q (w 0x1aac35883430ce2 0x2437382810ade 0x41c2aa84430202 0x8f4378401787fa) (w 0x924126838301be 0x1c7c358841b0aea 0x17ec30087190c9a 0x5c293855b03be))) (q (q (w 0x1b9c14080030022 0x41c2aa84430012 0x664011401187fa 0xbd40bd800b032e) (w 0x1e40448af70d92 0x1a141fe8037001a 0xa04459820d0266 0x1bf400486e715ca)) (q (w 0x1b542aa8443152e 0x1c141448107000e 0x22cc37e8011019a 0x155454b86eb0506) (w 0xa240838a5f0d0a 0x2438280cd15ca 0x62008c0070daa 0x24200bc0410166))))) (q (q (q (q (w 0x297c02688cb004e 0x2a00cc1510922 0x2334376867f002e 0x5ec09280190dd6) (w 0x7e419482850012 0xff40068701088a 0x1b541be86fd093a 0x3438084b5000e)) (q (w 0x1c36a837d0dfa 0x6609280e2802f 0x1aec0a8801700f2 0x22ea008c7050022) (w 0x7e419481b50ef6 0x1e40da8018802f 0x660b180188037 0x242454e838b00b5))) (q (q (w 0x643768873002a 0xa0424e82770106 0x1cd434c864d00f2 0x6c37585470d36) (w 0x1b540fb870503f2 0xc0088703000e 0x1bb200ac0090dce 0x76c1c18187010a)) (q (w 0x1b24090808706f6 0x5437e80ef12c2 0x1a9434d86050e6a 0x1e400d86eb0a8e) (w 0x7dc38282810006 0x2437380110e06 0x12740f088ae802b 0x15cc34c852b0e62)))) (q (q (q (w 0x1c1400186eb0a8e 0x1c36a81f703f2 0x2437380110e06 0x1b5400b8015802a) (w 0x484073401b800e 0x6c37e80ef0d92 0x1b5400a81b5009a 0x243738705000e)) (q (w 0x1d8200ac0110e06 0x6e00486e703fa 0x97429a80dd128d 0x43768187106e) (w 0xa1c00d86fd0912 0x5435d80050e02 0x1b5438280110e06 0x71449b401f800e))) (q (q (w 0x1da011c13302ca 0x1bb401185eb00fe 0x2437381fd0002 0x1aec143801b0dfa) (w 0x1c1436a801f0d92 0x1438080110e06 0x6e00380150d76 0x43406a80df0195)) (q (w 0x2b6401884a700e6 0x173c32d856f029a 0x79431985270a5a 0x2a4c1d188451216) (w 0x193437586d50112 0x181420985b10d32 0x1a6c39a8a5d0d4a 0x1c0c0fe801b0a8e)))))) (q (q (q (q (q (w 0x1b9c14080030022 0x1438087050012 0x7e00380150d76 0x2b64018810b00f5) (w 0x37c2ca86f10b1a 0x74c2b782bb097a 0x211448585270a5a 0x16c434c864d08ca)) (q (w 0x181420986a30bc6 0x1a6c39a8a5d0d4a 0xc38181fd0a8e 0x1c1400486e70502) (w 0x8e0c380050e02 0x15d410f812306f5 0x1bc413b806f0ae2 0xc03c808d039a))) (q (q (w 0x2437382810826 0x9e364818705fe 0x1194013802303c9 0x181434c864d0dd6) (w 0x297435185e30d4a 0x6c2a3869b0e6a 0xc008870303fa 0x1c1400486e70502)) (q (w 0x5435d80050e02 0x7c3648415000e 0x7e00386d5093a 0x8944a781e7107d) (w 0x1c20a801f0dda 0x1814209869b0e3a 0x7f400185470d4a 0x5435d80110e06)))) (q (q (q (w 0x2437387050502 0x19c12681ae803f 0x1bf412d81db0b92 0x1cd42098a5d003e) (w 0x151c352869b0c0a 0x7f4380801b0dd6 0x1c0c00a86bb000a 0xc38282810022)) (q (w 0x1882008c0090dce 0x157c1564015833e 0x41200ac01501d6 0x5402b834d00c6) (w 0x53c11b81530266 0x5637e80090dce 0x2e405381a10015 0x24373814f002a))) (q (q (w 0x1c437340158dfa 0x5a4104401b8012 0x3ac25382bf016a 0x5407d808f06b2) (w 0x1b2419580010dda 0x98434d87b50036 0x14380801108b2 0x2437386fd029e)) (q (w 0x4444381d88037 0x7c00d8702803f 0x72c02880688037 0x5402581230366) (w 0x410986ed0d92 0x24373814f0036 0x1c37e80110daa 0x48c0288806802b))))) (q (q (q (q (w 0x1bb4364856301d6 0x4400082130de6 0x98434d87b508b2 0x2437380050e02) (w 0x129c0a983488037 0x20fc53b81290dda 0x98434d87b50036 0x24373801108b2)) (q (w 0x200200dc0050e02 0x269a011c6c90656 0x1bb404b802305de 0x1b9c00882110032) (w 0x1aec1de80790012 0x24373814f0036 0xdea00cc01f0e06 0x1e404b86c90656))) (q (q (w 0x1baa013c0090dce 0x1c74013886f037a 0x7e409285470d36 0x1b9c00180010d76) (w 0x1b5400f87030012 0x9e00c8011000e 0x5ec0b1810f0f0d 0xab417980070daa)) (q (w 0x54c1b4834905a2 0xc6008856311ba 0x7c38180150035 0xc437640158dfa) (w 0x5435d8019004e 0x221c1b340158dfa 0x4400180610033 0x1c0a00dc0090dce)))) (q (q (q (w 0x143808261003e 0x1c3c34d801b0d76 0x1bf400486e7002a 0x540048aee802b) (w 0x640fb87028037 0x2437380150036 0x4ec28b40158022 0xcac0e981791372)) (q (w 0x2c404b8b5b0d92 0x4c48482ed0212 0x158c20a800304ee 0x193422680cd0022) (w 0x1a6c38e86990e62 0x2437381f702fe 0x541be870305ca 0x4e00386d503f2))) (q (q (w 0x5400980170dd5 0xd92009c0070daa 0xa841d68371059a 0x58c13789b9094e) (w 0x113400986ed02a6 0x442b184150006 0x541be870303ee 0x2437380070daa)) (q (w 0x1bb40f087be802f 0x120c02386c90706 0x1c040ab81bb04f2 0xdf438181f7002e) (w 0x127414280090dce 0xca400a80110ac6 0x5e00386d503f2 0x58c087897f1171))))))) (q (q (q (q (q (q (w 0x269c00986ed02a6 0x1c36a849d002e 0x5e2009c011002a 0x2437381f50e0e) (w 0x1c436440178d76 0x152c3528613002e 0x1b9c44381f50e06 0x1c0400880150012)) (q (w 0x5e00986bb000a 0xa841b881170045 0x1bb40a9826f1372 0x158c20a80030002) (w 0x1c0c00486e703fa 0x1bac227801714ea 0x1c0400a80110daa 0x1c00986bb000a))) (q (q (w 0xab41618b00802f 0x3ec12e8285052e 0x1bfc5bd826301b2 0x122400086ed02a6) (w 0x4400386d5002e 0x127400986bb002a 0x40a008c0070daa 0xae45444013800e)) (q (w 0x249417685ff0372 0xbc38081c505a6 0x1cc42f185c702ae 0x1a6435186a10d92) (w 0x216422988e713be 0x1b9c001854103ee 0x9413b80110012 0x1c36a80010d76)))) (q (q (q (w 0x5e2438028802b 0x2437380150e06 0x5637680070daa 0x184c01c820f01e5) (w 0xc22985430d4a 0x15ea00cc0090dce 0x20ec42a82ad09ca 0x5ac059826d0c4a)) (q (w 0x1aec04f817b0016 0x1b9c2a0813d0032 0x4400386d50012 0x1bac2b18013002a) (w 0x2437380170e06 0x62a009c0070daa 0x4f42e6801591ba 0x1f3c35085c70a82))) (q (q (w 0x1bf4375801103ee 0x5e00980090dce 0x7dc00881570b1d 0x29aa00cc0090dce) (w 0xca4437811f056e 0x230435d802d004a 0x21dc12780010d92 0x6438080170dda)) (q (w 0x1a8c309871d0bc6 0x7dc3e786a50d36 0x2437380070daa 0x1bac22f80110a82) (w 0x5200bc0130dfa 0x4c37e8569001e 0x6600b87030dd6 0x1c0400880a30dcd))))) (q (q (q (q (w 0x3c36a863f001a 0x1c00480170e06 0x1bac00986fd0ad2 0x6c00c82888037) (w 0x25ec35d4019819a 0x1c0c00785530032 0x1bac00986fd002e 0x4c2007c5690012)) (q (w 0x8dc2bf857d05a2 0x55c38084590de6 0x163c00486e703ee 0x1814309813d0ac6) (w 0x151c34d87b50d4a 0x1c0c008800303ee 0x1c36a800f008a 0x4c2009c0090dce))) (q (q (w 0x1b24400822f040e 0x1bf40aa86ed11ce 0x11409e87030026 0x1c36a80090dce) (w 0x52009c00f0022 0x243738251027a 0x1aec00086ed000a 0x1b5400086ed14be)) (q (w 0x4c35d800f0022 0x2b940884005800e 0x1b9c14087190c1a 0x4400287050012) (w 0xb043998702801f 0x1b9c00184ff0296 0x4e00280110012 0x1c0c00ac1f70a8d)))) (q (q (q (w 0x1aec0098701001a 0x243738003001e 0x52007c70f0d36 0x297c38140138006) (w 0x3c37580158026 0x1c36a870f0d36 0x622007c0090dce 0x1438280110502)) (q (w 0x5e00486e703ee 0x2584057802b1171 0x1a6c07787350d92 0x55400a879d0dfa) (w 0x7dc0028705009a 0x5c35d80090dce 0x5600386d5001e 0xba43a083190041))) (q (q (w 0x8ac005811f00a2 0x7dc4b0817b1242 0x1b54009869b0e6a 0x1b9c0028705000e) (w 0x5c35d80af0012 0xd7445c400b801e 0x120c0bd80f88033 0x6200dc0070daa)) (q (w 0x27c00d870100fe 0x7dc00586fd093a 0x1b5400b86bb002a 0x1b9c0028705000e) (w 0x1a94309858f0012 0x2437381f70026 0xec319400b8022 0x19ec330895b05da)))))) (q (q (q (w 0x104c00e82770662 0x1bf43788ae5023a 0x12743c784430d76 0x1544375873314ea) (w 0x3452f87010582 0xc007800b0e06 0x1b9c14080070daa 0x1438280110012)) (q (w 0x154404a86fc8017 0x25ec38082c1152e 0x1c140088009001a 0x1bb400086bb000a) (w 0x600386d50016 0x1bf40b281cb05f1 0x19425384b50d92 0x7dc34e88e7010a))) (q (w 0x1bb41c980010e06 0x1438282810016 0xc00386d50022 0x90dce) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h63 h64 h75 h89 h91 h92 h93 h122 h123
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u95 := (R (R (R u91 (R (R Z1390 u75 75) u89 89) 91) u92 92) u123 123)
  have u83 := (R (R (R u91 (R (R Z1391 u75 75) u89 89) 91) u92 92) u123 123)
  have u29 := (R u93 Z1447 93)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u95 (R u93 (R u91 Z1580 91) 93) 95)
  have u87 := (R u95 (R u93 (R u91 Z1590 91) 93) 95)
  have u79 := (R u95 (R u93 (R u91 Z1591 91) 93) 95)
  have u127 := (R u95 (R u93 (R u91 Z1592 91) 93) 95)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3937 u63 63) u127 127)
  have u67 := (R (R Z3938 u63 63) u127 127)
  have u32 := (R (R (R Z4078 u63 63) u96 96) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u39 := (R (R Z4130 u63 63) u127 127)
  have u103 := (R (R Z4131 u63 63) u127 127)
  have u72 := (R (R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87) u103 103)
  have u8 := (R u72 Z334 72)
  have u19 := (R u83 Z917 83)
  have good : Claims4 f s1798905 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u32 Z1412 32),(R u57 Z2497 57),Z3568⟩,⟨Z446,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2685,Z3816⟩,⟨Z702,Z2126,Z2862,(R (R Z4164 u63 63) u127 127)⟩,⟨(R u91 (R u83 Z958 83) 91),Z2325,(R Z3209 u122 122),(R u91 (R u83 Z958 83) 91)⟩⟩,⟨⟨(R u65 Z65 65),Z1519,(R Z2566 u58 58),Z3651⟩,⟨Z469,Z1870,(R u101 Z2729 101),Z3862⟩,⟨Z797,(R Z2166 u122 122),(R u57 Z2922 57),Z797⟩,⟨(R u93 Z1054 93),Z2348,Z3324,(R u93 Z1054 93)⟩⟩,⟨⟨Z181,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z2641 u123 123),Z3707⟩,⟨Z491,(R u101 Z1933 101),Z2770,Z3962⟩,⟨Z875,(R (R Z2222 u75 75) u123 123),Z3052,Z875⟩,⟨(R u32 Z1193 32),Z2372,Z3386,(R u32 Z1193 32)⟩⟩,⟨⟨(R u72 (R u71 Z365 71) 72),Z1750,Z2662,Z3759⟩,⟨(R Z594 u75 75),(R u72 Z2056 72),Z2794,Z4028⟩,⟨Z901,Z2265,(R u121 Z3137 121),Z901⟩,⟨(R Z1312 u58 58),Z2437,Z3458,(R Z1312 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u93 Z1483 93),(R u121 Z2519 121),Z3614⟩,⟨Z452,Z1822,Z2689,Z3828⟩,⟨(R u7 Z723 7),(R (R Z2141 u44 44) u58 58),(R Z2880 u64 64),(R u7 Z723 7)⟩,⟨Z989,Z2333,Z3304,Z989⟩⟩,⟨⟨(R u65 Z71 65),(R u93 Z1533 93),(R Z2588 u122 122),Z3656⟩,⟨Z476,(R u101 Z1892 101),Z2754,Z3868⟩,⟨(R Z833 u19 19),Z2170,(R u57 Z2926 57),(R Z833 u19 19)⟩,⟨Z1102,Z2356,Z3331,Z1102⟩⟩,⟨⟨(R u72 Z185 72),Z1712,Z2650,Z3713⟩,⟨(R (R Z514 u3 3) u27 27),(R u101 Z1939 101),Z2776,(R (R Z3979 u63 63) u127 127)⟩,⟨Z879,Z2253,(R (R Z3076 u44 44) u58 58),Z879⟩,⟨(R Z1205 u8 8),Z2379,Z3412,(R Z1205 u8 8)⟩⟩,⟨⟨(R u72 Z386 72),Z1755,Z2666,Z3763⟩,⟨(R Z598 u92 92),(R u57 Z2074 57),Z2798,Z4109⟩,⟨Z905,Z2269,Z3158,Z905⟩,⟨(R (R Z1335 u89 89) u92 92),(R (R Z2460 u44 44) u64 64),Z3510,(R (R Z1335 u89 89) u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 Z1511 32),(R u121 Z2532 121),Z3618⟩,⟨Z456,(R Z1843 u44 44),Z2693,Z3832⟩,⟨(R u32 Z764 32),Z2145,Z2887,(R u32 Z764 32)⟩,⟨(R Z994 u19 19),Z2340,(R (R Z3314 u96 96) u127 127),(R Z994 u19 19)⟩⟩,⟨⟨Z156,Z1543,(R Z2593 u122 122),Z3663⟩,⟨Z480,(R u37 Z1907 37),Z2760,Z3876⟩,⟨(R u83 (R u65 Z853 65) 83),(R Z2191 u44 44),(R u121 Z2939 121),(R u83 (R u65 Z853 65) 83)⟩,⟨Z1128,Z2362,Z3339,Z1128⟩⟩,⟨⟨(R u72 Z287 72),Z1727,Z2654,Z3719⟩,⟨Z557,Z2025,Z2783,Z3994⟩,⟨Z884,Z2257,(R (R (R Z3100 u92 92) u122 122) u123 123),Z884⟩,⟨(R u72 Z1227 72),Z2389,Z3427,(R u72 Z1227 72)⟩⟩,⟨⟨(R u1 Z401 1),(R Z1761 u97 97),Z2676,Z3778⟩,⟨Z632,(R u121 Z2093 121),Z2807,(R (R Z4146 u63 63) u127 127)⟩,⟨Z909,Z2275,(R (R Z3181 u58 58) u64 64),Z909⟩,⟨(R (R Z1339 u89 89) u122 122),Z2477,Z3524,(R (R Z1339 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u32 Z1515 32),Z2560,Z3633⟩,⟨Z460,Z1866,(R u37 Z2703 37),Z3858⟩,⟨Z771,Z2154,Z2911,Z771⟩,⟨(R u83 Z1006 83),Z2344,Z3319,(R u83 Z1006 83)⟩⟩,⟨⟨(R (R Z163 u3 3) u8 8),(R u32 Z1617 32),(R Z2618 u19 19),Z3670⟩,⟨Z484,(R u37 Z1911 37),Z2766,Z3881⟩,⟨Z868,(R Z2217 u123 123),(R u57 Z3001 57),Z868⟩,⟨Z1186,Z2368,Z3373,Z1186⟩⟩,⟨⟨(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u39 39),(R Z1734 u33 33),Z2658,Z3754⟩,⟨(R Z572 u44 44),Z2049,Z2790,Z4011⟩,⟨Z894,Z2261,Z3105,Z894⟩,⟨Z1300,(R (R (R Z2432 u79 79) u103 103) u127 127),Z3437,Z1300⟩⟩,⟨⟨Z440,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2681,Z3784⟩,⟨Z678,(R u121 Z2106 121),(R (R (R Z2856 u87 87) u103 103) u127 127),Z4153⟩,⟨Z914,(R u101 Z2313 101),Z3200,Z914⟩,⟨Z1408,Z2487,Z3547,Z1408⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u32 Z1413 32),(R u57 Z2499 57),Z3569⟩,⟨Z447,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2686,Z3823⟩,⟨Z703,Z2135,Z2863,(R (R Z4166 u63 63) u127 127)⟩,⟨(R (R u83 (R Z966 u67 67) 83) u87 87),Z2329,(R Z3210 u122 122),(R (R u83 (R Z966 u67 67) 83) u87 87)⟩⟩,⟨⟨(R u65 Z68 65),Z1520,(R Z2567 u58 58),Z3652⟩,⟨Z470,(R u37 Z1875 37),(R u101 Z2740 101),Z3863⟩,⟨(R u72 Z799 72),(R Z2167 u122 122),(R u57 Z2923 57),(R u72 Z799 72)⟩,⟨Z1056,Z2349,Z3325,Z1056⟩⟩,⟨⟨Z182,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2647,Z3708⟩,⟨Z494,(R u101 Z1934 101),Z2771,Z3971⟩,⟨Z876,Z2250,(R (R (R Z3073 u44 44) u58 58) u64 64),Z876⟩,⟨Z1195,Z2373,Z3388,Z1195⟩⟩,⟨⟨(R u72 (R u71 Z368 71) 72),Z1752,Z2663,Z3760⟩,⟨(R (R Z595 u75 75) u92 92),Z2064,Z2795,Z4029⟩,⟨Z902,Z2266,(R u121 (R u93 Z3138 93) 121),Z902⟩,⟨(R Z1313 u58 58),(R (R Z2456 u44 44) u64 64),Z3483,(R Z1313 u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u95 (R u93 Z1487 93) 95),(R u121 Z2523 121),Z3615⟩,⟨Z453,Z1831,Z2690,Z3829⟩,⟨Z758,(R Z2142 u58 58),(R Z2881 u64 64),Z758⟩,⟨(R Z991 u19 19),Z2335,Z3307,(R Z991 u19 19)⟩⟩,⟨⟨Z87,(R u93 Z1534 93),(R Z2589 u122 122),Z3658⟩,⟨Z477,(R u101 Z1901 101),Z2755,Z3873⟩,⟨(R u83 (R u65 Z840 65) 83),Z2187,(R u57 Z2927 57),(R u83 (R u65 Z840 65) 83)⟩,⟨Z1123,Z2358,Z3333,Z1123⟩⟩,⟨⟨(R u72 Z186 72),Z1723,Z2651,Z3715⟩,⟨(R (R Z519 u3 3) u27 27),Z1957,Z2777,Z3980⟩,⟨Z880,Z2254,(R (R (R Z3078 u44 44) u58 58) u64 64),Z880⟩,⟨(R u72 Z1220 72),Z2382,Z3415,(R u72 Z1220 72)⟩⟩,⟨⟨Z387,Z1756,Z2667,Z3764⟩,⟨Z612,(R u57 Z2076 57),Z2799,(R (R Z4113 u63 63) u127 127)⟩,⟨Z906,Z2270,Z3166,Z906⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R Z2461 u44 44) u64 64),Z3512,(R (R (R Z1336 u89 89) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 Z1512 32),(R Z2537 u97 97),Z3619⟩,⟨Z457,(R Z1844 u44 44),Z2695,Z3833⟩,⟨Z765,Z2148,Z2906,Z765⟩,⟨(R Z995 u19 19),Z2341,(R (R Z3315 u96 96) u127 127),(R Z995 u19 19)⟩⟩,⟨⟨Z157,Z1544,Z2594,Z3665⟩,⟨Z481,(R u37 Z1908 37),Z2762,Z3877⟩,⟨Z864,(R Z2193 u44 44),(R u121 Z2940 121),Z864⟩,⟨(R u7 Z1139 7),Z2365,Z3351,(R u7 Z1139 7)⟩⟩,⟨⟨(R u72 Z288 72),Z1728,Z2655,Z3743⟩,⟨(R Z569 u44 44),Z2028,Z2784,Z3995⟩,⟨Z887,Z2258,(R (R (R Z3101 u92 92) u122 122) u123 123),Z887⟩,⟨(R u57 Z1244 57),(R (R Z2406 u39 39) u63 63),Z3433,(R u57 Z1244 57)⟩⟩,⟨⟨Z410,(R Z1763 u97 97),Z2677,Z3780⟩,⟨(R u93 Z635 93),(R u121 Z2096 121),Z2810,Z4147⟩,⟨Z910,Z2276,(R Z3183 u58 58),Z910⟩,⟨(R u32 Z1405 32),Z2480,Z3531,(R u32 Z1405 32)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u32 Z1516 32),(R Z2562 u58 58),Z3635⟩,⟨Z462,Z1867,(R u37 Z2706 37),Z3859⟩,⟨(R u32 Z774 32),Z2158,(R u57 Z2919 57),(R u32 Z774 32)⟩,⟨(R Z1022 u92 92),Z2345,Z3321,(R Z1022 u92 92)⟩⟩,⟨⟨(R (R Z164 u3 3) u8 8),(R u32 Z1623 32),(R Z2620 u19 19),Z3689⟩,⟨Z485,(R u37 Z1913 37),Z2767,(R (R Z3959 u63 63) u127 127)⟩,⟨Z869,(R (R Z2219 u75 75) u123 123),(R u57 Z3002 57),Z869⟩,⟨(R u32 Z1187 32),Z2369,Z3382,(R u32 Z1187 32)⟩⟩,⟨⟨(R u72 (R u71 Z361 71) 72),(R Z1735 u33 33),Z2659,Z3756⟩,⟨Z583,(R u72 Z2053 72),Z2791,Z4013⟩,⟨Z895,Z2262,(R u57 Z3110 57),Z895⟩,⟨Z1305,(R (R (R Z2433 u79 79) u103 103) u127 127),Z3439,Z1305⟩⟩,⟨⟨Z441,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2682,Z3786⟩,⟨Z699,(R u121 Z2109 121),(R (R (R Z2857 u87 87) u103 103) u127 127),Z4154⟩,⟨(R u91 (R u83 Z945 83) 91),(R u101 Z2316 101),(R Z3205 u122 122),(R u91 (R u83 Z945 83) 91)⟩,⟨Z1409,Z2488,Z3563,Z1409⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1414,(R u57 Z2503 57),Z3570⟩,⟨Z450,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2687,Z3826⟩,⟨Z704,(R (R Z2138 u44 44) u58 58),Z2869,(R (R Z4167 u63 63) u127 127)⟩,⟨Z970,Z2330,Z3301,Z970⟩⟩,⟨⟨(R u65 Z69 65),(R u93 Z1531 93),Z2583,Z3653⟩,⟨Z472,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2748,Z3864⟩,⟨(R u72 Z802 72),(R Z2168 u122 122),(R u57 Z2924 57),(R u72 Z802 72)⟩,⟨(R u93 Z1058 93),Z2351,Z3327,(R u93 Z1058 93)⟩⟩,⟨⟨Z183,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2648,Z3710⟩,⟨Z497,(R u101 Z1936 101),Z2772,Z3974⟩,⟨Z877,Z2251,(R (R Z3074 u58 58) u64 64),Z877⟩,⟨(R u32 Z1197 32),Z2374,Z3390,(R u32 Z1197 32)⟩⟩,⟨⟨(R u72 (R u71 Z369 71) 72),Z1753,Z2664,Z3761⟩,⟨(R (R Z596 u75 75) u92 92),(R u57 Z2067 57),Z2796,Z4030⟩,⟨Z903,Z2267,(R u121 (R u93 Z3149 93) 121),Z903⟩,⟨(R Z1314 u58 58),(R Z2457 u44 44),Z3488,(R Z1314 u58 58)⟩⟩⟩,⟨⟨⟨Z35,(R u93 (R Z1498 u89 89) 93),(R u121 Z2525 121),Z3616⟩,⟨Z454,(R Z1839 u44 44),Z2691,Z3830⟩,⟨Z759,(R (R Z2143 u44 44) u58 58),(R Z2884 u64 64),Z759⟩,⟨(R Z992 u19 19),Z2336,(R (R Z3312 u96 96) u127 127),(R Z992 u19 19)⟩⟩,⟨⟨Z141,(R u93 Z1535 93),(R Z2591 u122 122),Z3660⟩,⟨Z478,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2757,Z3874⟩,⟨(R u65 Z843 65),Z2188,(R u57 Z2928 57),(R u65 Z843 65)⟩,⟨Z1126,Z2359,Z3335,Z1126⟩⟩,⟨⟨Z187,Z1724,Z2652,Z3716⟩,⟨Z546,Z2011,Z2780,Z3981⟩,⟨Z881,Z2255,Z3095,Z881⟩,⟨Z1221,Z2383,Z3424,Z1221⟩⟩,⟨⟨(R u1 Z389 1),Z1758,Z2674,Z3775⟩,⟨(R (R Z625 u5 5) u29 29),(R u57 Z2080 57),Z2800,(R (R Z4139 u63 63) u127 127)⟩,⟨Z907,Z2271,(R (R Z3179 u58 58) u64 64),Z907⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z2464,Z3514,(R (R (R Z1337 u89 89) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 Z1513 32),Z2541,Z3620⟩,⟨Z458,Z1854,Z2696,Z3854⟩,⟨(R u32 Z768 32),Z2150,Z2909,(R u32 Z768 32)⟩,⟨Z996,Z2342,Z3317,Z996⟩⟩,⟨⟨Z161,Z1545,Z2615,Z3666⟩,⟨Z482,(R u37 Z1909 37),Z2764,Z3878⟩,⟨Z865,(R Z2194 u44 44),(R u121 Z2942 121),Z865⟩,⟨Z1182,Z2366,Z3352,Z1182⟩⟩,⟨⟨Z290,Z1729,Z2656,Z3746⟩,⟨(R Z570 u44 44),(R (R Z2033 u8 8) u39 39),Z2786,(R (R Z3998 u63 63) u127 127)⟩,⟨Z891,Z2259,(R (R (R Z3102 u92 92) u122 122) u123 123),Z891⟩,⟨(R u57 Z1245 57),(R (R Z2408 u39 39) u63 63),Z3434,(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z418 65),Z1765,Z2678,Z3782⟩,⟨Z652,(R u121 Z2100 121),Z2813,Z4148⟩,⟨Z911,(R u37 Z2278 37),(R (R Z3184 u58 58) u64 64),Z911⟩,⟨(R u32 Z1406 32),Z2482,Z3545,(R u32 Z1406 32)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1517,(R Z2563 u58 58),Z3644⟩,⟨Z465,Z1868,(R u37 Z2710 37),Z3860⟩,⟨(R u32 Z777 32),Z2161,(R u57 Z2920 57),(R u32 Z777 32)⟩,⟨Z1027,Z2346,Z3322,Z1027⟩⟩,⟨⟨(R u72 Z178 72),(R u32 (R Z1627 u31 31) 32),(R u83 Z2630 83),Z3690⟩,⟨Z486,(R u37 Z1914 37),Z2768,Z3960⟩,⟨Z871,(R (R Z2220 u75 75) u123 123),(R u57 Z3013 57),Z871⟩,⟨Z1189,Z2370,Z3384,Z1189⟩⟩,⟨⟨(R u72 (R u71 Z362 71) 72),(R Z1737 u33 33),Z2660,Z3757⟩,⟨Z587,Z2054,Z2792,(R (R Z4016 u63 63) u127 127)⟩,⟨Z897,Z2263,(R u57 Z3111 57),Z897⟩,⟨(R Z1310 u58 58),(R (R (R Z2434 u79 79) u103 103) u127 127),Z3443,(R Z1310 u58 58)⟩⟩,⟨⟨Z443,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2683,Z3789⟩,⟨Z700,(R Z2112 u97 97),(R (R (R Z2858 u87 87) u103 103) u127 127),(R (R Z4157 u63 63) u127 127)⟩,⟨(R u83 Z947 83),(R u101 Z2317 101),(R Z3206 u122 122),(R u83 Z947 83)⟩,⟨Z1410,(R u57 Z2490 57),Z3564,Z1410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u95 (R u93 Z1477 93) 95),(R u121 Z2516 121),Z3613⟩,⟨Z451,Z1818,Z2688,Z3827⟩,⟨(R u7 Z710 7),(R (R Z2140 u44 44) u58 58),Z2875,(R u7 Z710 7)⟩,⟨Z982,Z2332,Z3302,Z982⟩⟩,⟨⟨(R u65 Z70 65),(R u93 Z1532 93),Z2586,Z3654⟩,⟨Z473,(R u101 Z1891 101),Z2753,Z3866⟩,⟨Z811,(R Z2169 u122 122),(R u57 Z2925 57),Z811⟩,⟨Z1076,Z2354,Z3328,Z1076⟩⟩,⟨⟨(R u72 Z184 72),(R (R u32 Z1632 32) u64 64),Z2649,Z3712⟩,⟨Z500,(R u101 Z1937 101),Z2773,Z3978⟩,⟨Z878,Z2252,(R (R (R Z3075 u44 44) u58 58) u64 64),Z878⟩,⟨(R u32 Z1200 32),Z2375,Z3408,(R u32 Z1200 32)⟩⟩,⟨⟨(R u72 (R u71 Z370 71) 72),Z1754,Z2665,Z3762⟩,⟨(R (R Z597 u75 75) u92 92),(R u57 Z2070 57),Z2797,(R (R Z4033 u63 63) u127 127)⟩,⟨Z904,Z2268,(R u121 (R u93 Z3150 93) 121),Z904⟩,⟨Z1331,(R (R Z2458 u44 44) u64 64),Z3509,Z1331⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1500,(R u121 Z2529 121),Z3617⟩,⟨Z455,(R Z1842 u44 44),Z2692,Z3831⟩,⟨(R u32 Z761 32),Z2144,(R Z2885 u64 64),(R u32 Z761 32)⟩,⟨(R Z993 u19 19),Z2339,(R (R Z3313 u96 96) u127 127),(R Z993 u19 19)⟩⟩,⟨⟨Z155,(R u93 Z1536 93),(R Z2592 u122 122),Z3661⟩,⟨Z479,(R u37 Z1906 37),Z2758,Z3875⟩,⟨(R u65 Z847 65),Z2189,(R (R u57 Z2929 57) u58 58),(R u65 Z847 65)⟩,⟨Z1127,Z2361,Z3337,Z1127⟩⟩,⟨⟨(R (R Z270 u5 5) u8 8),Z1726,Z2653,Z3718⟩,⟨Z551,Z2022,Z2781,Z3987⟩,⟨Z882,Z2256,(R (R Z3099 u122 122) u123 123),Z882⟩,⟨(R u72 Z1224 72),Z2386,Z3425,(R u72 Z1224 72)⟩⟩,⟨⟨(R u1 Z398 1),(R Z1760 u97 97),Z2675,Z3776⟩,⟨(R u93 Z631 93),(R u57 Z2083 57),Z2806,Z4140⟩,⟨Z908,Z2274,(R (R Z3180 u58 58) u64 64),Z908⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z2471,Z3515,(R (R (R Z1338 u89 89) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 Z1514 32),Z2554,Z3632⟩,⟨Z459,Z1865,Z2700,Z3856⟩,⟨(R u32 Z770 32),Z2152,Z2910,(R u32 Z770 32)⟩,⟨(R u83 Z1003 83),Z2343,Z3318,(R u83 Z1003 83)⟩⟩,⟨⟨(R (R Z162 u3 3) u8 8),Z1546,(R Z2616 u19 19),Z3668⟩,⟨Z483,(R u37 Z1910 37),Z2765,Z3879⟩,⟨Z866,(R Z2195 u44 44),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z866⟩,⟨(R u32 Z1184 32),Z2367,Z3353,(R u32 Z1184 32)⟩⟩,⟨⟨Z293,Z1732,Z2657,Z3752⟩,⟨(R Z571 u44 44),(R (R Z2034 u8 8) u39 39),Z2788,Z3999⟩,⟨Z892,Z2260,(R (R Z3104 u92 92) u122 122),Z892⟩,⟨Z1288,Z2409,Z3436,Z1288⟩⟩,⟨⟨(R (R Z436 u75 75) u89 89),Z1773,Z2679,Z3783⟩,⟨Z675,(R u121 Z2102 121),Z2833,(R (R Z4152 u63 63) u127 127)⟩,⟨Z913,(R u37 Z2291 37),Z3198,Z913⟩,⟨(R u32 Z1407 32),Z2484,Z3546,(R u32 Z1407 32)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1518,(R Z2565 u58 58),Z3645⟩,⟨Z467,Z1869,Z2722,Z3861⟩,⟨(R u72 Z795 72),(R Z2164 u122 122),(R u57 Z2921 57),(R u72 Z795 72)⟩,⟨(R (R Z1044 u5 5) u29 29),Z2347,Z3323,(R (R Z1044 u5 5) u29 29)⟩⟩,⟨⟨(R u72 Z179 72),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u83 Z2639 83),Z3691⟩,⟨Z490,(R u101 Z1932 101),Z2769,Z3961⟩,⟨Z873,(R (R Z2221 u75 75) u123 123),(R (R Z3024 u27 27) u63 63),Z873⟩,⟨(R u32 Z1191 32),Z2371,Z3385,(R u32 Z1191 32)⟩⟩,⟨⟨(R u72 (R u71 Z364 71) 72),Z1749,Z2661,Z3758⟩,⟨(R (R Z593 u75 75) u92 92),(R u72 Z2055 72),Z2793,Z4025⟩,⟨Z899,Z2264,(R u121 Z3136 121),Z899⟩,⟨(R Z1311 u58 58),Z2435,Z3452,(R Z1311 u58 58)⟩⟩,⟨⟨Z444,Z1799,Z2684,Z3801⟩,⟨Z701,Z2117,Z2859,(R (R Z4161 u63 63) u127 127)⟩,⟨(R u91 (R u83 Z952 83) 91),(R u101 Z2320 101),(R Z3207 u122 122),(R u91 (R u83 Z952 83) 91)⟩,⟨(R u32 Z1411 32),(R u57 Z2493 57),Z3566,(R u32 Z1411 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
