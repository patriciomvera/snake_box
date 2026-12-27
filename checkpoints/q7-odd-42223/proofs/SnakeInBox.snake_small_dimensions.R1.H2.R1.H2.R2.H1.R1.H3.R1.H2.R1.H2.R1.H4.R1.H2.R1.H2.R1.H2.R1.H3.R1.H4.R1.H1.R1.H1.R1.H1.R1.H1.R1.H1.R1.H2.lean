import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2478315 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457381) (lf 155653) (lf 155653)) (lf 1351717) (lf 1614019) (lf 7315742819)) (node (node (lf 112711552966797) (lf 16912539772) (lf 112711552966797) (lf 112711552966797)) (lf 25841543503907) (lf 15906611405) (lf 1007667)) (node (node (lf 117108525670547) (lf 16107536428) (lf 117108525670547) (lf 117108525670547)) (lf 132503030849705) (lf 1777817) (lf 2089153)) (node (node (lf 103914386137229) (lf 15301640264) (lf 103914386137229) (lf 103914386137229)) (lf 138001528610971) (lf 12986944727638820388896) (lf 3457321))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (lf 95119098552483) (lf 125907840311429) (lf 13429720636300764741676)) (node (node (lf 2214731789) (lf 125354526933016) (lf 2214731789) (lf 2214731789)) (lf 59926672416805) (lf 132505178579089) (lf 7852564533)) (node (node (lf 17044108140563) (lf 139650057355316) (lf 17044108140563) (lf 17044108140563)) (lf 3557187603) (lf 1810525) (lf 3293443)) (node (node (lf 10805829787) (lf 16913129596) (lf 10805829787) (lf 10805829787)) (lf 139100906021021) (lf 1876069) (lf 3359035))) (node (node (node (lf 73735) (lf 10201653272) (lf 73735) (lf 73735)) (lf 8412526037914533249156) (lf 99135754527523827993837576) (lf 9298240007368016167116)) (node (node (lf 1543675923) (lf 125354795368476) (lf 1543675923) (lf 1543675923)) (lf 8707709974640019669132) (lf 102762089264516544363790356) (lf 17114816731)) (node (node (lf 84628054252200188107210772) (lf 12885491776) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 93091568007182266614972436) (lf 123709890977949) (lf 3260687)) (node (node (lf 53330676293661) (lf 138553766936676) (lf 53330676293661) (lf 53330676293661)) (lf 69823216705583) (lf 1062977070777794724) (lf 3457353))) (node (node (node (lf 79791760605864921497911300) (lf 589831) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 57727649128457) (lf 1925339) (lf 9372022478413690945710)) (node (node (lf 46731190509587) (lf 125355600674856) (lf 46731190509587) (lf 46731190509587)) (lf 16040452263) (lf 14564253847) (lf 69826975227999)) (node (node (lf 102815008792731) (lf 15033172035) (lf 102815008792731) (lf 102815008792731)) (lf 11946737814) (lf 69825498701855) (lf 3195163)) (node (lf 8265006124671624773784) (lf 35738356228145) (lf 57731273498665) (lf 3473749)))) (node (node (node (node (lf 1204357) (lf 3408231) (lf 1204357) (lf 1204357)) (lf 29140078338083) (lf 1613893) (lf 16846266603)) (node (node (lf 647199) (lf 92369177608216) (lf 647199) (lf 647199)) (lf 58827831877675) (lf 663631) (lf 111830139851395718072385586)) (node (node (lf 117108525703317) (lf 105565196386356) (lf 117108525703317) (lf 117108525703317)) (lf 106114751766673) (lf 1794139) (lf 2072769)) (node (node (lf 8117414155484147122316) (lf 17046683720) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9224227824150620029082) (lf 6913040483) (lf 3457325))) (node (node (node (lf 4630814725) (lf 3441021) (lf 4630814725) (lf 4630814725)) (lf 125905692565667) (lf 1630279) (lf 130307900350637)) (node (node (lf 3288473609) (lf 139648178307096) (lf 3288473609) (lf 3288473609)) (lf 11068532859376786243596) (lf 5704933395) (lf 1900760)) (node (node (lf 10671562903) (lf 12482838586) (lf 10671562903) (lf 10671562903)) (lf 12550840499) (lf 68725718605909) (lf 3482023)) (node (node (lf 12819095707) (lf 125358553464916) (lf 12819095707) (lf 12819095707)) (lf 103915996946589) (lf 107598678076773038304280644) (lf 3408193))) (node (node (node (lf 1122439) (lf 11275395112) (lf 1122439) (lf 1122439)) (lf 11342766243) (lf 876621) (lf 1957999)) (node (node (lf 5570224147) (lf 139648446742556) (lf 5570224147) (lf 5570224147)) (lf 7449485359) (lf 102762974726248130400518164) (lf 9372081034554964132026)) (node (node (lf 88520954929289) (lf 123158187999296) (lf 88520954929289) (lf 88520954929289)) (lf 99517816152213) (lf 139103322218709) (lf 3227925)) (node (node (lf 53330676293649) (lf 139653412798566) (lf 53330676293649) (lf 53330676293649)) (lf 106115691405487) (lf 108203214782563847118798886) (lf 3244363))) (node (node (node (lf 92919001391241) (lf 1695879) (lf 92919001391241) (lf 92919001391241)) (lf 89464347826477860678582280) (lf 6241787981) (lf 8892402629997261095088)) (node (node (lf 46731190542357) (lf 139649252048936) (lf 46731190542357) (lf 46731190542357)) (lf 26941189365801) (lf 122060287819926) (lf 14093884496544902529086)) (node (node (lf 120409073901723) (lf 15435874371) (lf 120409073901723) (lf 120409073901723)) (lf 35737953542169) (lf 17114587355) (lf 3375389)) (node (lf 1335331) (lf 1441187619047669792) (lf 15638257893) (lf 3211615)))) (node (node (node (node (lf 1335431) (lf 3342701) (lf 1335431) (lf 1335431)) (lf 55528357437477) (lf 46734143692805) (lf 9224444023324234498218)) (node (node (lf 1433745) (lf 105563317338136) (lf 1433745) (lf 1433745)) (lf 102815948431523) (lf 1712335) (lf 1859795)) (node (node (lf 99516339626117) (lf 12080242740) (lf 99516339626117) (lf 99516339626117)) (lf 132504104607913) (lf 6107586587) (lf 1144052859925168320)) (node (node (lf 2214846487) (lf 15034081376) (lf 2214846487) (lf 2214846487)) (lf 106115557187765) (lf 6913024035) (lf 3375413))) (node (node (node (lf 13221568645) (lf 3359103) (lf 13221568645) (lf 13221568645)) (lf 99517145063557) (lf 40136939708425) (lf 132507057823917)) (node (node (lf 82209907429036952849055752) (lf 105563585773596) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 130303739125925) (lf 14295916691) (lf 8389615707)) (node (node (lf 1302679) (lf 123157785346106) (lf 1302679) (lf 1302679)) (lf 1466531) (lf 53332555767837) (lf 3227913)) (node (node (lf 14966841503) (lf 139652204838996) (lf 14966841503) (lf 14966841503)) (lf 9298023808194401697964) (lf 107598678076771388835266596) (lf 3522881))) (node (node (node (lf 1122313) (lf 12080701492) (lf 1122313) (lf 1122313)) (lf 15503515811) (lf 1695949) (lf 13503516619794991923246)) (node (node (lf 10403094675) (lf 105564391079976) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 119311307415701) (lf 1711436586065756252)) (node (node (lf 972865490711134344) (lf 138551351017536) (lf 972865490711134344) (lf 972865490711134344)) (lf 99517749035156) (lf 139103053717661) (lf 3277079)) (node (lf 106113677910169) (lf 12819325103) (lf 131407143526599) (lf 3178833))) (node (node (node (lf 24740957921293) (lf 15033491552) (lf 24740957921293) (lf 24740957921293)) (lf 97318121824393) (lf 7315497029) (lf 958547)) (node (node (lf 29139004465157) (lf 13087637548) (lf 29139004465157) (lf 29139004465157)) (lf 26941055115281) (lf 53332287332377) (lf 17114816735)) (node (node (lf 1286173) (lf 16912449603) (lf 1286173) (lf 1286173)) (lf 1405154423310975000) (lf 53332690051161) (lf 3522845)) (node (lf 11208532131) (lf 12953575613) (lf 15638257833) (lf 3375457)))) (node (node (node (node (lf 873787397950718084) (lf 3359091) (lf 873787397950718084) (lf 873787397950718084)) (lf 29140078338053) (lf 97926090784102505085681668) (lf 68726792478765)) (node (node (lf 1695903) (lf 10201194520) (lf 1695903) (lf 1695903)) (lf 1053944579064422562) (lf 1712209) (lf 8389566565)) (node (node (lf 6641530511650192507012) (lf 125356405981236) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8855301943827497287824) (lf 14832853147) (lf 3227907)) (node (node (lf 6375596059) (lf 15436734566) (lf 6375596059) (lf 6375596059)) (lf 103916399665309) (lf 15772475619) (lf 3506485))) (node (node (node (lf 13221666949) (lf 3473791) (lf 13221666949) (lf 13221666949)) (lf 125906229502117) (lf 57729259970569) (lf 139104127590605)) (node (node (lf 11879587985) (lf 10469629980) (lf 11879587985) (lf 11879587985)) (lf 6936768500368374268044) (lf 51132995625029) (lf 8523833403)) (node (node (lf 31337759285257) (lf 138550948364346) (lf 31337759285257) (lf 31337759285257)) (lf 1482805) (lf 68725718556701) (lf 3244301)) (node (node (lf 53330676293663) (lf 138553498501216) (lf 53330676293663) (lf 53330676293663)) (lf 35738356244511) (lf 1062977070778040516) (lf 3227975))) (node (node (node (lf 40133852274697) (lf 12886007872) (lf 40133852274697) (lf 40133852274697)) (lf 22542605918217) (lf 1794255) (lf 9372026984762366017742)) (node (node (lf 15944596496403) (lf 11274936360) (lf 15944596496403) (lf 15944596496403)) (lf 16040468655) (lf 972894631594852500) (lf 16980484285)) (node (node (lf 32437539397651) (lf 1695811) (lf 32437539397651) (lf 32437539397651)) (lf 12013854871) (lf 9298167940976811278492) (lf 3424537)) (node (lf 106113677893777) (lf 17114325167) (lf 1044962122311188646) (lf 3227987))) (node (node (node (lf 9887797121271134789636) (lf 15436144742) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1044928033423917192) (lf 15906513101) (lf 974931)) (node (node (lf 86321931657363) (lf 116559775957036) (lf 86321931657363) (lf 86321931657363)) (lf 97318524526761) (lf 1777877) (lf 1148555359906676926)) (node (node (lf 121506840682651) (lf 647240) (lf 121506840682651) (lf 121506840682651)) (lf 11585104751532957843482) (lf 12986944728738600517712) (lf 3178789)) (node (lf 11476983971) (lf 565315) (lf 16175145129) (lf 3514795))))) (node (node (node (node (node (lf 286739) (lf 3506533) (lf 286739) (lf 286739)) (lf 24741763391523) (lf 1630403) (lf 7315742763)) (node (node (lf 253969) (lf 17046683655) (lf 253969) (lf 253969)) (lf 32438747504683) (lf 14832738445) (lf 811091)) (node (node (lf 117110136283283) (lf 138550008840236) (lf 117110136283283) (lf 117110136283283)) (lf 106114751766697) (lf 15101272277) (lf 17114734817)) (node (node (lf 6936696433977169445004) (lf 15435874376) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 138001260044443) (lf 15101321437) (lf 3522857))) (node (node (node (lf 1409392645) (lf 3375485) (lf 1409392645) (lf 1409392645)) (lf 99517145063587) (lf 125908377182341) (lf 132507057873125)) (node (node (lf 3288473613) (lf 126454038577176) (lf 3288473613) (lf 3288473613)) (lf 59926672416781) (lf 1080987069898670284) (lf 7852433461)) (node (node (lf 1252017190627065862) (lf 105565599039546) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 3959840803) (lf 53332555817045) (lf 3326211)) (node (node (lf 10805829783) (lf 17046683727) (lf 10805829783) (lf 10805829783)) (lf 106115557138605) (lf 59930162520133) (lf 3277119))) (node (node (node (lf 188423) (lf 10469212167) (lf 188423) (lf 188423)) (lf 1368103) (lf 99135754527527676485877768) (lf 8855504637150434525356)) (node (node (lf 1812111379) (lf 126454307012636) (lf 1812111379) (lf 1812111379)) (lf 8707709976289488437388) (lf 102762974726248130400632852) (lf 17114816699)) (node (node (lf 84628054252196339615170568) (lf 12885549120) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 11363716796102272647188) (lf 139103053766869) (lf 3326223)) (node (node (lf 35736342700049) (lf 139653278580836) (lf 35736342700049) (lf 35736342700049)) (lf 69823216705567) (lf 1892455) (lf 3490121))) (node (node (node (lf 84122371432581) (lf 1105992) (lf 84122371432581) (lf 84122371432581)) (lf 89462576903014139050622984) (lf 1053962173398220994) (lf 16175194349)) (node (node (lf 46732801122323) (lf 126455112319016) (lf 46732801122323) (lf 46732801122323)) (lf 16040583343) (lf 122060287918278) (lf 69826975096895)) (node (node (lf 102814874558611) (lf 15033983072) (lf 102814874558611) (lf 102814874558611)) (lf 12752044182) (lf 12913153249393756454942) (lf 3244315)) (node (lf 8265006124671624773776) (lf 35738356228129) (lf 57731273269289) (lf 3490133)))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 1335429) (lf 1335429)) (lf 55528894275619) (lf 46734412161093) (lf 15906726059)) (node (node (lf 647215) (lf 94568200896536) (lf 647215) (lf 647215)) (lf 10994736874783114616866) (lf 647239) (lf 2056419)) (node (node (lf 99516071190661) (lf 12080144436) (lf 99516071190661) (lf 99516071190661)) (lf 132504104607917) (lf 6376104027) (lf 1974497)) (node (node (lf 8117414157133615890572) (lf 14227767375) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9224227824150619963546) (lf 7181475939) (lf 3522861))) (node (node (node (lf 9463472261) (lf 3473789) (lf 9463472261) (lf 9463472261)) (lf 125906229436579) (lf 12027736546106338197510) (lf 139104127639725)) (node (node (lf 5435957257) (lf 92369446043676) (lf 5435957257) (lf 5435957257)) (lf 97318390292645) (lf 12470404363979179180050) (lf 2056315)) (node (node (lf 1253527) (lf 12482895930) (lf 1253527) (lf 1253527)) (lf 12148170915) (lf 68725718605853) (lf 3514795)) (node (node (lf 14966579355) (lf 126458065109076) (lf 14966579355) (lf 14966579355)) (lf 139100905971885) (lf 107598678076773038304280612) (lf 3440961))) (node (node (node (lf 1237127) (lf 11543085063) (lf 1237127) (lf 1237127)) (lf 127004935774371) (lf 745551) (lf 69826438324327)) (node (node (lf 5570256915) (lf 94569274638376) (lf 5570256915) (lf 5570256915)) (lf 4228243499) (lf 121510330785941) (lf 2072701)) (node (node (lf 119307280490633) (lf 125357211287616) (lf 119307280490633) (lf 119307280490633)) (lf 103915996881045) (lf 123709890928797) (lf 3277077)) (node (node (lf 87046200935750735069642768) (lf 16913399932) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115691405471) (lf 108203214755541699262988326) (lf 3260747))) (node (node (node (lf 684626317392527492) (lf 14227767303) (lf 684626317392527492) (lf 684626317392527492)) (lf 89464347826477860678565896) (lf 7315529805) (lf 974965)) (node (node (lf 29138736029701) (lf 98967589650476) (lf 29138736029701) (lf 29138736029701)) (lf 35737416622125) (lf 122059885166742) (lf 14093884496544902398014)) (node (node (lf 120409073868947) (lf 15436636262) (lf 120409073868947) (lf 120409073868947)) (lf 31339638497305) (lf 17114587295) (lf 3391773)) (node (lf 2617548835) (lf 1441187619047604256) (lf 128108608659625) (lf 3277151)))) (node (node (node (node (lf 1335443) (lf 3211631) (lf 1335443) (lf 1335443)) (lf 29139809902597) (lf 55530236715013) (lf 1941613)) (node (node (lf 1695889) (lf 10201096216) (lf 1695889) (lf 1695889)) (lf 129204227498147) (lf 1695943) (lf 1859763)) (node (node (lf 117108525670533) (lf 13893009460) (lf 117108525670533) (lf 117108525670533)) (lf 132503030800529) (lf 14967087323) (lf 3162371)) (node (node (lf 4228128799) (lf 15301640271) (lf 4228128799) (lf 4228128799)) (lf 106115557187757) (lf 15504023779) (lf 3391797))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (lf 125906229469349) (lf 44535120453641) (lf 139104396091597)) (node (node (lf 10805715085) (lf 10469531676) (lf 10805715085) (lf 10805715085)) (lf 130303739125901) (lf 1794259) (lf 8389615675)) (node (node (lf 1253401) (lf 125356808634426) (lf 1253401) (lf 1253401)) (lf 1466515) (lf 68725987057741) (lf 3326217)) (node (node (lf 1318945) (lf 125359358771296) (lf 1318945) (lf 1318945)) (lf 9298023808194401632412) (lf 107598678076773038304034852) (lf 3547567))) (node (node (node (lf 22541666164741) (lf 12482723847) (lf 22541666164741) (lf 22541666164741)) (lf 15503581351) (lf 1679555) (lf 13503584176538449985582)) (node (node (lf 14161191059) (lf 11274838056) (lf 14161191059) (lf 14161191059)) (lf 91277957943850287122169894) (lf 121510330671253) (lf 1711436586065690716)) (node (node (lf 972865490711117960) (lf 139650862661696) (lf 972865490711117960) (lf 972865490711117960)) (lf 846776247694688404) (lf 139103053652125) (lf 3326231)) (node (lf 123705863954585) (lf 12819325087) (lf 127008828350631) (lf 3211601))) (node (node (node (lf 24740957888517) (lf 15301640199) (lf 24740957888517) (lf 24740957888517)) (lf 128104447402121) (lf 5167947789) (lf 958515)) (node (node (lf 46732801187861) (lf 11543314476) (lf 46732801187861) (lf 46732801187861)) (lf 35737416605713) (lf 48933972287513) (lf 17114816703)) (node (node (lf 10478164982626875818004) (lf 16913031292) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1531963) (lf 53332690051153) (lf 3178785)) (node (lf 11476967587) (lf 12953575601) (lf 16175145189) (lf 3408225)))) (node (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (lf 55528894341157) (lf 97926681079912863791333380) (lf 68726792429645)) (node (node (lf 1695919) (lf 13892780056) (lf 1695919) (lf 1695919)) (lf 1417261) (lf 53331750395977) (lf 8389566549)) (node (node (lf 7822122132367603810436) (lf 126455917625396) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1466419) (lf 16846151899) (lf 3252619)) (node (node (lf 4228112407) (lf 1966159) (lf 4228112407) (lf 4228112407)) (lf 139100906021045) (lf 15504007331) (lf 3522869))) (node (node (node (lf 13221798021) (lf 3506559) (lf 13221798021) (lf 13221798021)) (lf 125905692565637) (lf 48933703852041) (lf 139104127590573)) (node (node (lf 14027071633) (lf 13892812828) (lf 14027071633) (lf 14027071633)) (lf 8707709976289488486564) (lf 46734814781461) (lf 8255266875)) (node (node (lf 31338296188937) (lf 139650460008506) (lf 31338296188937) (lf 31338296188937)) (lf 11363446580124630417428) (lf 68725718491165) (lf 3162383)) (node (node (lf 35736342732825) (lf 139653010145376) (lf 35736342732825) (lf 35736342732825)) (lf 69823350956091) (lf 1062977070778040484) (lf 3342663))) (node (node (node (lf 40134926016521) (lf 1597447) (lf 40134926016521) (lf 40134926016521)) (lf 26940786663433) (lf 1925327) (lf 8855513644349823500462)) (node (node (lf 29138736029715) (lf 13892911144) (lf 29138736029715) (lf 29138736029715)) (lf 11745452199) (lf 990909030104334484) (lf 16980353213)) (node (node (lf 10404368998033204142098) (lf 1695939) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465551376534) (lf 9298167940976408625308) (lf 3473689)) (node (lf 123705863938193) (lf 17114325151) (lf 1071984270166769830) (lf 3277139))) (node (node (node (lf 95117487743109) (lf 1966087) (lf 95117487743109) (lf 95117487743109)) (lf 1044931881915957384) (lf 14832738501) (lf 974899)) (node (node (lf 99516071190675) (lf 123156845821996) (lf 99516071190675) (lf 99516071190675)) (lf 106114751783085) (lf 14564368537) (lf 2089213)) (node (node (lf 121506572230805) (lf 1695816) (lf 121506572230805) (lf 121506572230805)) (lf 11585104749883086422042) (lf 12986944728738600517664) (lf 3309863)) (node (lf 15235080355) (lf 581699) (lf 1080992019110461608) (lf 3539297))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539301) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29139809902627) (lf 1728707) (lf 7449960491)) (node (node (lf 647185) (lf 17046757502) (lf 647185) (lf 647185)) (lf 32438613270563) (lf 8707854109071898083468) (lf 811059)) (node (node (lf 86321931657349) (lf 139649520484396) (lf 86321931657349) (lf 86321931657349)) (lf 97318390276241) (lf 14564368537) (lf 2072817)) (node (node (lf 8117414157133615939732) (lf 1966152) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 7010609527555859234970) (lf 15101321377) (lf 3309867))) (node (node (node (lf 4630618117) (lf 3391869) (lf 4630618117) (lf 4630618117)) (lf 125905424130211) (lf 954875284410613892) (lf 132507057873069)) (node (node (lf 5435957261) (lf 16107372568) (lf 5435957261) (lf 5435957261)) (lf 11068532859376786292772) (lf 1728595) (lf 8523800679)) (node (node (lf 10268893331) (lf 12482797626) (lf 10268893331) (lf 10268893331)) (lf 3959840787) (lf 68725987057755) (lf 3350935)) (node (node (lf 12819112095) (lf 17047347326) (lf 12819112095) (lf 12819112095)) (lf 106115557138589) (lf 59930430971941) (lf 3350935))) (node (node (node (lf 319495) (lf 10470088732) (lf 319495) (lf 319495)) (lf 10847144907794660253702) (lf 99135754527527676485861384) (lf 9298240007368015970476)) (node (node (lf 3422724115) (lf 16107405340) (lf 3422724115) (lf 3422724115)) (lf 3288719399) (lf 102762974708232082422267924) (lf 16846250171)) (node (node (lf 84628054252200188107210760) (lf 13893107776) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 11363716797751741415444) (lf 121510733455517) (lf 3457297)) (node (node (lf 53328528744465) (lf 16108011622) (lf 53328528744465) (lf 53328528744465)) (lf 11732696719070832476190) (lf 61029942616135) (lf 3162443))) (node (node (node (lf 92918464454789) (lf 1695751) (lf 92918464454789) (lf 92918464454789)) (lf 89464347826477860678582308) (lf 1679437) (lf 16175194289)) (node (node (lf 15944596496389) (lf 16107503656) (lf 15944596496389) (lf 15944596496389)) (lf 8781505959783715651750) (lf 122060287918230) (lf 69826438225983)) (node (node (lf 120407060603027) (lf 15301640259) (lf 120407060603027) (lf 120407060603027)) (lf 104465551376534) (lf 12913288357382577569822) (lf 3277083)) (node (lf 8265006124671624741008) (lf 11806208975238511067168) (lf 57731139051561) (lf 3539285)))) (node (node (node (node (lf 1597573) (lf 3457387) (lf 1597573) (lf 1597573)) (lf 29140078370853) (lf 55530505183301) (lf 16040943843)) (node (node (lf 9961593105864873607174) (lf 98966247473176) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 10994736881380184383522) (lf 778319) (lf 2056403)) (node (node (lf 117108257235077) (lf 13087703092) (lf 117108257235077) (lf 117108257235077)) (lf 132503030833297) (lf 6241869907) (lf 1974465)) (node (node (lf 1302559) (lf 14228774996) (lf 1302559) (lf 1302559)) (lf 9224218816401005428890) (lf 6778806307) (lf 3457327))) (node (node (node (lf 10000343173) (lf 3506557) (lf 10000343173) (lf 10000343173)) (lf 99517413531813) (lf 1035941177349128326) (lf 139104396091621)) (node (node (lf 3288604689) (lf 94568469331996) (lf 3288604689) (lf 3288604689)) (lf 97318390292621) (lf 1745107) (lf 8523849851)) (node (node (lf 10671546515) (lf 13893058618) (lf 10671546515) (lf 10671546515)) (lf 12148170899) (lf 53332555767885) (lf 3547567)) (node (node (lf 12819095703) (lf 16107864148) (lf 12819095703) (lf 12819095703)) (lf 139100905971869) (lf 107598382910851810972958756) (lf 3473729))) (node (node (node (lf 1368199) (lf 11543830572) (lf 1368199) (lf 1368199)) (lf 11745435815) (lf 876623) (lf 69826438324271)) (node (node (lf 82814444134824463330082835) (lf 98967321215016) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449468971) (lf 117112149942421) (lf 14020088513050675347548)) (node (node (lf 972865490711134356) (lf 126456722931776) (lf 972865490711134356) (lf 972865490711134356)) (lf 103366241173668) (lf 123709890863261) (lf 3211543)) (node (node (lf 106113677910173) (lf 17047617662) (lf 106113677910173) (lf 106113677910173)) (lf 12953575599) (lf 108203214782563847118569510) (lf 3293515))) (node (node (node (lf 756683911430455428) (lf 14228185172) (lf 756683911430455428) (lf 756683911430455428)) (lf 92919941079177) (lf 5436448781) (lf 1007733)) (node (node (lf 46730922074117) (lf 105564659515436) (lf 46730922074117) (lf 46730922074117)) (lf 35737416622121) (lf 1777753) (lf 14093884496544365527102)) (node (node (lf 981871590655615122) (lf 1966147) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953443865) (lf 9371954918371161129118) (lf 3440925)) (node (lf 2885984291) (lf 11806208975238511067168) (lf 16175145191) (lf 3318163)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (lf 55528894308389) (lf 55531042086981) (lf 68726792478821)) (node (node (lf 1302663) (lf 13087473688) (lf 1302663) (lf 1302663)) (lf 129205167038635) (lf 1827023) (lf 1728691)) (node (node (lf 117110136348821) (lf 116560312827956) (lf 117110136348821) (lf 117110136348821)) (lf 7084346957107568115856) (lf 14832853203) (lf 3187075)) (node (node (lf 6375612447) (lf 15302516836) (lf 6375612447) (lf 6375612447)) (lf 106115557187741) (lf 15772459235) (lf 3424565))) (node (node (node (lf 13221601413) (lf 3408255) (lf 13221601413) (lf 13221601413)) (lf 125905424130181) (lf 57729796874309) (lf 139104396091565)) (node (node (lf 10805715081) (lf 13087506460) (lf 10805715081) (lf 10805715081)) (lf 130304007577765) (lf 1728659) (lf 8523833451)) (node (node (lf 31338296188949) (lf 126456320278586) (lf 31338296188949) (lf 31338296188949)) (lf 12550824099) (lf 68725987057693) (lf 3178765)) (node (node (lf 35736342749213) (lf 126458870415456) (lf 35736342749213) (lf 35736342749213)) (lf 1564735) (lf 128108474425541) (lf 3178821))) (node (node (node (lf 40133852209157) (lf 12483354682) (lf 40133852209157) (lf 40133852209157)) (lf 8486285992611741450374) (lf 1794253) (lf 132507192090855)) (node (node (lf 7748434236364146507923) (lf 13087604776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702695) (lf 990910679573217476) (lf 14020088513050675347548)) (node (node (lf 1269787) (lf 589891) (lf 1269787) (lf 1269787)) (lf 103366241058964) (lf 9298167940976811344076) (lf 3375385)) (node (lf 106113677893785) (lf 17114325179) (lf 1071984270166999238) (lf 3244369))) (node (node (node (lf 9887797112474236461060) (lf 15301927012) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 792726454291169416) (lf 7315628109) (lf 1007735)) (node (node (lf 46732801122309) (lf 11543371820) (lf 46732801122309) (lf 46732801122309)) (lf 35737416572945) (lf 53332287234073) (lf 17114718399)) (node (node (lf 10478164982626875768844) (lf 17046683715) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 11585104751532957909034) (lf 53332690018337) (lf 3359011)) (node (lf 12013838499) (lf 869299194305052832) (lf 132506789388457) (lf 3440993)))) (node (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (lf 55528894275589) (lf 125908377247941) (lf 68726792429613)) (node (node (lf 927837191354318982) (lf 116558433779736) (lf 927837191354318982) (lf 927837191354318982)) (lf 59926672416811) (lf 53331750363153) (lf 8389566517)) (node (node (lf 7822230218758660702340) (lf 16107601972) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3959857203) (lf 14967070875) (lf 3260675)) (node (node (lf 6375596055) (lf 1966287) (lf 6375596055) (lf 6375596055)) (lf 103916399599773) (lf 15772442787) (lf 3211577))) (node (node (node (lf 7231862348606289805445) (lf 3539327) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125906229436549) (lf 57729796874249) (lf 130307497500845)) (node (node (lf 7674638256168252833928) (lf 116558702215196) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707655931444491223180) (lf 51132995510293) (lf 16980598971)) (node (node (lf 84626873552489231146975240) (lf 12885450816) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11363716797751741530148) (lf 105180088500219139439820828) (lf 3211535)) (node (node (lf 53328528777241) (lf 126459138850916) (lf 53328528777241) (lf 53328528777241)) (lf 69823350956079) (lf 1044961022799544484) (lf 3408201))) (node (node (node (lf 40134926082057) (lf 1105987) (lf 40134926082057) (lf 40134926082057)) (lf 57727649128487) (lf 1794243) (lf 9372026984762365821102)) (node (node (lf 46730922074131) (lf 116559507521576) (lf 46730922074131) (lf 46730922074131)) (lf 12819226795) (lf 990910679573102740) (lf 1139548160517701820)) (node (node (lf 10404369013426501148690) (lf 14227767363) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12752142502) (lf 1826911) (lf 3490073)) (node (lf 106113677861009) (lf 9371810785588751483038) (lf 1908841) (lf 3391829))) (node (node (node (lf 95118293082253) (lf 1966215) (lf 95118293082253) (lf 95118293082253)) (lf 1044931881915941000) (lf 15906480325) (lf 1007715)) (node (node (lf 117108257235091) (lf 125355869110316) (lf 117108257235091) (lf 117108257235091)) (lf 132503030849709) (lf 1843417) (lf 2089201)) (node (node (lf 121508719730843) (lf 14227767368) (lf 121508719730843) (lf 121508719730843)) (lf 105016045559979) (lf 12986944728738600452128) (lf 3326247)) (node (lf 15235113123) (lf 680003) (lf 1925227) (lf 3391845))))) (node (node (node (node (node (lf 1106053) (lf 3359079) (lf 1106053) (lf 1106053)) (lf 55528088969251) (lf 1859779) (lf 109412288176133265261609002)) (node (node (lf 253959) (lf 85772107743256) (lf 253959) (lf 253959)) (lf 58826892337187) (lf 1695823) (lf 679987)) (node (node (lf 99516339658901) (lf 102266661453876) (lf 99516339658901) (lf 99516339658901)) (lf 132503030833321) (lf 15101272217) (lf 2072801)) (node (node (lf 8117414157133615939724) (lf 16912449608) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 9224227824150620029098) (lf 1859683) (lf 3391789))) (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (lf 99517413499043) (lf 1026932878448541828) (lf 139104127639781)) (node (node (lf 2214731785) (lf 138548666662936) (lf 2214731785) (lf 2214731785)) (lf 11068532857727317475340) (lf 6107603027) (lf 1908953)) (node (node (lf 10268893331) (lf 13087752250) (lf 10268893331) (lf 10268893331)) (lf 1482931) (lf 53332555816989) (lf 3449251)) (node (node (lf 10671579287) (lf 123159530176596) (lf 10671579287) (lf 10671579287)) (lf 106115557073053) (lf 59930162274341) (lf 3375425))) (node (node (node (lf 581639) (lf 11274616839) (lf 581639) (lf 581639)) (lf 10847144907794593103878) (lf 647245) (lf 9298226494919463764140)) (node (node (lf 1812127763) (lf 138548935098396) (lf 1812127763) (lf 1812127763)) (lf 4228259887) (lf 102762974726246480931749908) (lf 16846119099)) (node (node (lf 84628054252200188107194376) (lf 116561118134336) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 103915996995749) (lf 123709890928845) (lf 3358995)) (node (node (lf 53330676293657) (lf 138553901154406) (lf 53330676293657) (lf 53330676293657)) (lf 12953575611) (lf 108203214782563847118798918) (lf 3195211))) (node (node (node (lf 92919001325701) (lf 1105999) (lf 92919001325701) (lf 92919001325701)) (lf 89464347826474012186542088) (lf 5436448837) (lf 16175177905)) (node (node (lf 29139004497941) (lf 138549740404776) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 118761350283414) (lf 14093884496544902529118)) (node (node (lf 120409073885339) (lf 15302418532) (lf 120409073885339) (lf 120409073885339)) (lf 35737953542185) (lf 15101321435) (lf 3326235)) (node (lf 8265006124671490523280) (lf 1441187619047669808) (lf 132506789404901) (lf 3277149)))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 1204359) (lf 1204359)) (lf 24741763391493) (lf 55531042054213) (lf 16846282987)) (node (node (lf 1302673) (lf 102264782405656) (lf 1302673) (lf 1302673)) (lf 102816082665643) (lf 909391) (lf 2056371)) (node (node (lf 117110136316053) (lf 12080185396) (lf 117110136316053) (lf 117110136316053)) (lf 106114751733905) (lf 6376087579) (lf 1843393)) (node (node (lf 2214846491) (lf 15033172047) (lf 2214846491) (lf 2214846491)) (lf 9224227823600260169882) (lf 7181492323) (lf 3178801))) (node (node (node (lf 11074084997) (lf 3539325) (lf 11074084997) (lf 11074084997)) (lf 95119098552453) (lf 44535120453701) (lf 132507057823949)) (node (node (lf 5436219409) (lf 98966515908636) (lf 5436219409) (lf 5436219409)) (lf 103915460059301) (lf 14698586323) (lf 8389615723)) (node (node (lf 1237139) (lf 116560715481146) (lf 1237139) (lf 1237139)) (lf 1532083) (lf 68725987057749) (lf 3178761)) (node (node (lf 14966579351) (lf 138552693194836) (lf 14966579351) (lf 14966579351)) (lf 139100905906333) (lf 107598678058756990325784612) (lf 3506497))) (node (node (node (lf 1630343) (lf 12080021511) (lf 1630343) (lf 1630343)) (lf 15503532199) (lf 12175328519692063703106) (lf 69826438291503)) (node (node (lf 10134659219) (lf 102265856147496) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 121510599237781) (lf 1711436586065756268)) (node (node (lf 972861642219094152) (lf 16107700288) (lf 972861642219094152) (lf 972861642219094152)) (lf 103366241173652) (lf 121510330736797) (lf 3227927)) (node (node (lf 123705863954589) (lf 139654889193596) (lf 123705863954589) (lf 123705863954589)) (lf 12953575583) (lf 128108608413863) (lf 3342667))) (node (node (node (lf 1155085) (lf 15033171975) (lf 1155085) (lf 1155085)) (lf 128104447402149) (lf 6241755205) (lf 958563)) (node (node (lf 46732801155093) (lf 11543273516) (lf 46732801155093) (lf 46732801155093)) (lf 35737416605737) (lf 53332287332425) (lf 14093884494345342271550)) (node (node (lf 981886983952621714) (lf 1966275) (lf 981886983952621714) (lf 981886983952621714)) (lf 1405158271937314856) (lf 1843297) (lf 3490077)) (node (lf 87650737709102135901454371) (lf 1441187618644951072) (lf 132506789404841) (lf 3342687)))) (node (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (lf 55528088969221) (lf 55531042021381) (lf 59930565189677)) (node (node (lf 1433735) (lf 10201137176) (lf 1433735) (lf 1433735)) (lf 1053937981860438178) (lf 1958095) (lf 137454121795762)) (node (node (lf 117110136283269) (lf 123157382692916) (lf 117110136283269) (lf 117110136283269)) (lf 8855301943827497320592) (lf 16846135515) (lf 3195139)) (node (node (lf 4228112411) (lf 15435874383) (lf 4228112411) (lf 4228112411)) (lf 103916399665325) (lf 15369789603) (lf 3473717))) (node (node (node (lf 11074183301) (lf 3441023) (lf 11074183301) (lf 11074183301)) (lf 99517413499013) (lf 44535120437257) (lf 132507057627309)) (node (node (lf 11879456905) (lf 10469572636) (lf 11879456905) (lf 11879456905)) (lf 130304812916909) (lf 1744981) (lf 8523833435)) (node (node (lf 48930482233365) (lf 16107651130) (lf 48930482233365) (lf 48930482233365)) (lf 12550824083) (lf 68725718556749) (lf 3195149)) (node (node (lf 35736342749209) (lf 16107962464) (lf 35736342749209) (lf 35736342749209)) (lf 35738356244527) (lf 128108474179749) (lf 3227973))) (node (node (node (lf 22541666230281) (lf 12885426183) (lf 22541666230281) (lf 22541666230281)) (lf 1384489) (lf 1925325) (lf 132507192058031)) (node (node (lf 1220629) (lf 11274879016) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 990910679573217428) (lf 1711436585663037532)) (node (node (lf 32437673631771) (lf 1597512) (lf 32437673631771) (lf 32437673631771)) (lf 12819259559) (lf 9298167940976811344028) (lf 3408153)) (node (lf 123705863938201) (lf 140200551866543) (lf 1071984270166999206) (lf 3342673))) (node (node (node (lf 9887797121270329483268) (lf 15435874311) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1044931881915957412) (lf 7315496973) (lf 974947)) (node (node (lf 83418980840616371454885892) (lf 13892943916) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11215841098488869093392) (lf 15101272277) (lf 17114587327)) (node (node (lf 88521223397517) (lf 17047249022) (lf 88521223397517) (lf 88521223397517)) (lf 11585104751532957909018) (lf 53332689952801) (lf 3424547)) (node (lf 15235063971) (lf 1597507) (lf 15638241449) (lf 3490145)))) (node (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (lf 88255274378863047984037892) (lf 117111747289221) (lf 68726792233005)) (node (node (lf 1187857) (lf 123155503644696) (lf 1187857) (lf 1187857)) (lf 26941055082509) (lf 12396576851988690042896) (lf 7852564565)) (node (node (lf 1237015) (lf 138550545711156) (lf 1237015) (lf 1237015)) (lf 3557187619) (lf 9224371956933029675162) (lf 3285391)) (node (node (lf 6375858207) (lf 16912449615) (lf 6375858207) (lf 6375858207)) (lf 139100906021037) (lf 8634112179769926238370) (lf 3227961))) (node (node (node (lf 1105927) (lf 10200743943) (lf 1105927) (lf 1105927)) (lf 8412490009117514285188) (lf 99135164195684672269221896) (lf 139104127393965)) (node (node (lf 1204243) (lf 123155772080156) (lf 1204243) (lf 1204243)) (lf 8707709976289488486540) (lf 102762974726248130400632900) (lf 17114816747)) (node (node (lf 84628054144109948558278664) (lf 13087801408) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 11363716797751741530132) (lf 123709890978005) (lf 3244303)) (node (node (lf 35736342732817) (lf 16107995236) (lf 35736342732817) (lf 35736342732817)) (lf 69823350956063) (lf 1062975421309026468) (lf 3424585))) (node (node (node (lf 79790579942186610048679940) (lf 1597575) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 26940786647049) (lf 1925315) (lf 9372026984762097385646)) (node (node (lf 29139004465171) (lf 123156577386536) (lf 29139004465171) (lf 29139004465171)) (lf 12819226791) (lf 14564352151) (lf 2089087)) (node (node (lf 87421711769747) (lf 14228676692) (lf 87421711769747) (lf 87421711769747)) (lf 12752142486) (lf 69825498701915) (lf 3522841)) (node (lf 123705863905425) (lf 1581121) (lf 57731273498697) (lf 3424597))) (node (node (node (lf 95118293049477) (lf 16912449543) (lf 95118293049477) (lf 95118293049477)) (lf 1400875) (lf 13758931085) (lf 1007699)) (node (node (lf 99516339626131) (lf 126455380754476) (lf 99516339626131) (lf 99516339626131)) (lf 106114751783081) (lf 15101272217) (lf 2089185)) (node (node (lf 121508719763613) (lf 15033172040) (lf 121508719763613) (lf 121508719763613)) (lf 105015911211163) (lf 12986944728738332016672) (lf 3424553)) (node (lf 8338730055520019054755) (lf 811075) (lf 7449976939) (lf 3424613))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130626086710991 0x9ea22fc45f0031 0x272264c5ef049e 0xafa0e7c1db039e) (w 0x1e3a0edc39d06fe 0x1e4a1bfc73b103e 0x59c1c645ef904e 0x274e35986ce93a3)) (q (w 0x1f224eac7270f29 0x1422787191036 0x276606b835293af 0x1ec24edc8270fb9) (w 0x205c40047b18e5a 0x16ac4efc79713bb 0x1c6638d871893c3 0x208439e471b800a))) (q (q (w 0x278e002808d0e2e 0x5cc039815902ae 0x20743d549e582ea 0x27a60fb859e93cf) (w 0x201a4f5c12f06c1 0x209c41249ed9066 0x1b444f8c7a913df 0xfa24fac3e913e7)) (q (w 0x71c4fa49f793e2 0x27e618e833e93eb 0x20a24fdc72b0fc5 0x85419e49fd93aa) (w 0x280606b834e93ff 0x16ea501c6310b75 0x280a502c6310472 0x83419e4a038be6)))) (q (q (q (w 0x282629a857a940f 0x1d0a505c07d0139 0x1eec392c08d0e4a 0x1eee03e82c28e87) (w 0x18439d881f0e5d 0x20643444a0d811a 0x20660ef809c8d13 0x1b42507c20104f9)) (q (w 0x12c426b4a118a72 0x27ec3cc40fd81fa 0x285641387569427 0x12b42714a178f26) (w 0x1e6e396879a9433 0x1aa250dc4af0d2d 0xb8c32e4a1d89f2 0xd742ec85db0b32))) (q (q (w 0x1a5a50fc327049e 0x201c2e44a21895a 0x288e35e8696900f 0x2612512c32706bd) (w 0xdb41f64a278e0a 0x28ae41988309453 0x28b629881c10af5 0x139a517c5f70b75)) (q (w 0x108c26d4a318256 0x28d6095835e9467 0x40c1a74a37865e 0x13443544a39865a) (w 0x28f625684e69477 0x209451fc8270fe5 0x1aa2520c57b104b 0x16dc26c4a438a0a))))) (q (q (q (q (w 0x1fe43fb45b78d4e 0x291627c84d88fef 0x135a523c9f107dd 0x152c26b4a4989f2) (w 0x293620484d89497 0x1f1a527c4610ab1 0x113c39e8a519042 0x165c2de4a53811a)) (q (w 0x295e193834c94ab 0x239252cca2b0fe1 0x6252dc8d10e1a 0x1ffa493c92710aa) (w 0x12c406a47ff903a 0x21b44c6809c94bb 0x257e4af801894bf 0x1ea2530c6930b75))) (q (q (w 0x299619d8a638bde 0xc4647683111201 0xc441818307129d 0x160451f87dc8623) (w 0xcb407d834e947f 0x1e1e413878694cf 0x1d343b0c8210ec1 0x29ae195834c94d3)) (q (w 0x1ff2536c2230699 0xbfc04e47fd904e 0x20ac40b878894df 0x1dc639687708f13) (w 0x9ea538c7290f2d 0x272539c2ff049a 0x29de16b8a75834a 0xd8a53cc7f91059)))) (q (q (q (w 0x27253dc24d079a 0x277c2d743cb8796 0xd8253fc34114fb 0x20aa540c2490662) (w 0x1e243674a83902e 0x19fc36847898552 0x1b42543c4c7150b 0x18743674a898d66)) (q (w 0x1b0c1c74a8b8d5a 0x1a8435189a8951b 0x2a461d5834c951f 0x9f2549c3db06bd) (w 0x2a5e1168a95860e 0x2a661f78a630689 0x2a423b5c8270ed5 0x89c1a94827844e))) (q (q (w 0x2a6e2c985b89523 0x246254ec2dd0139 0x2a3e54789150d3e 0x2a7e351869d135d) (w 0x2a62550c2910575 0x284c2624aa38d3a 0x2a9e126809c954b 0x208a554c3c706bd)) (q (w 0xf541af4aab9456 0x2abe17c809c955b 0xe241c681a51539 0xf2a558c1a1153b) (w 0x12b426b43cb8792 0xa441c64ab38aa2 0xfbc3398a64956b 0x1cac3b74a659532)))))) (q (q (q (q (q (w 0x2a661e883868edf 0x113a55bc3970711 0x165c2dd4ab98f8e 0x2a661478a989577) (w 0x2740b083d30711 0x1a043684abd9532 0x20a43f18a86957f 0x1e543cc87270e56)) (q (w 0x1cae40e87de8e4f 0x1b4426387df9052 0x1c9c1a186810d0e 0x27c41f547278d3a) (w 0x9ea560c6d1150f 0xcf216cc2e105b2 0x19f434085af13be 0x19ec34086ea9587))) (q (q (w 0x2b1e35c8374958b 0x1bb637786750dd9 0x13cc19f86870989 0x14742b646ef81de) (w 0x23c0f341ab8356 0x207441441e183c2 0x147635686ce83cf 0xcf2564c8210e2d)) (q (w 0x1f142274acb863a 0x207c3da47158e2a 0x2723e2c41b0f8a 0x20cc3c843018602) (w 0x6cc1f448319062 0x159c25984e2959b 0x8d421185bc959f 0x2b4e05c809c95a3)))) (q (q (q (w 0xf143a088150f45 0xca41a64ad5811a 0x14640b64ad78722 0x2b6e34e833c95b3) (w 0x2b7619783c70711 0x2b7e35180ef0689 0x2b860e38a470d9d 0x1b3a545c6991515)) (q (w 0xf9a571c5ab0cfa 0x4ac1b04ae593e2 0x74e0e9881895cf 0x16f423e80310849) (w 0xd8240cc2790b76 0x8d440c4ae9864e 0xc74503481995a2 0x2bb64f3875895d7))) (q (q (w 0x2bc60a08aef87ca 0xb0a579c7f90eb9 0x1c7c3e54af58102 0x1f2e3f3871f889e) (w 0xd723f3c20f04d5 0x52413a4af78492 0x2be607784c48293 0x13cc57dc05d028d)) (q (w 0x2bfe2f989cc95fb 0x2bea580c7051399 0x103c2604afb837a 0x2c1620789889607) (w 0x1312581c4ef1605 0x2c0a583c5af0d06 0x2c2e0798b098a62 0x502586c5010d51))))) (q (q (q (q (w 0x992587c4f1038e 0x16242d44b118486 0x2c5650a87dc9627 0x2c5e3c088170eb5) (w 0x113a58cc1bb07d1 0x279c3bf47c98f92 0x2c6e13583ed13cf 0x16ea58ec0e915f5)) (q (w 0x8e41a94b1f8bce 0x1dfe40e877e9643 0xd72591c9e704d5 0x1ca43c04b25849e) (w 0x2c9e04082c08e53 0x51a594c115069d 0x47c1af4b2b942e 0x1cf639e808c965b))) (q (q (w 0x1d7a597c36912a5 0x20743ac472d8e5a 0x1d7653c875c8eb3 0xd323afc4f515f5) (w 0x2a0c4004afb8746 0x1602541c6cd1003 0xdfc0464b31837a 0xc2417d809c86ff)) (q (w 0x2cd62fb85bc9667 0x130a59bc5f91399 0x29c43c047df8fbe 0x29c634384c28f03) (w 0x1e4c3ee8b398682 0x1f762078b128f27 0x130a589c3690689 0x14bc2614b3b8cfe)))) (q (q (q (w 0x20042d54b3d8d36 0x1a0434286d5167f 0x1fd42c04b418d32 0xd4434a84d89687) (w 0x2b763628adc968b 0xd841af82df14e9 0x2be63518af894eb 0x2d1e0a38a17067d)) (q (w 0x2d260a28aed07dd 0x14bc0a38a150f25 0x1e4e34e84f101de 0x2856194839706a5) (w 0x2d2e27880ef168d 0x2d3619f8a170279 0x113a55fc673157d 0x39c5a347cf8f9e))) (q (q (w 0x2d4629a86d0969f 0xcfc5a9ca130985 0x2d2e3518b4a96ab 0x139c27484b30ad9) (w 0x2d662cd869696af 0xd72398c81b0e61 0x206c3db4b5b8dea 0x207c38980048f6f)) (q (w 0x2d7635686ea8e27 0xd0a5afc8290d99 0xa440ff4b61863a 0x88414882b896c7) (w 0x164c2ca866096cb 0x2da62ae84e496cf 0x79c3684b6b823e 0x215404e41e78f2a))))))) (q (q (q (q (q (q (w 0x2db60f3833e8f2b 0x2dbe33d867916a9 0x155e2ad84550aad 0x26fa2adc5930ba9) (w 0x19fc25f4b718c3a 0x29e436b4b738da2 0xf6c04e47e38fc6 0xc3c53743db87b2)) (q (w 0x86c10688e094df 0xf3c1e6809c94f3 0xf3e08f8362879b 0x145628a851309c5) (w 0x79a5bac6490dd1 0x9341ae41e78d5a 0x2de6095814c96ef 0xd7c1ae8129154d))) (q (q (w 0x125c24985da954f 0x1a0c25d85ae96f7 0x201e41988068977 0x145e28b85190711) (w 0xe125bec21511f9 0x1d021c2c38b0d1e 0x1f14227438b902a 0x1f1635686d08e83)) (q (w 0x2db634e80f316d9 0x23439d881f0ee5 0x2dfe25d84be8ee7 0x26fa5c0c6310b81) (w 0x8544504b83842a 0xa541c34b859112 0x2e261978b878d8a 0xcbc5c5c39d170d)))) (q (q (q (w 0x1e564968794971b 0xd6e025804d06b5 0x1e563ca809d065e 0x1b425c7c12b09d1) (w 0x29c419f47df8fbe 0x2e46098835e94e3 0x204a5c9c8290da1 0x113c32887c71042)) (q (w 0x1438c87628ca3 0x1b141c3471982b6 0x1f1e14883868ec7 0x2725cac15b06f5) (w 0x1a2217ec30d05fa 0x4bc1af46899066 0x29de05c8a76972f 0xaea3d0c8330f41))) (q (q (w 0x19413a42bb8526 0x1c5e38b80049733 0x1fa62278a510fd1 0xc8418f82130e35) (w 0x1be636186f894a3 0x1d325b6c53916d9 0x2323a6c0051592 0x2cec368438b8716)) (q (w 0x6ae24a81aa9593 0x1982216c4030859 0x101c2cf4661892e 0x27a620389e88b3f) (w 0x197232fc4970cbd 0x125c32c465d892e 0x109e20084268cb3 0x196a2b6c4950ad9))))) (q (q (q (q (w 0x13412a465b892e 0x128e24884a284ab 0x1b2035c04900d5 0x1004212406d8092) (w 0x209e1958826884b 0x2d9a37cc3d50df1 0x10c0914b67892e 0x10ae023842a8247)) (q (w 0x18202fc04100bd 0xfe420c40618082 0x158e24685628833 0x106a2b2c48d0ac9) (w 0x122424f441b87f2 0x194e2478652893f 0x912255c3fd0955 0x1141234245808a))) (q (q (w 0x91e1978a98808b 0x2a2254cc69d13f1 0x1a745b04b9b8d3a 0x2e7e197835e973b) (w 0x283225dc6710975 0x26455846718082 0x2ac63368ac2941b 0x2dba561c4ef1639)) (q (w 0x123c3284b1d8cd6 0x2af61978abc8ca3 0x2c1a377c6a30ddd 0x3440c4b078d3e) (w 0x1c8e39180049033 0x1238ec71d0009 0x1cfc04640058e42 0x23639d808c8e43)))) (q (q (q (w 0x332058c7450161 0x1ddc0f740cd8e8e 0x7be3ba81ee8e77 0x113a169c78d05a5) (w 0x1f6c255444f8f9a 0x12ae3ec84aa8e7f 0x332303c80d0c0d 0x20cc0f740cd9066)) (q (w 0x1d1640b87c083df 0x2c23a3c8171015 0x205c16940b1902e 0x181e40b860685a7) (w 0x1efa3bac7f90f85 0x207439d4777903a 0x1e2e3d9878a8e77 0x2323c1c7b30f05))) (q (q (w 0x208439b408d903e 0x1c5e41087168e6f 0x1ee23c6c8211571 0x206c3a447b39036) (w 0x1d3e40d874e8e93 0x12aa3cfc81b0f3d 0x205438e44ab9036 0x163f680048e3b)) (q (w 0x1cca227c7ed089d 0x1e943a947338f4a 0x1d9e3d287668ea7 0x1c8a3bec7a50ef9) (w 0x101c00c47238f4a 0x10062008018880f 0x62229c4530031 0xfdc00c4405880a)))))) (q (q (q (q (q (w 0x100e201801887ef 0x6222ec45d0031 0x256c00c47a590b6 0x1efe4ab80188f73) (w 0x623e0c8f10031 0x25dc00c47c391aa 0x1f664b380188f9b 0x623edc8b50031)) (q (w 0x243400c47ed92d6 0x202e49f80188ff3 0x62406c8950031 0x258c00c481592e6) (w 0x664b78018902f 0x118a00ac01508c5 0x5c231400d801a 0x118e42f8462802f))) (q (q (w 0x10ae24583fb0855 0x10b23dcc8690f71 0x21741fb442d8926 0x100e027840287ef) (w 0x118a01fc03f0f49 0x218c3df446390d2 0x1efe42687c08f4b 0x1f323e0c8490f85)) (q (w 0x21d43ec47c3910a 0x1f6642287da8f9b 0x257a3edc8790fd9 0x21443fc47ed90da) (w 0x202e42c880a8ff3 0x2052406c8411019 0x21c440b48159102 0x6643e8018902f)))) (q (q (q (w 0x2af240dc0951419 0x34120481d873a 0xae43128631002e 0x186c10f481f857e) (w 0x1c4c38d87790f92 0x1de620084da843f 0x34410c0150fd9 0x20ce4c68291052a)) (q (w 0xe32422c16b08b9 0x1b1c22e8845066e 0x213634a84da9093 0xe3242dc68d09b1) (w 0x1b1c424885d866a 0x5841c248498a32 0x1a2242fc3cb013a 0xc2442f48698b16))) (q (q (w 0x2f217dc39305f6 0x1b0c1c3430980ca 0xe1243ac32f07aa 0xe2244ac16107a6) (w 0x136a45ac6c7108a 0x1c6a46ac48108fa 0xf2478c31f0642 0x1172159c2b30562)) (q (w 0x2a32486c337066a 0x1a5a49fc32f07aa 0x2e1c00a49578b2a 0x1d8c00b495b866e) (w 0x4a45cf495f8522 0xf1c1c983f51666 0x1eee1ce87ba92c7 0x25844c7886f13c5))))) (q (q (q (q (w 0x25ae34684d692cf 0x25be1ce807d0571 0x25ce46c88d313c5 0x25de29a81c102e5) (w 0x1092506c21104d5 0x2a362de85bb08fa 0x10aa55cc5e90b26 0x2d0a3a1c48b0e86)) (q (w 0xa0c4f14abd8eb2 0x208600b88209687 0x2dbe00b80150fb1 0x2e1e00b8015124d) (w 0x27625d0c2ef07cd 0x2e8448049d98402 0xcb407f834e9747 0x625d3c817174b))) (q (q (w 0xebc48e8827174a 0xcac113834c9753 0x1a8c077833e9757 0x54006880a975b) (w 0x343fc4baf802e 0x130a5d8c017002a 0x543e64bb38952 0x2ede38289b6976b)) (q (w 0xbc617880710551 0x7ba5dcc05304cd 0x51a2c8c2850b22 0x294a5ddc057038a) (w 0x2e1a5dec55f0ac2 0x103c5834b87801a 0x16242e54b078bca 0x2f0627086a8977f)))) (q (q (q (w 0x2ef25e1c7051149 0x1f3a5e2c49d0936 0x16ba5e3c5230a5a 0x3d44eb4bc9881e) (w 0xb8432e4bcb81c6 0x16ea170c5d50bb2 0x9525e6c5930bd2 0x14c42614bcf85be)) (q (w 0x202a5e8c4f101d2 0x15b42714bd381fe 0x2ea44624bd58262 0x2bcc3d78b191746) (w 0xd3c06b803715fa 0x2474193836d14ae 0x2b0a5d1c9b7038e 0xfa446287ab0eb2))) (q (q (w 0xdb448e8ba3075a 0xeec4c289b7038e 0x1c1449b894f139a 0x2f0c38487070df6) (w 0x71c0dd88be9747 0x35c08f81429753 0x804121835106c2 0x2f5e193826b04d2)) (q (w 0x2ec25ecc2110b55 0x71c1f74bb19226 0x1e0c3968bd697b7 0x1d5c4ed8b0297bb) (w 0x1f844ee85ae97bf 0x2f7c5614be1881e 0x1f425efc0e90a62 0x16aa38ac49f0e2a)))))))) (q (q (q (q (q (q (q (w 0x1c825f1c5890bc2 0x29925f2c3bd077e 0x90c1e74be7841a 0x2f5427343cf876a) (w 0x2fa653183e897ab 0x2fae1dd89f9038e 0x273449b894f136e 0x1c2438386fb0e0a)) (q (w 0x2fb607786a306d6 0x2df23c0c78104d5 0x345b74b7d841a 0x27e41dd8be896df) (w 0x2b7c50b8afc97d3 0x2ebe4a28bae942f 0x27ec1a0868715f1 0x16bc40288030f36))) (q (q (w 0x2f0c5f68ba29007 0x2fb638289ac9747 0x20825f7c3bb1631 0x298c19e4821801a) (w 0x2e8e5d18bec97e3 0x1baa5f9c051028d 0x148c2614bf58786 0xdac5d64bf7894e)) (q (w 0x3fc40a4bf9863a 0x2fee1a781f1006e 0x26e25ebc05d17ad 0x1bf438589cf17d6) (w 0x1a8c077870d12a2 0x98a5f5c9cb06d6 0xea4121890305de 0xd441a783610402)))) (q (q (q (w 0x51406b88c7023e 0x1d643bf8afd1586 0xeec0e383e90f56 0x1bf438589cf1372) (w 0x261c279805d064e 0x1c344a88ac386da 0x24e44e58beb123e 0x2e8e5d189af114e)) (q (w 0x3400b80150f81 0x2ff638288e497d7 0x2ffe35180ef17d1 0x444600c23706a9) (w 0x2fae46d8bea9807 0x30165d18bfd11cd 0x81c2c684bb0d11 0x1ae42b08bf4980f))) (q (q (w 0xff41ff868897eb 0x123c24686e69813 0x64c0ca86ea9817 0x1314237841a981b) (w 0x1ed438b84a90986 0x48a20dc08d0e7a 0x1d36254846f8e9a 0x1ed60db819d0281)) (q (w 0x303e17683b707cd 0xfa2608c1230285 0x1312609c1b70772 0x6260ac3fd07f2) (w 0x12342bf4c1781fe 0x101c34b4c198912 0x18ec4df4c1b880a 0x11a423384c08c77))))) (q (q (q (q (w 0x307e193834e983b 0x308602180410289 0x2e82611c5230af5 0x4444064c258776) (w 0x7041f44c2781fe 0x15c0e181469853 0x84c38d8be49857 0x16aa616c31f0642)) (q (w 0x23c43e44c2f840e 0x30ce18e8bac9863 0x23f6480862d11f9 0x2ed231dc6350c75) (w 0x26543198017001a 0x5400c4633937e 0x2ed64ce8017001a 0x2ed261ac62d0c72))) (q (q (w 0x18ca31ac6350c7e 0x26344104633986a 0x30d60e383e89043 0x205261bc55d0dd5) (w 0x268400b800d002a 0x9ac0f582689873 0x30ee2cb85be83d7 0xd723f3c0530fcd)) (q (w 0x23bc5294c3d83e2 0x30ba61fc8f51096 0xfe425f4c2f8b1a 0x12342bc4c4187fa) (w 0x1742214c438912 0x3fc08888168887 0x1f2c29e4c45917e 0xfd45c88b328a7b)))) (q (q (q (w 0x26cc38189c28f97 0xea447d4c47937e 0xea44804c49917e 0x70c1f74c4b918a) (w 0x25845294c4d85ea 0x25b45294c4f90de 0x25d45294c5190f6 0x19343744c539106)) (q (w 0x1884227880e8c9b 0x31560918144901f 0x2bea62bc2f514a5 0x9442eb4afb8472) (w 0xef41f34c598b36 0xefc1f44c5b85da 0x317662d8a53036e 0x2e5634384a91729))) (q (q (w 0x317e42188b314a5 0x31863e4858d0e35 0xdda022c04504cd 0x1acc508418f831e) (w 0xb3c164826498c7 0x44407f87ec84cb 0x319629a88bc859f 0x63e1dc818f07d1)) (q (w 0x6460c8819d0af5 0x13120cecc4d18b9 0x164c5024c5d8952 0x230c07f87da98cf) (w 0x31ae1778ae098d3 0x12fa627c98f189d 0x1302636c8290e56 0x1b42637c8290e56)))))) (q (q (q (q (q (w 0x291c3684c7193de 0x1a6c29789f498e7 0x31d62788b3c93eb 0xd3c11b8227182d) (w 0x2f4a60bc32714ae 0x295c1a78037044e 0x1f825e9c3a9064e 0xc9c1a84c778e8a)) (q (w 0x14bc63786cc98f3 0xd4a63dc69b09e2 0x31a263ec3a901fe 0x1efa63fc8c30222) (w 0x1b42640c8ad174a 0x1a6c253852918da 0x3a40dd8afc9907 0x1d9c3e74c8586da))) (q (q (w 0xdd41bb860302b6 0x16a434184be990f 0x322e20785e51913 0xd3a646cb150285) (w 0x18745ec4c8f874a 0x324e4fe8b9a9923 0x31bc6314bf997f2 0x31be34d80e90a72)) (q (w 0x1f3c60382170e45 0x1a1c33c84a90976 0x320c25f861b0c2a 0x103c2f28b031916) (w 0x20a43ff872b1046 0x13bc297869b0da2 0x2fdc2058a528977 0x295a603c4ef0982)))) (q (q (q (w 0x98a645c2390752 0xd8463c82430402 0x5140a3811f01ae 0x20ac3674c95864e) (w 0x324430e8c9793ba 0x295c11382ce9933 0x326e19383a9069e 0x1002523ca470dad)) (q (w 0x28f264ec3310666 0x11ec4b54c9f8256 0xe4213485b90b6 0x15ea4b5c4d509ae) (w 0x2bcc3fb814116d6 0x1a7c10a88029943 0x1dc39b873c9007 0x328e0b98175032e))) (q (q (w 0xd02652c5c30bf5 0x200c3428683154a 0x200e34f836b042a 0x46a552c32f1551) (w 0x276c3774aa9806e 0xe5c1a64ca78bde 0xc02654c22d0652 0x7e414b43018626)) (q (w 0xcdc0b183888627 0x1f1e19a87c69957 0xc4a656ccab102a 0xd9c5f5431385b6) (w 0x13e450c4caf9762 0x32ce11985bc9963 0xda41f48a631865 0x32de4f886ce996b))))) (q (q (q (q (w 0x2d2e0e383691695 0x100265cc1b907d1 0x1a5426b4cbb8846 0x12c42db8a1c997b) (w 0x32fe11e822b124e 0x1762591cb2307dd 0xcac65d4cc18b26 0x32ee1a88b45065a)) (q (w 0x9a265fccbf18f1 0x8ec22f426993ce 0x1c1449b423b8452 0x241c34e89391987) (w 0x17cc49b4cbf997e 0x109c01d8c78998b 0x241c27c84d708f6 0x32fe65f89330d42))) (q (q (w 0x1b6e19386db069d 0x249a65fccbf1489 0x32fa663c2310446 0x80463c4cbf895a) (w 0x331666289329993 0x332e65f892f0d3e 0x32fc497869b1745 0x2982665cccb161a)) (q (w 0x17dc1aa83510db2 0x24cc66588cf0466 0x1a8c34f8939120e 0x298665f892f0d36) (w 0x1aa51dca3b0b81 0x32fe13b8279016e 0x16f2665c4ed0d51 0x24cc26885970456)))) (q (q (q (w 0x1a7434c892f120e 0x24e2666ca610d36 0x1aa46668ccf8e0a 0x15746584ccd926e) (w 0x24e434c8cc499a3 0x249a662cccd1986 0x33145308103022e 0x241c34e8cce924f)) (q (w 0x1a6c6674927924e 0x249e49b8927125e 0x502530c6890f21 0x33160dd84c3162a) (w 0x2c42401c0ef1005 0x17bc5d64b118e52 0x333e2f68936999b 0x130a514c1c71451))) (q (q (w 0x298c19f4cd393b6 0x8b41d58a5699ab 0x148c2968bca99af 0x2f2e10a8be28a47) (w 0x16c250bc0ef142d 0x327c4974be38d06 0x13b427a84ef111e 0x53a64fc42d1252)) (q (w 0x336608684d90062 0x135235bc6b714a5 0x80452b4cdb895a 0x337e0e483ee99bb) (w 0x176235bc6b50d6d 0x1cd403a4ce189c2 0x93c5744075811a 0xdb41b488cf120e))))))) (q (q (q (q (q (q (w 0x1cd62708501111e 0x2d5c34a81b11721 0x30d2574c4e909ce 0x28ac5ba4b5799aa) (w 0x338e34585ba99ab 0x2d12672c42d15d1 0x17cc52a4b45821e 0x339e40086d694ab)) (q (w 0x33a663c82010b56 0x23c4675cbe507d1 0xd1419e80eb026e 0x4dc38d8cea99db) (w 0x30341f4413781b6 0x19ec478872117ca 0x84c1028137067e 0x1e6c6268c5b19da))) (q (q (w 0x208c4178a2b0f62 0x303637b84e4826f 0x13b4675c5ed0d51 0x24dc3858931193e) (w 0x1bdc1af4c9f90aa 0x4ac51884e90d2a 0x24dc37e8ce499db 0x2154354812b199e)) (q (w 0x24da672c501125a 0x1aa2672cce50e16 0x17bc19e4cef89fa 0x1fca678c7a90d02) (w 0x1b2434b4cd399a6 0x33ce22a84570b36 0x20b263bcc770889 0x126c5294ca19942)))) (q (q (q (w 0x313432583bf19eb 0x1b9c5ae857f18b6 0x28ac3d587f50a12 0x1d543ac8bd50aba) (w 0x24bc0a284ad1432 0x2ba402e84bb023e 0x10b446789330d4a 0x333c2fc85f3126a)) (q (w 0x214c492892b0d52 0x71c64f892d10aa 0x3394447870b1262 0x24ec356870d1246) (w 0x330c49c89370dfa 0x37409149259252 0x17457e8933828a 0x24ce4998146999f))) (q (q (w 0x9ec49a82430b99 0x144219843d0992 0x1d3c66788cf1266 0x2bc37186e517ca) (w 0xfbc2c0857b05ce 0x27b43d8872d0fee 0xefc411882f105a 0x24bc29789f50da2)) (q (w 0x24ac49286a709f2 0x71c64f892710a6 0x3394447870b1262 0x24ec356870d1246) (w 0x330c49c89370dfa 0x4e426044339252 0x1cd4216443d886e 0x35c63c45cd90aa))))) (q (q (q (q (w 0x4bc09f8735998e 0x1cd42614853823e 0x214c27584a5096a 0x15ec2ae843d0b9a) (w 0x1cb439587f70b02 0x1b444178829105a 0x1aa427c892f0a5e 0xdb448388cf0bf2)) (q (w 0x1ab4494843306d2 0x248c498893b038e 0x24dc386870b0dfa 0x327c6618939124e) (w 0xf72219cce5111e 0x176a2e6c6f505c6 0x182c14c45db8be2 0x8bc03f82c30572))) (q (q (w 0xb401b82788e6b 0x215641286d090a7 0x24961f48aed0289 0x2d72493c79b0679) (w 0x290436849299456 0xd14528833e9257 0xef41df8a52926b 0x29461938c8e9483)) (q (w 0x8542d98ab1192d 0x16245f04c8f86ce 0x325e207880297c3 0x1b445d6867f16a5) (w 0x29c25a9c0ef157e 0x20bc414879b0e56 0x51a5a9c0ef16a6 0x14bc5a94abd957a)))) (q (q (q (w 0x23c406d833e993f 0x330e39e87210e2e 0xcf4663c0eb11e1 0x148426b4ccf9626) (w 0x2cac5894ce581ae 0x2cae1b480e70376 0x337a664c0d71991 0x17a43544cdf85ea)) (q (w 0x103c55884ba99ef 0x1f2267cc5e5042a 0x1b4436784750a4a 0x33f635886d099f7) (w 0x17dc3544cff8a4a 0x340e06b813c9a03 0x1c5a682c52914a5 0x292a683c0dd01da))) (q (q (w 0x81c4eb4d09822a 0x29642bd42078c2a 0x14bc2bd4a598dd6 0x34360e38d0b89e2) (w 0x339619f8ce50da1 0x343e29285330f19 0x276c2978a8518e9 0x200428e4a8593de)) (q (w 0x1fae3f585649a23 0x18643674d138e3e 0x12b45244d158d5e 0x345e173827a9493) (w 0x34661a8802d00d5 0x2bd268dc1cd0139 0x16642eb4d1d860e 0x76468d4d1f8caa)))))) (q (q (q (q (q (w 0x179e2f38c669a37 0x16ba633c20b0e35 0xcfa690c33d0d0a 0xb142e440df81be) (w 0x67c39042c58592 0xb1c2c0857b015e 0x102453e83448b93 0x29f626b84d501ae)) (q (w 0x33f2691c12902a1 0x13ec51e4cfd8a56 0x4a41b14d258256 0xc3c17f83cd013a) (w 0x31862c58c609a4f 0x149e293855f0af5 0x34a635786150d9d 0x85419080db0681))) (q (q (w 0x34b659d86cc9a57 0x4625aac6a316a9 0x29aa08cc015001a 0xb7c0ff4a6b8456) (w 0x1b1c61c4d2f85ba 0x13d40a34d318d7a 0x6845694d3380ba 0x2b4e2f886a88343)) (q (w 0x2ada45dc8bb16dd 0xc9c4f54ab78652 0x1942644b6f849e 0x287c04e8c1b0602) (w 0x1bd4171868b0b36 0x2dbc27085db0bb2 0xd841ae804b035a 0x1aa41278b7b064e)))) (q (q (q (w 0x19404e4a1f8be2 0xd7460d81ad05c6 0x1a2c349859b06c2 0x17c45bd85db0bb2) (w 0xcfa171c049049e 0x2f4448a836901ce 0x225c58588a096df 0x19e45b7888d113a)) (q (w 0x28ac2f789db0dd2 0x7041f587a70f52 0x32d25b7ca8f129e 0x25244d389171752) (w 0x2c2c4904d35913e 0x34de4e189891362 0x276c69b86b916dd 0x253c0e083eb0f52))) (q (q (w 0x22f45a588ae96df 0x34d45b788871162 0x9dc1e682e70cca 0x1bd440c802f00ca) (w 0x175c20184330c92 0xc6c198832f076a 0x13841b083630d26 0x2dec028804905c6)) (q (w 0x140427c8a1f049e 0x287e2f886a909fa 0x8d411284030bb1 0x1a4c1b04b6f8b26) (w 0x17c42ed85d709c2 0x1bd432e45db849e 0x1bd6349859906ba 0x1734117808f062d))))) (q (q (q (q (w 0xcc419783f30806 0x1764270836106c6 0xb64332824f0dea 0x93c50f827904f6) (w 0xb662f886a90bb6 0xb644f5c33313d5 0xda41f442d9849e 0x2d463568b50943f)) (q (w 0x9ea5bdc5351255 0x174437a82e30cca 0x22722e8c24f0be2 0x9e269ac0f301ce) (w 0x90205bc277016e 0x325a69bc0090026 0x100a64bc4f30bca 0x20a45644d398662))) (q (q (w 0x34ee3cc89d513f6 0x34f61b3836b1121 0x34f446883691111 0x350629786d09a7f) (w 0x5426a1c5cf0859 0x5426a2c14d005a 0x9441b04d4780da 0xdb46994d498662)) (q (w 0x1aec1bb4d4b838e 0xe2c3b28a5302b6 0xff41fc84c68d77 0x353e06b8c7a9a9b) (w 0x202a6a8c75d027d 0x25126a9c7f906d2 0xd526aac91306d2 0x1a6c6314d578752)))) (q (q (q (w 0x35661b4895098c7 0x26b2632c0ff18c9 0x35764a38d5b8e1a 0x357e4a4870d136d) (w 0x1c046b0c70d1399 0x2cbe59789209ac7 0x253c6b2c3691239 0x334e669857a9acf)) (q (w 0x222a6b4c5610dd5 0x8cc11688a11516 0x339e2978ce69ad7 0x9ea6b6c369128d) (w 0xa5a6b7c049009a 0x40c2004d7185ba 0x626b9c4d709aa 0x346a6bac80b0e1a))) (q (q (w 0x2462172c3f505ca 0xd0a6bbc69d0d32 0x25321a1c6a31a76 0x26fa6bcc9c50e1a) (w 0x253a6bdc94b0e1a 0x253a6bec70b0e1e 0x35fe6b189530dfa 0x36064a7870512a1)) (q (w 0x1c346c1c7091395 0xd0a6c0cd811b0b 0x346c1fa4d878d0e 0x2fb44d74d89872a) (w 0x272c37d89cc97db 0x1c1437e89ce9b17 0x1a6c3ef4d8d9b16 0x1b4429a88868fbf))))))))) (q (q (q (q (q (q (q (q (w 0x24aa6c7c351022a 0x2edc4dc4d9187c6 0x365611883549b27 0x1af4194839b0711) (w 0x3a429c87de9b2f 0x14e43f184c29b33 0xd3a3f1c69b01d2 0x4446ca4d9b8732)) (q (w 0x29b61958a6c9b2b 0x367611182310f85 0x334a6cfc6b30865 0x1ba2669c1c10a62) (w 0x368635283bd0c9e 0x368e48c83691295 0x217c0d38add052d 0x3624181830f013a))) (q (q (w 0xd7c1ae824d0492 0xc0e19783c7072a 0xd841cac1ad0b99 0x173612785d706ba) (w 0x175e48d83691299 0xd0e077852f0685 0xd0a42fcd6d1229 0x1f7a1a1c4f1063a)) (q (w 0x35b60778add9b0e 0x16e26c3c24f06c1 0x276c57c4d898c26 0xda44a44da58812) (w 0x19b43694da7922e 0x1a4426d46d38dae 0x2bda36bcad10226 0x8bc13e4af78662)))) (q (q (q (w 0x35926d4c30500ca 0x183434b4d658dfa 0xd7c12684df0cb6 0xf5419786f906ba) (w 0x1b7c6bf465b8d86 0x9dc017827a9b57 0x35966b28daa9b5b 0x36ae4a08369121d)) (q (w 0xd42673cce70fb9 0x2c0c2d780d70402 0x1624207872b0ffe 0x2a242194daf8bbe) (w 0x1fd4686855d0cb6 0x1bf42e18daf1052 0x36c62978699064e 0x27141278b5b0bb5))) (q (q (w 0x1b7c6bf8d8d1b62 0x1bf44c286ff136e 0x13e44d64b5b864e 0x2d6e37e86a916b6) (w 0x92457b80b707b5 0x196c15b83b29b63 0xe416c827d0b82 0x1c0437d8111005a)) (q (w 0xd441a686a90dfa 0x10b215bc3270466 0x12d407f84eb05b2 0x36c415b8019025e) (w 0x2a143f98d0d0aba 0x35c27c89ad0d36 0x2d6c4df823306a2 0x26dc43e899d064e))))) (q (q (q (q (w 0x1bf436f8d8d1afe 0xade6b286a90dfe 0xf6612683d906b9 0xc5e13b80b7062d) (w 0x14d42c088250da5 0x3fc1a8465b837a 0x1bdc50c4825865a 0x40c08b801915ee)) (q (w 0x10cc654890096b7 0x1b4436986b316e2 0x26b42978daf1052 0xc9c3538c7916b6) (w 0x17c44e286ff136e 0x17dc37e89bf0d32 0x625adc6df1b1a 0x88c1188361025e))) (q (q (w 0x26142168b5b04de 0xc9c2f886fd10fa 0x12c026836084df 0x9be13782b696b7) (w 0x3c00380111aa5 0x35666ac891e856f 0x136426b847b084d 0x9be1378d649b63)) (q (w 0x326b2cd9f0d9d 0x16546cfc54f0a8a 0x1b5e56884230dae 0x3402568c4f91b61) (w 0x27bc5b94db389f2 0x8c42024b7393b6 0x1a541a84db58446 0x22926dbc4b11b6a)))) (q (q (q (w 0x339a137c6fd04de 0x1a7c3ee4ce78d32 0x1cac3ff8c888fbb 0xd8a644c6d51052) (w 0x2c0a6dcc04b009a 0xe646b24dbb98ee 0x14bc2ef8c889acb 0x175c42f86ad081e)) (q (w 0x35646d58da31b4e 0x4d46dd4dbd965e 0x111209ac40f0276 0x276c3bb8b030272) (w 0x4d42c087f30fea 0x217c207852f0bbe 0x36ac6d18da70bae 0x355444d41359ab2))) (q (q (w 0x2e440d884ea8273 0x4ee21683010262 0xd7215bc2b71081 0x9e20d6c361035a) (w 0x104c4eb4d199a32 0x13e42124d55881a 0x18bc2de827d0062 0x8cc5e685930cce)) (q (w 0x228a6ddc5f90d52 0x4bc6d78361049e 0x8c4119880d1142 0x228a6dfc3270446) (w 0x1e343748dc18c96 0x228420586791b76 0x2c0c2608b3d17ee 0x1cac6df8c7901ae)))))) (q (q (q (q (q (w 0x1a6c29786d11052 0x224c44c84f9113a 0x1ab4385889f112e 0x1aa42768705114e) (w 0x4c404e4dbb8bf2 0x28941ae809f049a 0x20fc44c83b517ca 0x36fe193889b1082)) (q (w 0x370e34c8d2919f5 0x1b446c7852f1139 0x371627c889c9b1f 0x27bc6b58d8f0d36) (w 0x1e7c6df8dbb106a 0xc9c1b886a90f3a 0x22442fc82570672 0x1ab4385889f0e1a))) (q (q (w 0x9bc4548705114e 0xe740b1818886e3 0x14bc50e889c8f3f 0x1c2c44f85f90da2) (w 0x1a7413788a90d5a 0x1c144538371111a 0x22845b385b89ad7 0x102420785db0cae)) (q (w 0x19e435284bf1146 0x2d9e2fc86a91152 0x363e24e81c90b01 0x2c922edc5db0d51) (w 0x1a9421988a3065e 0x1bb437383b50776 0x1a942ed88a29b77 0x24ac1f18dbf8dd6)))) (q (q (q (w 0x14942af8dbb0c92 0x224413788a90d5a 0xdc4446869d0e1a 0x208c5158705114e) (w 0x1c2c44f8ccb1ad6 0x19246df4dc78bf2 0x93c6e04dbf9b76 0x14cc24e835d14a6)) (q (w 0x10cc2bd857f065e 0xeec1df83e3077a 0x22646dd8dbf076a 0x1c344488893107e) (w 0x22a438288a70d5a 0x1fdc4118a2b04de 0x227c6658d6b105a 0x371c2fc88970e16))) (q (q (w 0x177c2c48bc89b77 0x9f410082351142 0x20346588065113a 0xc0404e88a3085a) (w 0x2e44127824d025e 0x10cc197835d06be 0x17e41da83bb15ee 0x36fe44b889b1082)) (q (w 0x14bc6c78cf50b01 0x32c4374889d0c96 0x228c21686a51b42 0x224c420883f1132) (w 0x2d9a67ac6ad112e 0x2d9e2fc8ccb0a5e 0x17c21f85c50889 0x301c397840b01ea))))) (q (q (q (q (w 0x192c2bb808d14a6 0x176c4518cf51b42 0x20fc44c82570c92 0x157434e86ad1126) (w 0x22742978d8f0ac2 0x17e44b8ccb143a 0x2d9c45186630bb5 0x227402f86e90d4a)) (q (w 0x36ec2ae8dbf143a 0x1cac3ff87f71b8e 0x20a44168a2b0eee 0x223434e8d6b1046) (w 0x229c44f86ad06e2 0x9bc44b88a91122 0x1c2c382870d0bf2 0xdc607787de80bf))) (q (q (w 0xd8409784e105c5 0xb8e12783270d52 0x23ac2078c6d1515 0x1fe45b782211b46) (w 0xb8c4f584f30d36 0x93c2648277005e 0x13cc33c83710bf2 0x4bc3ed42e38d5a)) (q (w 0x9ec1b0802f0446 0x9f213dc32704ee 0x10fe63c8371805a 0x1a5c25a87db1b6a) (w 0x924330860f0c1a 0x175c193827b049a 0x17e43328d6f05c6 0x8c421f427b8d4a)))) (q (q (q (w 0x12d409784ea85c7 0x31e46cc8c7e887f 0x3462222c7db0462 0x2de1118249016e) (w 0xc9c216843f088a 0x9ec2ed85d710f2 0x1ba42ae86790d4a 0x1c342fc826f0dda)) (q (w 0x9ee02f84f30d5a 0xb8a05bc327016d 0x11143ed84a50276 0x266443c8327016e) (w 0x17c38685f90bae 0xb8c1738ac08277 0x36bc65987cc888b 0x101c20086d11052))) (q (q (w 0x1114264c52f0d36 0x2d6c297869b038e 0x187c6a74577864e 0x1e3463c83110816) (w 0x35d43ce823105c6 0xce42bb893d06de 0x102c260436f84ae 0x12a438d872b0f92)) (q (w 0x1b443ef82091052 0x3bc279869b1ada 0x9f40188b808aef 0x23b45e2822f026a) (w 0x215c48485770622 0x14bc27986ad127a 0x160209ac01b0abe 0x242c4278bc510aa))))))) (q (q (q (q (q (q (w 0x354c09a8369038e 0x1c2c38285f906de 0x14bc27986ad0d36 0x187464441358abe) (w 0x35b4475840f0bbe 0x80411282211b46 0x1a6c09c830104ee 0x6b405b801109e6)) (q (w 0x1bac09a83310492 0x4ec352864f0c96 0x13cc3568a1d0e1a 0x19242ed848f00be) (w 0x4d62fc852f04f6 0x35e42eb8cd318d1 0x35433c86a501ae 0x13ac2ae81ab0dd6))) (q (q (w 0xccc25a812f085a 0x4d4004800f0026 0x9bc13d86490bb6 0x1a6c385870d0bf2) (w 0x14bc02f84f30d5a 0xc466388834826b 0x1ab434d852f026a 0x31e40dd8c44826b)) (q (w 0x10fc40b8231088a 0x26d435286eb0aba 0x9ec32485db085a 0x1a6c36888231456) (w 0x17e405b88710d5a 0x357c386805f1b4e 0xf7213dc70b026a 0x354126836f8352)))) (q (q (q (w 0x12d4097836106be 0xd3c1188399102e 0x14e445f8c4518f2 0x369c19380b704f6) (w 0x1c342fc826f026a 0x296209ac05f0e16 0x260c21f86a50aba 0x4bc1b0824f085a)) (q (w 0x71c05b84450f4a 0x250419384f10a5e 0x4d44318dab12fe 0x17c385870d0bf2) (w 0xb8a09ac6ad0d36 0x25ec3d2827b8602 0x11161938b5b0bf2 0x17044148daf1329))) (q (q (w 0x199c18080390da2 0x17e411882e318f2 0x14bc1938b5b0d36 0xc9c5ad85f90992) (w 0x264413d88168993 0x93c09d84450992 0xd745c8812f09da 0xc9c51286a916b6)) (q (w 0x2bdc356870b0bf2 0x36f209dc135076a 0x35b46d188eb0c3a 0x36a413e8201046a) (w 0x934180809d00ca 0x1a6c1ae8b91049e 0x14bc6d584f5076a 0x10242de427b9b4e))))) (q (q (q (q (w 0x1cac58184c11296 0x3bc1a188290402 0x10cc1dd89090da2 0x1ab434d8693065e) (w 0x354a222c52f09ea 0x11141af827b025e 0x4e415b8da71b56 0x4d41da8af70276)) (q (w 0x1c14386826f0d5a 0x17e450e805f0e16 0x1fcc06b8a84826b 0x15740d58d0d01aa) (w 0xd84127842d087e 0x1a6c3e184b5025e 0xeca09cc9bb110a 0xc040888b9107a6))) (q (q (w 0xb8c52b8c79060e 0x2dc09c813b8462 0x26944428953064e 0x17e41378135165e) (w 0x17c38587050e1a 0xc9c2fc813a826b 0x19b433f8cd28273 0x3fc463853114b2)) (q (w 0x15740d580d501ae 0x10b44e3843f0d4a 0xd841af824f076a 0x4e440a84b5025e) (w 0x13d405b8327038e 0x35644a888811342 0x4d44e78d93130e 0x1c1438685f904de)))) (q (q (q (w 0x35209ac05f0e16 0x15740d58a5918ca 0x10b44d5843f0d4a 0xd841af824f076a) (w 0x4e43f684b5025e 0x71c27a8327016e 0x21b44c6885f0d5a 0x26c45f68d5d134e)) (q (w 0x9bc50e813512fa 0x1c2c382870d0bf2 0x115c213405f80be 0x4d62ef8bbe816f) (w 0x14c451f80e91611 0x144c4b54139837a 0x4ee6588bd508aa 0x13e42fb85f1085a))) (q (q (w 0x9f213dca1d095a 0x111618782b780ca 0x12fa264c3f306c5 0x33c203457798ee) (w 0x171626a84d70072 0xcbc12683d106b9 0xf345c8809c87a3 0x2440358a728baf)) (q (w 0xa6614c82bc80d7 0x183634e81bd16f5 0xbfc035802f04ed 0x13aa035ca73049a) (w 0x36b217fc69506b2 0x13246b7464f87e6 0x286a264c04b10b2 0x16d42118661993a)))))) (q (q (q (q (q (w 0x32c45ea84d50a36 0x198e50e84f9095a 0x198c397c51317a9 0x17ac66046639962) (w 0x1f6e1178b988f3b 0x21661e3832f06b9 0x118445a8d710719 0x5ac19b80130012)) (q (w 0xcec339834482d7 0x12140bc816c8677 0xaac1588389017a 0x2401d802f055e) (w 0x177c2d5402f80f6 0x6c3e1407b8b12 0x5e63518c9e817b 0x543e142ab89e2))) (q (q (w 0x16ba157c9a5002e 0xd163508413043a 0x218e29f8547002d 0x2932436c2950719) (w 0x8c41a8487981ae 0x90c09a48b58216 0x293629c8cc4947f 0x98e0a28b1704c5)) (q (w 0xabe4d2800d055d 0x10b215dc2290575 0x1b14698442d809e 0x2b060268d4294e7) (w 0x23f258bc92d170d 0x18ac31a463b8c76 0x23f60838c268c6b 0x357a167c115059d)))) (q (q (q (w 0x23c40d4b2f9afa 0x11e02387429037 0x2c7a3a1c32d18f9 0x177c3ee4b1f8b26) (w 0x2d9e34c8d288fbb 0x5aa3edc3050fb5 0x18a415d416b8d8e 0x164619185908577)) (q (w 0x31325c3c36d1855 0x1ac46414b9986da 0x309e34c8c90977f 0x347260bc3a9182d) (w 0x17ac5b74c2b8c6e 0x31361b58d2a96df 0x257a53acb5b14e9 0x211c4b9495f866a))) (q (q (w 0x317e45c8c5e92e7 0x31425ffc36917fd 0x268c6294c519336 0x1d36021874c98a7) (w 0x2a12632c39d1959 0x2c39a4a858d36 0x285e1b58a168e6b 0x4e221dc43b0879)) (q (w 0x1a6c69d413989e6 0x2dce34d8b72887b 0x2ef22e2c6910b89 0x1a6464c4bbd891a) (w 0x2d4e34d8b5298d3 0x2f1263bc5df19cd 0x1a8c59c4bc5891a 0x31f61fc8d549673))))) (q (q (q (q (w 0x2d5a5cac67f1729 0x1a746474b5786d2 0x172660c85c898ff 0x33a2526c69b1499) (w 0x1a7c6d74c838d32 0x6761b6819c9913 0x3392603cd4d180d 0x305420d4c8f8d3a)) (q (w 0x5ae007816a8837 0x176a648c3691865 0x1a8462645db8be2 0x2f2e3508bca989b) (w 0x2e523a6c3fd0e99 0x3a45264b95894e 0x189432a8610949b 0x189461c4655852a))) (q (q (w 0x27642d74c998c6e 0x1a7c3f28805098a 0x270464b8986900b 0x179450649d9935e) (w 0x135c6cf8db0941b 0x166c1108b62993f 0x365440a4b63866a 0x72a656cba514da)) (q (w 0x188c61c41cb8ee6 0x81438d47738c5e 0x41c6cd4c398426 0x117c22e86c89967) (w 0xb741ee4cc19836 0xb760d6835d03fe 0x17641988bc106c1 0x2f062f6825103ee)))) (q (q (q (w 0x2c4c19e8cc71b85 0x331634c85ef13de 0x1b4430d852514a5 0x332e3568b670a3a) (w 0x2bd4017c4a1005d 0xa4441987ed0c6e 0x2074655838702ce 0x6341ad839d0712)) (q (w 0x2b5418d88bd0d86 0x2b2c19e8d35125e 0x26344c5886b1626 0x8541da836d0266) (w 0xbc3f64ce59362 0x59c3dd82911066 0xe2440e8cab070e 0xcbc361839d06b6))) (q (q (w 0x294c0c683b9125e 0x186c29a8525117a 0x2d9c36786d10c26 0x23e467289d51052) (w 0xb9c17682ef135a 0x33143d48bdb1732 0x25744c6898b10d6 0x85434e83b506da)) (q (w 0xbc41048339362 0xbe1478a5f052a 0x297e29a8d3502e5 0xa4469b802f0fd9) (w 0xbc31b8af4805f 0xe1c1c481671042 0x297c45e839d171a 0xed40c68197065e)))))))) (q (q (q (q (q (q (q (w 0x14cc369402f8672 0xbc529818d8c36 0xbb417789ad11f2 0x20a45ed8b9905ce) (w 0x1e644ea876f0f56 0x1abc358833d125e 0x21ac34086ab0d66 0x71c099895d1316)) (q (w 0x168434e836d04ae 0x1e6c667402f842a 0x2e643908ccb105e 0x20cc3d483bd077e) (w 0x21ac10a802f198a 0x1a741b6895d1316 0x20ce34e8cce805f 0x14c07581230279))) (q (q (w 0x1712000c36b0002 0x286c289838f03fa 0x2f5402581ab0d8e 0xcbc2568a3d1962) (w 0x1a7409b86d0871f 0x259443989c111c2 0x1e9a497c8a11326 0x48a494cc351252)) (q (w 0x1d8a52fc38b0ea2 0x59c1c447638c16 0x1b1442e4af58d8e 0x333e4ed8b3890bb) (w 0x33960e280570289 0x339e37582d10dcd 0x23c2674c52f0981 0x14bc5fc4cf58432)))) (q (q (q (w 0x346606b8a4897f3 0x2eca1e4c3c90709 0x3bc2614d1d81ba 0x1b1c4868ab49a53) (w 0x23c2486c39d02ce 0xbd45f280f181e2 0xfbc1f4833b067a 0x115c5274ab586ce)) (q (w 0x34ae194834e949f 0x17bc4f78abf067d 0x1bf44df4d318d3a 0x1bfc4374d359386) (w 0x6ec5324d379106 0x1e0419d4d3b81ce 0xdb448e898500ba 0x17944c24781914a))) (q (q (w 0x23943c08d43937e 0xb9c17e8b33129e 0x2c9c15f82010442 0x45426a847d083a) (w 0x2040b080d70212 0x257c1c2885b0a9e 0x2c486839d0f8e 0x1a5a084c2910022)) (q (w 0x7dc53b81870702 0x11ec23f8b27057e 0x44005842708fa 0xe06148839d066a) (w 0x153c0bd885d002d 0xe746d8838109aa 0xa44008800b121a 0x18a400b417b8212))))) (q (q (q (q (w 0x8a426a85bf0a9e 0x6a450543818b2e 0x5c314885d0582 0x165c6978381083a) (w 0xcd4084817b0452 0x44005890d073a 0x17844e2417b8522 0x5a1c0c8e5137e)) (q (w 0x18dc40f45bf8c7a 0x18ac00b4781857e 0x6a404e462b8c7e 0x5c2ce885d1a5e) (w 0x8845b2896f0102 0x2c486839d066a 0x207240fc2910022 0x20403e80170d8a))) (q (q (w 0x216e008800b121a 0x5ea2dfc6290b7d 0x1e024b7c4ad09f2 0x2c48682fd103e) (w 0xe340d4885b0022 0xcd4148839d070e 0x8a42df82c0903f 0x23945c1891c9417)) (q (w 0x2d941828aae9a5f 0x92c5b14aaf8022 0x1ab44f983e68497 0x89c1604b63939a) (w 0x26fc35e8635103e 0xa4442d8a0b1382 0xe74008800b121a 0x2d963158c98903f)))) (q (q (q (w 0x22946a6cc971309 0x23946a9cae71a9f 0x25bc40f89ad123a 0x88419a822703e2) (w 0xa4442d839d0582 0x197e43a865e903f 0x243440f862b1395 0x1e42315c00b0022)) (q (w 0x225417e481f99aa 0x18ac5b282bf19ab 0x44005890d073a 0x3352315c85b0522) (w 0x2d961488011073a 0xcd44d68d531239 0x216c11382bf16ca 0x2d964b7839d0522))) (q (q (w 0x20a43cd872b1671 0x14bc27886cd105e 0x2b9c08e4cd581de 0x216c4b780130316) (w 0x166c12881ff044e 0xe740058291066a 0x235c20787269aab 0x26b2393c8e111ba)) (q (w 0x1c9c6a9c9bf1aa6 0x25bc31585210402 0x9440ff82270f02 0x282c6aa83350b36) (w 0x2c486829110b6 0x1c9e125839d0022 0x9440ff82271239 0x355614883350b36)))))) (q (q (q (q (q (w 0x89c12587811aa6 0xcd42cd825103fe 0x24341488a0b12de 0x216c1ce80110016) (w 0x237407788889aa7 0x2b9c6aa87271aa6 0x7fc113878112de 0x216c12582510b36)) (q (w 0x44005890d0522 0x2602393c335073a 0x23946a788a1142e 0x9440ff82011aaa) (w 0x92c14883350b36 0xcd41288ae7135a 0x282c3c087270366 0x44005890d10b6))) (q (q (w 0x89c1ce824b12de 0xa442cd825103fe 0x2d944df4727866a 0x216c505824b11ca) (w 0x7fc15a800b121a 0xbf419a859b04a2 0xa4444a80110e4e 0x20a4571424b873a)) (q (w 0xad63cb89d513ba 0xae40ff82d50631 0x26f410a891a85ab 0x1c9e60b891c8633) (w 0x20a428e478186ce 0x2f2c43a87ff139a 0x305c48e824b138a 0x282c4df86990c26)))) (q (q (q (w 0x58455788e50c56 0xe7442d829110ba 0x2c48680170c4a 0x92c32f46258022) (w 0xafc30882fd05ae 0x217436281610c4a 0x216c00b895f0b3a 0x44005890d0522)) (q (w 0x7c417242d7873a 0x216c00882fb0572 0xb961e38291073a 0x273448e8d111795) (w 0x184647289bf138a 0xcf419d80f511e1 0x1f241f387a90bde 0x24745b186150a52))) (q (q (w 0x21ec4b689bf135a 0x253c54787811336 0x184430982bf05ce 0xe745478d2f11ca) (w 0x282c32c82e51756 0x25bc008800b121a 0xb5c23284570c56 0xa4444a8aaf10ea)) (q (w 0xafa308c39d10b6 0x26da17ec2fd0c6e 0x26b448e88a50556 0xcd461e82b88c4b) (w 0x225417e8611076a 0x44148885b05ae 0x3bc450465f873a 0x12f44d6485d9352))))) (q (q (q (q (w 0x1b44342885d0b5e 0x17bc3fe89ef067a 0x247455183ef0f52 0x62a25eca8f129e) (w 0x4c08e84bd0366 0x29c68244bd8016 0x20a430a826b0da2 0x1e5c4ea82b50e52)) (q (w 0x6cc0c580d70676 0x75c6e189b6814f 0x1ea40c5871b13de 0x2c8c06b801f01c6) (w 0x12f40538aa307de 0x24743c083bd077e 0x25b44df89ad139a 0x2a3c0f4899b10f6))) (q (q (w 0xb9c1c088e5129e 0x62c51b811c803f 0xb0416a84810172 0x1a2c19a80130402) (w 0xb9430883b50f8e 0x197c4b784570cb2 0x225455782d705fa 0xe74005885b10ea)) (q (w 0xb02053c0110522 0x29c00f8481187a 0x2abc232896f066a 0x1aac005890d1416) (w 0x197c30883b50f8e 0xbf422b865905ca 0x4442d82d7112a 0x18ac1ce829110ea)))) (q (q (q (w 0x29e0cd8140803f 0x7e1ce8bab003d 0x27c454540b98496 0x89451742d587ce) (w 0x7ee0fd835c85af 0x2b2a16bc59705ad 0xb9610a8bcb13be 0x1ffc2d585e512f5)) (q (w 0x85436782fd9052 0x1a6446d8a571226 0x25ea25ec9a50d5a 0xe6c53646118fba) (w 0x197e382899c8cb3 0x191c2fa866704ed 0x1ee22fac45b08a2 0x17d4112823513d6))) (q (q (w 0x116c228865f0c8e 0x10fc3dc4225933a 0x12540f882350beb 0x125421f47818926) (w 0x2cb40a2485b8926 0x21d60288d0109da 0x71c61a8693076a 0xc444d805f0b7a)) (q (w 0x216c12487b900ce 0x1ec4396878104fa 0x199c385882f1322 0x17e4309869d0a3a) (w 0x1b2c32386fd134a 0x1ee23c0c45b08a2 0x92433382e310b6 0x125c2ad42e38bf2))))))) (q (q (q (q (q (q (w 0xb8c489455b8926 0xb8e38689450f02 0xb8c333c7051341 0x32ea112c225133a) (w 0xbcc52942e3821e 0x89611288da8f03 0x1ab458b86f91349 0x125422884970d66)) (q (w 0x17d237cc45908b6 0x125413b8dad0442 0x88618385f90926 0x26322facb0d00bd) (w 0x93c4cc8a1d0c22 0x1a6428e88290ffe 0x17e437e89a50442 0x18c431a8c99132a))) (q (q (w 0x267422c88db044a 0x32c44c642218c26 0x26644bd87dd044b 0x184624984950bda) (w 0xdb43dccb0d1135 0x7041dd83e910b7 0xea41cb88bb125a 0x225622c845b08a2)) (q (w 0xe7445d81c11569 0x32bc10a8acb0866 0x1c344a288951226 0x1ec43cd87ff0c22) (w 0x114428e882f1052 0x2194243845908b6 0x184634c825712b2 0x264244ac2f507d5)))) (q (q (q (w 0x1846308890d8e16 0x18444afc6fd1349 0x184622c8c990c26 0x1a642978a830fb9) (w 0x124c24a8225121a 0x184c4bd895f0d5a 0x1a6417e851c921b 0x17542c384bd0402)) (q (w 0x1b7c48689990bda 0x18d464c861112be 0x26742498459092e 0xbf611082570c26) (w 0x1a5a25ec5011135 0x1c1432344df89be 0x116c22885a105fa 0x165c26f42fd933a))) (q (q (w 0xc9c512835d04aa 0x137e2ad809b0d52 0x32bc34e8ae50a39 0xf741dd84df1226) (w 0x116c228892d0d92 0x251422c809b0132 0x8c4f14587934a 0xefc0e4831f0642)) (q (w 0xf9c1f78adb0676 0x28ac3d8879b1b42 0x14743c48823105e 0x244c657869d041a) (w 0x121c22c845b08a2 0xbbc12b895910ca 0xfbc0e088ba8047 0x20bc44d87b11966))))) (q (q (q (q (w 0x116c228851d15c2 0x1a6c11245d588b2 0x175624984950baa 0x1aa42ea836d0979) (w 0x26942c3832f0046 0xbbc38586fd1322 0x95c37c870d128a 0x17cc2ad899911ee)) (q (w 0x265431986310ee6 0x267422c845b05fa 0x307a011c2210c26 0x2942110ca571552) (w 0xcc16142fd822a 0x2f6a117c22f097b 0xe6c1a7455b85de 0x1756073833a8b0f))) (q (q (w 0x290c1a8810b0849 0x8cc2dd85c10d26 0x26742f985f4884b 0x89415587b88c23) (w 0x264424984950c8f 0x17cc38289a10e16 0x2632364c611133a 0x1ea406b8a3b150a)) (q (w 0x226c3498bdb06a2 0x244c11984250b76 0xb9c22886110d92 0x264438289a10cd2) (w 0x17cc38689450e16 0x267424b84910046 0xe5c1ee84de884b 0x8e43458693069a)))) (q (q (q (w 0xc5437e8099140a 0x19a404d870d084a 0x267424884970be6 0x244a049c0930046) (w 0x124c24a80930c8e 0x1c144d0870b1322 0x32ba04cc99d0be6 0x251421280990126)) (q (w 0x116422d84510e1a 0x17d446d4093933a 0x89204cc99d10b6 0x125438589910976) (w 0x25644328493090e 0x236c0498995133a 0x17e404dc97b0df2 0x197c4d0899d0132))) (q (q (w 0x267404d86668133 0x10cc51b889a8137 0x1ab41da83bb15c2 0x269430e82d50d32) (w 0x1bf447b89a11322 0xb9c18387050e16 0x26404d85f90cd2 0x8c4ce8491092e)) (q (w 0x2512011c093132a 0x8e4ce80230e1a 0x24e1da812b1449 0x8f404cc4b10809) (w 0x290c65d85b70456 0x1f1204dc10f0a0a 0xdac15542258a42 0x23c4071833e862b)))))) (q (q (q (q (q (w 0x41c60f44259872 0x3c6078833a88a3 0x116638e874b01ed 0x2b3222dc4fd1a01) (w 0x30c4f14487876a 0x124e2808d008923 0x1142171c4fb05c5 0x17c45214495875a)) (q (w 0x137e2fc89c4892f 0xd8227dc40f15f1 0x17d608f85b7865e 0x5141f680511a2d) (w 0xd841ae811f076a 0xfa2308c72d0f62 0x81466146478776 0x2e6462d83bf0426))) (q (q (w 0x19ec3358c35067a 0x1b7232fc79b0f62 0x26ba333c6bd0c76 0x13e455946c99492) (w 0x1be6459895d12e2 0x34cc02e80db18a9 0x15fc3a787d1093e 0xefc3718be5011a)) (q (w 0x1eac6108c19186a 0x1e644ea8af30fee 0xdac33d866b067a 0x1d2e17a82ed038e) (w 0x1b8c2bd84690afd 0x27543fb87ab186a 0x19ec335833d0f32 0x11a61b5874b038e)))) (q (q (q (w 0xfba2bfca4912f9 0x1d2e33d866b17e2 0x15ec3dcc6e307d9 0x1e644ea87f70f56) (w 0x219638288c490b7 0x71c1b584690e95 0x15843b2815a88d3 0x30842bd850f0e3a)) (q (w 0x1e843ac87f706ee 0x1e9c3d587af0df2 0xeec32380d701b6 0x19d433d866b17d2) (w 0x1124146489b838e 0x96412f849f05a6 0x33940a28cc300ba 0x1f443c287510246))) (q (q (w 0x1c7437186e10ac2 0x16042bd8713000a 0x1d643fb8c211832 0x1eac3d687af0bde) (w 0x8341b5866b0f52 0x51212cc2050426 0x1fec3968c2108de 0xefc371825f0af6)) (q (w 0x1be412c8c3507de 0x226c0e380d701b6 0xdac2348213040a 0xcfc12f885a84b3) (w 0x19ac12c828d968e 0x11a40e3836b0cf6 0x1b8c4fb42598a42 0x19d4335892b0da2))))) (q (q (q (q (w 0x71c290825905a7 0x39c146425986d6 0x71c1b5867b0cd6 0x97c3dc428d88d2) (w 0x1cb43fa81470af6 0x34a43f2872b0f62 0x1484146825901de 0x71c1b586790cd6)) (q (w 0xdac1f7425988d2 0x33343d4428d838e 0xa361b5867b051a 0x19ec146825f1695) (w 0x18c458f428d88d2 0x19ec3358b468893 0x197c41746e1838e 0x147447a88ef1096))) (q (q (w 0x19ac58f86130c62 0x197e106820106d6 0x1be606b8a4910b9 0x26b2389ca491355) (w 0x1be4389865f1492 0x1b8406b86a50266 0x85412c828d04be 0x1b2238ec46906d6)) (q (w 0x1c4c38e8bcd0c76 0x97c37080d70df2 0x8041b586a50266 0x964234820d042a) (w 0x18c44e546c9851a 0x2f3431dc63b1206 0x1b8610682150402 0x1b844e087051a5d)))) (q (w 0x11a410a82570672 0x10cc1cf86668dc3 0x23fc38980d717d2 0x1a9433586e1138e) (w 0x83410a81c706d6 0x199e146825908d2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,693330444299815707663285821445),(2,14942159955973048942596),(6,1053962173398220933),(10,1053962173398220947),(11,1053962173398220963),(12,131952268165252),(15,8486430118245580431517),(17,207),(23,35227077439593934576872123788106735641),(31,89070240825351),(34,49187399129987718734547296325957074952),(35,459406197741830160),(47,132502493790265),(48,9740205152083120300036),(53,1044941228167471256),(54,92368641532036),(58,1582216129874555527191914881269764),(61,107598678076772488548261924),(70,14351918195407746891782),(73,12147957823),(76,959382729979379844),(77,1031441424804159622),(83,693273020692386448246155976724),(88,128451320029296518781566984),(91,129207918698628),(92,927844339186688157),(94,1144003375592882181),(102,124824616366432827151122451),(111,93091568007182266614915091),(120,8052879203663255250252853686804486),(126,990910679572750483),(132,4381527900321702827682858460799133),(140,579421832443704357601647198357),(145,152834129715218),(154,108203214751036998446268454),(155,34803424002339303102979177368252255861461670371334),(156,30528955996469640005132313),(157,76775202269751642232078534),(164,53198971810228306418278551),(181,986391685037916307),(188,37782510927670961573896217),(189,534854480019739113057173135517),(198,1711436584656314445),(199,792376530320781444725915140127),(200,12986944727638819987479),(206,435582533303392589543607963695420784451590),(208,7600855791170697257094),(213,139653010940059),(214,11946737823),(229,1947304454500553425822304321011718),(231,8301962670360853979270),(233,8301962670360853946502),(237,584365431650461100515561529484),(240,1008911880453062808),(243,1391682112235405404),(245,89464347826477860678557704),(247,124825206662251983023669283),(253,124807321895075),(259,1393944954803470532306562123364968728857985028),(271,11419197076555677939049360733958707010131013451780),(272,7822266263499068080274),(274,1711489362959507572),(279,71333560125763489614700677),(285,8671001134076987064454),(290,1324114368627277863),(291,1126003273486426285),(293,8523323606392999534749),(298,1035923583082487970),(300,4482726995146119848520189405896729),(305,14622643887426515758647871830887677960),(306,89464606297072073175277604),(308,97020134199069293020495880),(311,140199075184697),(317,1144037464949989510),(326,2576160678712810199800163284099097),(332,4787228078621724427735860405092492),(341,4612122914324245553177),(343,1144042962843959422),(345,71636086715060426458071173),(346,93394131773725468516982820),(347,8560081976655388745861),(349,8671001142324062691491),(354,108203214755541699262816303),(359,815240603533221972),(361,2576175540642705705175091887144992),(362,314474552636884617939814580269),(363,129757741392035),(364,15503532188),(366,628941851350168897899961024675),(368,76775645036654204836135110),(369,8449568151996413976710),(370,287234733911821993950197489705),(376,90673421170501635002310673),(381,510089633756252594936701231238),(382,117110941851805),(383,122059079704743),(384,8892258482369363951750),(385,7600927855912097652870),(388,62870636635070970534658181),(392,1724947384947867740),(393,128654404575399),(394,4612122914324044128281),(395,594281343638853625652685619364),(396,8486529193584326156325),(413,1387139475112755220),(417,37782510914145868839157785),(418,107598235323386771469148165),(429,12752142471),(439,9371810785588751483035),(440,8560081976655388778629),(447,11252865191024542220294),(448,1080990369708310633),(450,855787295844155546),(453,14794640053176776130566),(455,76775054659768605262463163),(458,1076465876877131927),(484,7121289991997915218074),(485,7600927858112328761478),(486,927847638929375366),(487,4228177943),(488,12550791337),(492,140199679353001),(493,1148531167496110214),(507,89070240825411),(512,887298196832829572),(513,109412279795844),(514,950348591616016516),(515,1022406185653944452),(524,11953868503918762827780),(525,254428802028591282491371421251298301037893019624325124),(530,540419576301257983020560254689042287869956),(531,125358017388676),(533,21878325319),(534,1884359),(537,1523770),(541,841827035144221047638863323145),(542,11400650838089365364756),(543,14899789971),(545,812120101089506725772310945817),(546,8560158537849054044293),(548,1085494519158644900),(551,14942340130748496445506),(552,103366241001625),(553,923326993851793540),(556,1703885830509216145507382959587332),(557,15369773225),(558,986377388634980484),(559,1058434982672908420),(561,128657491853447),(564,2576160678712810109721572861575193),(567,19948530537359028045004804),(579,1441256894924070968),(584,12961311711837531361708062153480650756),(585,15369314457),(586,139100368904345),(587,127007888580761),(591,1513254010118275088),(593,131956429430988),(597,1787978535727161362),(605,20771662138204163540983990606809604102),(606,71333560125763489279156357),(608,12544200349672429617172),(612,1044928033423679552),(623,128108541059174),(637,841829755338013664344149499929),(650,121510733480134),(651,8154447273364238590130),(654,1711437685778710636),(657,17614238568164229386743450646725435398),(659,106390158035981287140098077),(670,2150173130585465956269840052797468),(683,1135030266232471708),(685,96717644530285398754402329),(689,1576312652513886238),(690,1576329145188302878),(694,1144037465621479582),(699,19275915537287626663686616996913905672),(703,120956211855432),(707,1139513522210095252),(712,124825391170226766032961571),(719,1053968771944571042),(731,12550717590),(735,8744788135113588580515),(738,68614657803417266240544902),(740,8032705742153564118512365650313222),(742,70126220951329627331510441),(744,8818584123553336336530),(746,11363446580123690835993),(747,7600927850964630765702),(749,15973802153),(755,1085494519158710445),(759,3416373),(762,12550717463),(771,128452869835063674763231274),(774,309521885637935051961304064025),(776,71949171231644356034646393823357567001),(786,72543814273084859612110904),(789,7600900826617349382268),(793,1139541013557887076),(794,139104127500461),(797,1067479014090506284),(803,11806488200064876871712),(806,115457101795695841316945967),(807,8560158549944017666181),(808,33551602663466231138893870),(809,1648386740300103726),(810,75566756115030772616224941),(812,1139513522210021539),(813,37782916796574630708224025),(814,1144046262788374702),(815,2687554255381702590579153777446430274706776089),(816,75566202640641069740507268),(817,628942759225260356822481027206),(819,2576173064762627116387498390265881),(824,193140408490553001469529890820),(836,124826092412252981700476978),(859,2576170576490284032236265043787782),(861,234970917046957106232311787439121556788302328103043078),(868,2576160678712810109721573398487065),(873,208915598770268),(875,70126147105814232777859205),(877,139103053455508),(886,1720444884026638398),(887,841892317138444206068432543769),(890,8855513642700354470054),(892,8412706173099172077589),(905,1035948870507216980),(906,262470492148165809933201719312),(907,14499438098204019703812),(908,1825580282690812405835944039596036),(909,14647012050793696116740),(911,14794766178158820032578),(912,14610172612439680614406),(913,15089733908562725355524),(914,15089787958356128956422),(915,131953006452788),(916,3481897),(917,3449173),(918,3547417),(919,76775054691298201908691142),(920,3252489),(921,3350793),(922,465521676315952699018717667461),(923,3219725),(925,127243058301481241373081635),(926,14462598659850004201478),(927,1801489334609272850),(928,2150183033198643116711202311913476),(929,815246651317002387),(930,3481929),(931,3481959),(932,3252501),(933,35967941462495519601623072),(934,3136320309993406652420),(935,3252503),(937,3350807),(940,3449113),(942,3121433),(943,693275741144415467583658205204),(944,3219739),(945,8744815141316982169778),(947,3350811),(949,3416349),(951,3514653),(952,3547421),(953,9298244510967307911292),(954,3514697),(955,3449161),(956,544758000333823975430472908932),(958,3350823),(959,3449129),(960,144294678971646624732516993322805295824902),(961,3547433),(963,3416365),(964,309521886338974355166280843276),(965,3547437),(966,14499618272979467206722),(969,2535541386515820107624435880763400),(970,7600914337965651656762),(973,3547445),(974,1040457421292904614),(975,66497819940297229112336524),(976,3383611),(978,89070240825416),(984,3547457),(985,3252551),(986,693275137234948523123475161108),(987,3252549),(989,71333523232275341860118673),(991,774708206148550700),(992,756693807639068712),(993,1144003375592931454),(994,1711437685778710620),(995,9224227824150619988131),(996,14610298737421724516418),(997,510089633866982601723840036998),(998,1026909785281298532),(999,15053020595190753755202),(1004,729668911339962396),(1005,779215655408902277),(1006,13134568225872584286281),(1007,37783433282890696774795284),(1009,37782916756040584928665625),(1011,732891937394506636878170759173),(1012,12950091770787864870978),(1013,1801509126556827678),(1014,954852191243370580),(1019,3514721),(1020,810737003167514676),(1022,3416421),(1023,3449189),(1024,3121509),(1025,257522056795314166893839196185),(1026,588039170568839486738460496904724199129156),(1027,124825944802264998271008806),(1029,864780198695960640),(1030,729666712316706840),(1031,269902968788186869195566759980),(1034,1134996176338190460),(1035,1008895386771816544),(1036,8560320698772056490117),(1037,9224218816401005355167),(1038,75565464626740940365758598),(1039,11401164267690621059134),(1040,1053962173800874068),(1042,99516809453715),(1043,139100369035427),(1048,3137845),(1049,65969186582489334403039671526820618246),(1058,8080516166485946712196),(1060,66801232054392092378579076),(1062,990909029164671124),(1065,1044928033423794309),(1066,1589839396126752860),(1068,12953542822),(1071,7822284277342989131801),(1073,8634089657922559262883),(1074,16979820572),(1076,1022575349041176431039385059378),(1078,75566534542408513138040986),(1082,5679641722991004656639917888372761),(1084,972894631593811989),(1098,11806208975237504303121),(1114,815249400431583365),(1117,1053962173263609884),(1130,1067470223769706644),(1144,14647012061241271173124),(1150,815240603533221912),(1170,217897094246444150419315933192),(1171,15975402816179129434148),(1172,2576175540340474259265989263163417),(1173,309521886338924840862301749280),(1175,2810204260450361563928813390628090424909561909),(1177,5679763010283814620371620072726536),(1178,8052879218775196943829091290873862),(1183,140200283291802),(1195,1126029114828538034),(1197,539804124335263322627856769171),(1201,62266800995634103197048966),(1203,554626153516774707917492453380),(1205,8412706208291128754380),(1207,7859240819739455676573),(1209,415961757322706005379592093700),(1211,85838345315541998721253396),(1256,75565944246598154432364701),(1257,1711436585663037499),(1258,3449141),(1259,2150158270771006118228631549427716),(1260,76170739305850543842598937),(1261,3416405),(1262,3481957),(1263,2924853),(1264,93393799696301145501483044),(1266,25942680003081725013854013281011702741382419578886),(1267,2629929),(1268,1053968771944571045),(1269,1360019),(1270,3383655),(1271,3416445),(1272,3121473),(1273,1445724208050896988),(1274,309521885637894506920878211097),(1275,1715907196317270048),(1276,11363716799401210322964),(1277,3514709),(1278,3121461),(1279,93091568209845899315527721),(1280,103366241173525),(1281,1085493419445690532),(1283,93091568007182266615046185),(1284,106390084249006641569333277),(1286,732891031327367254858969456648),(1287,1044931881915711525),(1288,14020088513050675159069),(1289,2793781),(1290,842272647731773588),(1292,122060287942854),(1293,1126024166355148978),(1294,1900757),(1295,11806208975238309609497),(1296,137454121820338),(1297,1139534964633067698),(1298,12752167062),(1299,2072648),(1300,96717644530288697490612249),(1301,3383679),(1302,106389051217824416216391709),(1304,118761350283417),(1305,8449599694789078581381),(1306,12752142489),(1307,12752216217),(1308,117110606307475),(1310,118761551610006),(1311,108205022599511317783584838),(1312,21103644591356310488466182758950109190),(1313,15571001497),(1314,117112082825364),(1315,309520072655024979795715162144),(1316,14765695124),(1317,8302007727800892760212),(1318,2535519103596072255525511036608534),(1319,1135036313747824796),(1321,2150158270771006118235229424582662),(1322,1085493417432350883),(1323,12617949348),(1324,2576168112700238546999185020272672),(1325,11274813480),(1326,7859114700806403817619),(1327,23575750718060684598444038),(1328,93394021102272623158116402),(1329,2629941),(1330,19647110842791150504640532),(1331,103366240968851),(1332,2318615),(1333,125906699329699),(1334,103366241099939),(1335,7600927850414539522182),(1336,6896781871368011104488712133058580),(1337,138002401026172),(1338,927839390578950288),(1339,927846538478362758),(1340,1026913077574344741),(1341,106114617516182),(1342,299484376366985256033329863855825597407268),(1343,19275915559573569058066091576647778324),(1344,11342733462),(1346,15385147560759205765140),(1347,1715907196317204512),(1348,1711436585662906427),(1349,1711437685778587693),(1350,8560320698774942154884),(1351,125358554120309),(1352,6936791021115491508372),(1353,140199679221910),(1354,8892375573760652378248),(1355,8892375578158967365768),(1356,11363757331797856657428),(1357,1062977070912282820),(1358,5071112489035516588560464538108038),(1359,138552693137461),(1360,71333560175304735051776163),(1362,12953542806),(1363,62266690274635064800313478),(1365,3137917),(1366,140200283357334),(1368,37178306330818128227246116),(1369,1139529467276009620),(1371,9224227823600461521050),(1372,1040457422232387716),(1373,1062977070777532579),(1374,1967621539120760303886273182072840),(1375,208915598639155),(1376,15637995687),(1377,5111763961927625013061165240360985),(1378,1720444882952634419),(1379,11585127269531094761514),(1380,940937193163764738970788470804),(1381,11363716799401210322980),(1383,123709756735686),(1384,1026937827122905220),(1385,15503917225),(1386,311984466277949301900057903110),(1387,106115422920868),(1388,995382389537726610),(1389,11363757330148387864612),(1390,309521885453440587977176940564),(1391,11363577186163292930073),(1392,2535603292888878138209550868021273),(1395,11946737817),(1396,9371954914522065059990),(1397,93091568020694714965925929),(1398,2629913),(1399,10367362937489166041120),(1400,1785012996066870552296478654775316),(1401,3514649),(1402,8080529691580627828893),(1403,12752068771),(1404,102761941677051505598177305),(1405,1031430429688086701),(1406,693272114366956623696335413268),(1407,139653614968958),(1408,17047724158),(1409,102762421346446116274118676),(1410,1143983581363347525),(1411,7221379648655332684584615657373716),(1412,102762421346442267177754644),(1413,102762421346442267177951261),(1414,1900697),(1415,693275741587177865995402526740),(1416,128454530014980119596441636),(1417,93091568047714662321692692),(1418,2793753),(1419,1053962173263855674),(1420,11806208975238510911513),(1421,2109531549725297279084583215955976),(1422,35968937730808280716320788),(1423,1085497268072390820),(1424,8449455562006669402260),(1425,257511175282179366483094929416),(1426,127006345150633),(1427,71334187369105191335133341),(1428,959370086871089309),(1429,287228687880555185774088364040),(1430,12752142359),(1431,786496),(1432,106389051208817216625811481),(1433,7600927850414807957638),(1434,1031448572636504228),(1435,139653614477438),(1436,6896781864114308599321605406228500),(1437,102763233088753752615854100),(1438,102763306790159455309414420),(1439,115154464449364470646194212),(1440,37782916828106975730884644),(1441,106179065807071620372715647736749119029252),(1442,7969952814327443783833),(1443,2352977408397425050780460285853704),(1444,217897094025047192737782349832),(1445,29319587364910404303265800),(1446,2352898179328105660198810818871304),(1447,2352977408397425050780460554330120),(1448,14020097521899197440029),(1449,37782326460230224478380057),(1450,227807566732857310913233305620),(1451,287231407963689860433635909652),(1452,1126026914529951907),(1453,1458311),(1454,14093884498194169839678),(1455,15495828038947439476828),(1456,11363716799401008857108),(1459,208915598762085),(1460,118761349890143),(1461,118761349439511),(1462,37783433251347905049411613),(1463,8523427179288354660498),(1464,1080989263283986477),(1465,15385147558010628513860),(1466,14094388902452215595070),(1467,104465551450281),(1468,118757994471572),(1469,309521886338924840862032855069),(1470,1026915276597567525),(1471,484618585038254266976980523600410250084373),(1472,8892375604548789969060),(1473,1080989258451591205),(1474,8412471985915394564120),(1475,84628054292737532555853841),(1476,1058450378654703789),(1477,8670825501388973645981),(1478,1058450378587480221),(1479,122060287819929),(1480,12752142495),(1481,1891580571160576092),(1482,777511577077821967731574161436),(1483,12752142483),(1484,1441187617638129681),(1485,1711436584052023349),(1486,11363757331797655191572),(1487,12752216214),(1488,11806208975238511042601),(1489,954865385785491497),(1490,103366241001619),(1491,67706782689431552108036192),(1492,1008892082800304153),(1493,103366241132707),(1494,11363577186163293044761),(1495,1053962173263904832),(1496,1053962173263806516),(1497,102762974726248130400124947),(1498,131957100593356),(1499,16980377696),(1500,732891937394475107832152924165),(1501,693275741697817789794676277265),(1502,2576128492272046993798200480104454),(1503,562999987106652228),(1504,132506654646435),(1505,16979787800),(1506,2576128492272047016320048250077190),(1507,123314344747336099095494722),(1508,881448370657337264749968695332),(1510,129757876101284),(1511,1035932928931324066),(1512,102762974748764479068282905),(1513,864790645868568640),(1514,9371954915622247874758),(1515,49187115366896639304732956867984433177),(1516,881448370804924729788666847273),(1517,11806353092075854364697),(1518,8782731524110712790393974876741640),(1519,250093207523047756379608817689),(1520,844310169478784865351517151268),(1521,107598678076771387828633636),(1522,119688341966159519812812806),(1523,160949132024145109882421641236),(1524,314471831225597886820583211028),(1525,1053962173263708200),(1526,14228095060),(1527,96718751334931471333040153),(1529,84629862177247794328444948),(1530,14093884494344469569567),(1531,102762974748767778006278164),(1532,37782510914145868839198745),(1533,623978605991876633357194600572),(1534,16979918888),(1535,38386531012023421849829401),(1536,846776247359012997),(1537,846776247359086725),(1538,954865386859462780),(1539,31058203380799044118089469299689727936318880743430),(1540,15237560108917600051250),(1541,1720444884832141391),(1542,1148536666329702550),(1543,11806208973589243617321),(1544,5679763010282744592117905645256712),(1545,11806208973589243486233),(1546,12544308436063486500884),(1547,131953543454877),(1548,1585320401054588960),(1549,9224173766658688598148),(1550,12544182333624384331796),(1551,12617949332),(1552,10330573028833030774791),(1553,106389051217826065685323808),(1554,96718751334931471333171241),(1555,107599010100150317097525289),(1556,11806353092076257083421),(1557,72845344643623477736407197),(1558,172876403707595627457809703618777637322758),(1559,107598678076773038303813667),(1560,2150158270771006118239079124484100),(1561,11363577187812761837593),(1562,11806353092076257083417),(1563,14094316844858177667134),(1564,119988322805682997972582406),(1565,1062975419295498403),(1567,425883413369146834369548369936),(1568,12544308438262711230531),(1569,1585320401323098191),(1570,8264956585624875040796),(1571,125352782102624),(1572,8264992624863697272860),(1573,1080967826564808732),(1574,11363649242107258019859),(1575,554629177676250378731163729936),(1576,72539460291987127899766800),(1577,628911625031406149845175746576),(1579,144294678971646624732516993322805027389446),(1580,130857454854307),(1581,11806488200064675471401),(1582,102762974708232081482350611),(1583,386269332112014665571836854288),(1584,2048768509300306193827614299308036),(1585,1711436583582261277),(1586,623997344674162589130818617468),(1587,982954919004746136508650536964),(1588,37783433336941040000933929),(1589,20771662175345689708212640710629072921),(1590,115154464377298079441371204),(1591,37782178872757490272149529),(1592,1878069772278464604),(1593,309521886338902306918830047264),(1594,102763306790157805840179220),(1595,37782916823603376439337033),(1596,12148048020),(1597,309521886043776930733535469588),(1598,2150185509078721673959301611405318),(1599,309517654655852331994207133737),(1600,56826192017950459277180956),(1601,448179029088805865161474457692),(1602,84627943648315082530856985),(1603,28683330126454147512456834814838538996538088325138),(1604,8539342631232574013188383569518665),(1605,125906229502109),(1606,103064173001319434529439752),(1607,63144577316795908696795696862088044594),(1608,11363577191111498047513),(1609,1391681010508718133),(1610,49187115366891802420750279395778961416),(1611,3726625148993387438105),(1613,954862638415978580),(1614,108313908920452),(1615,579424855127228824541451231380),(1616,63308864819695143553438011185487355924),(1617,25942680003083386629978382538154258800297690316804),(1618,1080992018975752295),(1619,126033652970117782038814745),(1620,102816485318825),(1621,9224227824150619857043),(1622,9298005789396704665724),(1624,14899912902),(1626,25692072022796068251238425),(1627,1445724208050897004),(1628,11806353092076257083423),(1630,990910679572963476),(1631,8560050449808729768068),(1632,628949709146599426510627586180),(1633,28135200068020461697807341610531828997469971202052),(1634,38091780385586143998081506818097288760665661710342),(1635,119988322805688494725439494),(1636,12147007509),(1637,4237314471934754677377767238756735874404319238),(1639,8458527403595487221965543755251732),(1640,14295810143),(1641,2352999702804218903703022731501588),(1642,20771662175345689708302712703713312793),(1643,139100369035433),(1644,7969952822022146015365),(1645,120960776315076),(1646,12617949221),(1647,11806353092075854307345),(1648,8560329705974532456599),(1649,1130533264413204644),(1650,693275741697817789794676293649),(1651,14093884496544902397999),(1652,102763306790159455309299732),(1653,16175128792),(1654,140202229678233),(1655,1900769),(1656,11843363701851131650084),(1657,628949710806950531974747799715),(1658,119988322805688496067747846),(1659,15504023768),(1660,170157966931520221232220264438032161382406),(1661,8032775075259351767879019085283394),(1662,1711436585662898205),(1663,1711436585662947419),(1664,15369699497),(1665,84630304754977180672507912),(1667,118780098020886115820675078),(1668,8302007727800892956829),(1669,106390084249006641368006681),(1670,106390084249006641368277017),(1671,118781573940590636859768898),(1673,311992929939422357805041467422),(1674,1711436585663029293),(1676,14765694997),(1677,7600927848764735201414),(1678,102762974726248130400165907),(1679,1085496718383702182),(1680,7221300425026880611667086489853988),(1681,972865491113812104),(1682,14295810201),(1683,62266800950595908302741638),(1684,841834288957424684241984593945),(1685,103366643851412),(1686,7708157486397560813708492415868948),(1687,1080989266975457317),(1688,15385147558008480768020),(1689,693275741144415467583859531796),(1690,15301853284),(1691,8456503303),(1692,109413420646532),(1693,19647110842791150504615961),(1694,864774695164485673),(1695,864783497632882741),(1696,14020088513050675257429),(1697,131956697014313),(1698,972865490711134341),(1699,65288193085858804929790084),(1700,15503483030),(1701,84628386370172851560062996),(1702,8854892065675750481945),(1704,115153431089379335219609608),(1707,815246651317002388),(1709,14228660308),(1710,14227767360),(1712,17047232638),(1713,1581182),(1714,114854926547887486413996140),(1715,1080969475765248025),(1716,115457101795695840645857311),(1721,544758907139085341769740632196),(1723,125356406186101),(1724,15435874368),(1725,15301640256),(1726,1843264),(1727,1032256),(1728,1015872),(1729,16107708540),(1730,1581180),(1731,127005539770518),(1732,1044961022799544429),(1733,16107159676),(1734,1032316),(1735,106389051208817216156344337),(1736,20771662175342365051649850821608726585),(1737,15033401440),(1738,846776247090651269),(1739,1139515171880214682),(1740,37783433264874648796110873),(1741,842272648067260564),(1742,9371761233896812986494),(1744,14093884496543895527471),(1746,126037785108353634982600729),(1750,1044931881915957381),(1752,8412688192243149996164),(1753,15369674921),(1754,7785341243557791547526),(1755,7859263334438789087366),(1756,1556615),(1761,980563363679120080605477978178),(1762,119307212849176)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478315,get4 s2478315 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478315 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35c37c8bcd0e25 0x184c3d485ef067e 0x1b243338ae107de 0x80410a8259051a) (w 0x19d433d866b08d2 0x71c1b586a50266 0xe3c080840284b3 0x133447988b70212)) (q (w 0x16e401d857f12fa 0x184c2908535179a 0x14743e28433076a 0x1eac4148647186a) (w 0xcf43a589d505de 0x17a42c987110cbe 0xdac36f867b0cd6 0x13b40e3856f07be))) (q (q (w 0x1b2c12c84f109ea 0x13d435289830046 0x854493410984b2 0x19ac368892f105e) (w 0x1b2c12b86750cf6 0xcfc10a86f8851b 0x11a633d866b067a 0x4040898403071d)) (q (w 0x317c05c838f9492 0x26045b3802f187e 0x10cc17783b5077e 0xfbc5cc8c5b186a) (w 0x27543d588290c8e 0x14cc292853508d2 0x4cc084828d0a42 0x71c2b7836b0dbe)))) (q (q (q (w 0x96427884f509da 0x85453e41098046 0x1a5c2c989811a86 0x1c14219832f0d7a) (w 0x35c4c1898717d2 0x19dc33584ad09ae 0x13d408481c706d6 0xa36352825909da)) (q (w 0x1d3c39b800100ed 0x11b424f87d50fa6 0x1dbc3fb81750afa 0x1e6417782f515e6) (w 0x71c1b583410e96 0x1b8c1df825909ea 0x19ac33d80e716ae 0x328c021813c8003))) (q (q (w 0x2e64236848904be 0x1eac0ba857d07de 0x2754579876f0fee 0xef410682130f32) (w 0x2d5c3718001067e 0xdac33d866b01ce 0x15444c34001838e 0xa342908001116e)) (q (w 0x25f4084825909ea 0x612c84f509e2 0x3bc2798c8d1a51 0x364a03bc6790cd6) (w 0x325c4d641098002 0xa3638589ca84b3 0x10ca084c1090e0e 0x3bc389446997fe))))) (q (q (q (q (w 0x1c2c4c2448981ae 0x15f6000897f099b 0x26d42bfc70b1389 0x362232fc0010d4a) (w 0x20a4262851d0812 0x13cc3cc89d513f6 0x19ec33580ef175a 0x1c2c4d686678cf2)) (q (w 0x4241b585930bd2 0x26fa364c65f0afa 0x1b2636486e18e16 0x325c37cc70b1359) (w 0x17a4333471d8afa 0x1c7436446678b26 0x325c33389b28d93 0xdac32f86c9134e))) (q (q (w 0x197e2be81090002 0x10041288d1f002d 0x2f5445f804f0202 0x12b4335850919fa) (w 0x146c27246678046 0xccc09780150d2e 0x186447d8229102e 0x1074333819d0bfa)) (q (w 0x2f342dc8a49006e 0x1f14309852108ea 0x19ac3d588290a3a 0x12b44c7896110de) (w 0x197c00084f90e22 0xf7c36f81090d96 0x23ea333c0230b26 0xcf450382010892)))) (q (q (q (w 0x19ec335866713aa 0x1b2c000871106d6 0x11261ef86df0212 0x199e4ea85211725) (w 0x8542f2833d14fa 0x12b427c84491366 0x19dc33a867b0cd6 0x15f4084800106d6)) (q (w 0x12b453e44498cbe 0x26fc33b866b042a 0x19ac41487c50a42 0x350c32f810906d6) (w 0x27545c1833c8d93 0xdac33d866b0d92 0x22ea364c65f0a06 0x39c4568bcd0c52))) (q (q (w 0xcf419f8a070402 0x14fc368882f0f36 0x19ac290854b0a8e 0x1c761b586750cf6) (w 0x19ec3358d19067d 0x4642fe819c8e6f 0x1394462856719fa 0x266c099812f0202)) (q (w 0x8c256887b12da 0x3454284819c8233 0x1a5c3078901002e 0x641988c590452) (w 0x21ec2568a490232 0xec20e899b12da 0x184c23a8bcd0b72 0x1eac414851d0f8a)))))) (q (q (q (q (q (w 0x164c38e873713aa 0x1124281870b0d92 0x4241b583390cd6 0x26da08cc0230cbe) (w 0x4642f485ed0d92 0x20a411241198002 0xcf42f289d514fa 0x19ec3358319137a)) (q (w 0x1a9425683390cee 0x4dc0dd8b4e833b 0x14842a586d11186 0xdac33a867b0cd6) (w 0x197c2be805d0212 0x26d443b8969132e 0x4de35280010232 0x11d461288110c41))) (q (q (w 0x14743e284330e4a 0x1a5c2fe86c518b6 0x165c00b87ab1052 0x27540e181b7193a) (w 0x2d3401c841d0802 0x12243898cdb067e 0x4bc0ce85a1026e 0x2b3c51e811f0096)) (q (w 0x26d421684fd095a 0x12dc08c899710ee 0x19ac2be805d0cbe 0x41b586a50cf6) (w 0x48a000c0230212 0x426063815b14d2 0x4664df82591309 0xd0209bc70d1389)))) (q (q (q (w 0x33841b0415b9426 0x10cc08f8aa4833b 0x14bc5fc805d00ee 0xdac27e89b7130a) (w 0x35344df40779396 0x1c344d6807719ee 0x1de35281370e12 0x2cbc278852f1639)) (q (w 0x253c1b5870512a2 0x403b894701de 0x4de38489c680ef 0x4dc112c5e91439) (w 0x44c2da8660826f 0x183438984d51186 0x12c2ae851b0a26 0x13d451e8cb117aa))) (q (q (w 0x13e450e8983085a 0x1c3c11289b5095a 0x1a9436f8675026e 0x1da09bc077096e) (w 0x1a9409b894d044a 0x10a451e41378002 0x9660008d80844b 0x135406b840914fd)) (q (w 0x19dc33d866b1492 0x195218cc4f9095a 0xcf2224c5990d8a 0x19ec33581e783ce) (w 0x142618c85210913 0x252c10a89410bca 0x177469785088acf 0xce450e870d1af6))))) (q (q (q (q (w 0xdac12b82590ace 0x609b80770002 0x260c35485f111ad 0x4de2f88a1c80ef) (w 0x294c4148d151195 0xef41df89d502f6 0xcfc3e088cf00b2 0x4045f48b4716ae)) (q (w 0x135445580d70072 0x14d429985251492 0x71c27a82d30a42 0x237c4738d3f11a2) (w 0x239438587050e1a 0x2b4c46c88d3108e 0x12b4099867b0cd6 0x8c352800100ee))) (q (q (w 0x238c26f86a880ef 0x1de00086a500ee 0x1c344738d3f0555 0x239446e88df0e0a) (w 0x403b813315a6 0x96638588e482f7 0x5ee569817b0002 0x17c38282ab138d)) (q (w 0x26ac09989b5138a 0x40bd88e300ee 0x1a940bd857f0d4a 0x5ee0008bfc80ef) (w 0x164c5b78819197d 0xf442e8819c8a13 0x27ac2ed85f1065e 0x27ec27d4567849e)))) (q (q (q (w 0x2d5c3cc897f1366 0x19ac1b483bb13f2 0x13ee07786790cf6 0x36042b381c708d1) (w 0x5ec27c8bed1b26 0x1f7a0bdc0770d96 0x237407784698a5e 0x19d446f88e709f2)) (q (w 0x1dc27680010cf2 0x2f043f6400182f6 0x26b433282771b5a 0x1dc27c85db13d6) (w 0x15f6000824f0be2 0xcc41b1864f08bd 0x19742ec819d09c2 0x27ac388806b0dea))) (q (q (w 0x14bc21e44e1849e 0x17c5978d811532 0x142427d84c909c2 0x176c2b389eb0866) (w 0x1dc27686df0266 0x412785f102f6 0x1dc27e857d01de 0x438289c48003)) (q (w 0x19d4234417b8d4a 0x5ec4e3443d8cf2 0x26ac4da80ef087a 0x1a9400084f909fa) (w 0x135a000c07709da 0x1f7a03bc4d50072 0x5ee077852f09e2 0x10f60778369161d))))))) (q (q (q (q (q (q (w 0x13265b3820b043d 0x2e244ad800d1835 0x118c60d44e18046 0x8c28b8015001a) (w 0x108621085c089f7 0x1426089841f09b9 0x60c0c5851902dd 0x1b0c19a8b5882df)) (q (w 0x108631e84208307 0x73a2bec9e10679 0x8c04e41cf8046 0xf2e01183ca813b) (w 0x2a722ccc0231039 0x8c0e9460d8046 0x183e0118a7483a7 0x2a9a310c0230f29))) (q (q (w 0x8c1ed463d8046 0x193e0118a7687b7 0x258a1e6c0230799 0x8c00b46558046) (w 0xbee01182fa802f 0x5232ec0231665 0x8c00640158046 0x197e01187ca801b)) (q (w 0x346a180c0230601 0x8c57446618046 0x1b5e01186d68d93 0xc0a2ebc0230bad) (w 0x8c69343038046 0x68601181a08deb 0x18aa389c02312dd 0x8c431462b8046)))) (q (q (q (w 0x16fe01185be8e3b 0x327a39bc02314dd 0x8c125474b8046 0x7e011801e8497) (w 0x109a011c0230171 0x1b7403b84d50c7e 0x24aa05cc3af0aa2 0xcf23cac5210aba)) (q (w 0xce433d866b1a5e 0x1f2e5b38a528f73 0x4cc19c86251395 0x29e45be88ca8fab) (w 0x17bc4f78c8e9023 0xc6240ec6750cf6 0x19ac10a833d0cce 0x281a18cc6750cf6))) (q (q (w 0x1c146c546678f36 0x2176000885b939e 0x442e86fd1b15 0x17cc18c89c290bb) (w 0xdac50e89cd0bba 0xaac4d843198002 0x4474836b0632 0x28743ea431990ba)) (q (w 0x34fc37e856f0d96 0x4cc42e83190e02 0x32c43ca8a4890c7 0x1e5633a866b085a) (w 0x51413383cf07d1 0x275457987290f56 0x1ee469787990f2e 0x2d1c06b87950bd2))))) (q (q (q (q (w 0x19ac4c2805d09ea 0x71c2ee83390cf6 0x2394365856f0faa 0x217400088631afe) (w 0xc643808d3f0dfa 0x1c2c4e643198266 0x43dcc9bb079f 0x1bfc4db47d58632)) (q (w 0xc643ea88638dfa 0x1c3c38089ba8633 0x9ee442827a8fab 0x273443bc5f91439) (w 0x1ee244dc0010632 0xda444d89b10556 0x26c244dc85d0002 0x1c3c3ea827b02f6))) (q (q (w 0x19e433a889b12a6 0x5ee42e83190002 0x50213dc87504f9 0x207408f875701ae) (w 0x13e42568a3d0f2a 0x26dc4c281c709ea 0x4cc1378137085a 0x5ec37f83190dfa)) (q (w 0x217419c862510ba 0xc6437e813304de 0x46bf817b0dfe 0x4de0cd81448003) (w 0x139a0bdc8110679 0x1a5a18cc04b009e 0x44c26d4795865e 0x1e5636187948fab)))) (q (q (q (w 0x2ab240ec2b50679 0x153c284485d865e 0x5400b84008a13 0x1076211841d08c6) (w 0x205a2bcc49f0af1 0x21d600a800d002e 0x226e27b841d19b5 0x3400a84031431)) (q (w 0x13de2a384f70e3a 0xe222a3c3331a71 0x2cc0f2471d8742 0x68e0c281890346) (w 0x22ee360841d0b79 0x1e7612785470f39 0x93c2ec8dad0a8d 0x13442c48db8d26))) (q (q (w 0xaac44043038606 0x23fe0cf8ad491ef 0x13da486caf30281 0x6dc66144f78a7e) (w 0x244e20e8a9a8a7f 0x14744458667105d 0x19ec33586130c62 0x8045c28bcd0002)) (q (w 0x122644e852f0912 0x228a05cc4ad0171 0x1b22333c8a90d4a 0x1404493c12b085a) (w 0x2292497c667125b 0x33dc28089458002 0x25663828001125e 0x33642e7854715cd)))))) (q (q (q (q (q (w 0x5ea4adc4ad1a4a 0x6243d483af0bde 0x53c0d9802b0c8e 0x19ec3358105029a) (w 0x5ee1b388e48057 0x78c6c089cd0056 0x15b404885131a8a 0x13940d581b107ba)) (q (w 0x16dc34a85470866 0x1b242e78ae706c6 0x2514280812b0d52 0xae4ac87050d96) (w 0x199c28085fb0d51 0x438289590056 0x229c50e84888057 0x222444f88a91a7e))) (q (q (w 0x1f121d7c5ed0002 0x2c341d7448998da 0x24bc01587110bda 0x173c364402b8002) (w 0x256638588a4875f 0x256c50e495f8002 0x33dc370495b8256 0x258e015895f0a0e)) (q (w 0x27742d7840f1309 0x85419e89ad0f2e 0x19ec3358d4312c6 0x1c2c67b895b0cee) (w 0x2394015895f0a0e 0x1c2c0bd802b0e16 0x1c2c35289c50056 0xac38589cd0056)))) (q (q (q (w 0x28c2015c02b1afa 0x2f2233dcae70b9e 0xeec219495f8bca 0x19dc335895e92c7) (w 0x4569866692bf 0x174446d819c92d3 0x25a44a286570cca 0x17c412785db13d6)) (q (w 0x10b2332c0010cce 0x25a635488db8be2 0x1994280812b0d92 0x2b9c139815092df) (w 0x28c427486950b0a 0x2b4c09586a9085a 0x25bc33282738a0e 0x19962808ad28b0b))) (q (q (w 0x53c327803704e9 0x2062327c0671a8a 0x1614015496f8bd6 0x103c27784be8057) (w 0x54a2c2c6790cd6 0x25ee082806380c6 0xac37e8b0d1289 0xd8c34a8c0c9307)) (q (w 0x140467685cf15ce 0x260c2f689450256 0x255c20e45cf8056 0x437e88a4928b) (w 0x14042168cec9307 0x2440f149839306 0x11a606b846883c7 0x260a4c6c50119d9))))) (q (q (q (q (w 0x18f2015c02b0b9e 0x17621edcb5b07b6 0x19ac6a045cf84a2 0x5c3e6463d8cea) (w 0x22924c1c00d002a 0x1c3467b89918a02 0x4ac55249958002 0x357425d89849333)) (q (w 0x26fc569895b14b6 0x26dc43d899b12da 0xf7c33a88a51396 0x4384870d0e1e) (w 0x1c344c8802b132a 0x271a4c8c0010056 0x24ba4cac9cf0d4a 0x438787011322))) (q (q (w 0x74404e40018056 0x1b0c655402b83ba 0x24be59f86ce83bb 0x13824c8c24f06c5) (w 0x25bc3ce44e188c6 0x34923cec693049e 0x45c60d496f885a 0xebc4f5499d8206)) (q (w 0x45455943af825e 0x173e2cd85ce9343 0x26962a2854f1761 0x14bc4fa86e31255) (w 0x71c33a866b09e2 0x1aa42f6871093c3 0xd441188db093c7 0x2b2c5318c24940b)))) (q (q (q (w 0x15845ae4a0b86ce 0x1c5c38d873d17ca 0xcec062831f01ea 0x1e6c4118a2b067a) (w 0x1ab429786d1105e 0x3d61068a0a818b 0x1ab45b686870fbd 0xbbc5f34a0b81e6)) (q (w 0x207634e881c9427 0xd9c634861d0d0a 0x24aa50bc20d0bca 0x28be35685350d3a) (w 0x348251dca631595 0x20f441a879b0ffa 0x339c32886e694a3 0x316c4f3826494b7))) (q (q (w 0x20042d942658ca2 0x6e60dc857a94d3 0x1ff44ed8b7f1605 0x1634291457b881e) (w 0x16bc2bd8b070b16 0x103c3fe89db042a 0x2f9417683ec8a47 0x3c419e4a6f8e42)) (q (w 0x29d61df8cb881e3 0x1c82078cc3901e1 0x2f9253bc1b5037e 0xbbc1f74a7f85ea) (w 0x2a760e08b7a9507 0xd941c382db04a9 0xd940fc838684ab 0x2b41f3425584aa)))))))) (q (q (q (q (q (q (q (w 0x303c0c781cb0776 0x2b635c831d0c8e 0xf9c1f482f50395 0x17bc4ed8a7085b7) (w 0x2f3c1af4a718d46 0x2b2a551c32f0b6e 0x14e45054a6194c2 0xecc0928aa29417)) (q (w 0x36843258bbc954f 0x30dc2754aa98dd2 0x1de2556c4a50cfe 0x35c1a84779880a) (w 0x2ace3568a9c955f 0x2ad611182311015 0x2b361118231102d 0xf72571c30104f9))) (q (q (w 0x191a0f1c1a503c6 0x151c51846479476 0x157c61145478d2a 0x15d62ba83e89477) (w 0x2a0a12ac32f04a9 0x14944078a530392 0x1ab43e286cf0a66 0x2b9653a8c5b0d3a)) (q (w 0x53c0a680b50c1d 0xe6c1a64ae98256 0x16242f08c26960f 0x2cce29a8d30963b) (w 0x29dc1f48a7f07dd 0xc8406f4a7798b6 0x3c653b80df81e2 0x1ec44c5886b12ba)))) (q (q (q (w 0x20bc5a84a7f8f36 0x100a53fc9af14fe 0x2cfe09586c91a92 0x2e845a3ca630675) (w 0x3c25a6c367041a 0x20bc078c7b10f36 0x2d3e1b3869d16a2 0x2d6607d810b0805)) (q (w 0x4ac57486c91a92 0x35c19d4b63864e 0x1b225b2c79b09b2 0x1ec424346c98256) (w 0x1ae42ae86eb107a 0xed434a843309ca 0x35141b183610b6e 0xebc3648b3f1582))) (q (q (w 0x249c35485010256 0xd9c48e43af8a02 0x1c144728705075e 0x121e280892d13c6) (w 0x2b2a560c8f11b85 0x2d3c4604b6d8d42 0x27044c9887312ca 0x1c442f6896e9183)) (q (w 0x2dee3658d8096df 0x250c25d4b7f890e 0x25443568857127a 0x24b467b894b1282) (w 0x2dfc4688501128e 0x2dbc5214487890e 0x249a243cb7f090e 0x14042438b6f96c6))))) (q (q (q (q (w 0x2440368152890f 0x6b41ae83dd03c6 0xec258840503e2 0x161c1a884dd09ae) (w 0xc9c5ad810f0db6 0x12c4660406d892a 0xe5c11b82271b62 0x245c1b383ae82a7)) (q (w 0x6b624388df1292 0x1a84340867d0af9 0x14045b781ac83c7 0x3c61b380f0835b) (w 0x1f121d7c31d14c1 0x121e29c80f1105e 0x2840e54495917e 0xefc1de87b107de))) (q (q (w 0x18743c482d5105e 0x28635682ef1516 0x27543d087ab0159 0x53a0e5cacb0f22) (w 0xf722bec12501f2 0x25404b8db90b6e 0x100a04ac04b009a 0x27ac4c88a810c9e)) (q (w 0x25e127812b0d92 0xf764578ab3123d 0x2a5204bc095012d 0x25c49346db8bf2) (w 0x6b628081ad012f 0x1e2607d8125029d 0x165c16e837d03fd 0x13621bec24915ee)))) (q (q (q (w 0x12c1118db50802 0x43c0a78351116a 0x8cc04c8db0916b 0x12408783510446) (w 0x1e2445a404980ce 0x129c2b240498092 0x2b543f7831d16aa 0xbd4176819f0e4a)) (q (w 0x1fcc1f783e9145a 0x7041b38a710f52 0x262204cc53101e6 0x4140a7478989de) (w 0x14042be812b167e 0x1e244dd414f925a 0x53c04c88c88afb 0x254c4d188831242))) (q (q (w 0x26c42be88e91376 0x14044968b63035a 0x103c3de84408133 0x10a44c485e50a46) (w 0x268c4ba88830d92 0x270c34f857d1376 0x144474892119ee 0x6b44d8892d0132)) (q (w 0x14044968b630a02 0x24b204bc501012e 0x25e04b850112b6 0x136204ccd0f0e79) (w 0x288a0a7cdb10076 0x8f440b45238652 0x1e2619485868afb 0x109a3dec2ef05a9)))))) (q (q (q (q (q (w 0x27dc3e24035806a 0x1e22496c69b116b 0x1ae4669843301ae 0x29860558580945b) (w 0x2a8254ac23706a5 0x12a45aa4aa1844e 0x2cfe1948d9a9567 0xc445ae4b55820e)) (q (w 0xc463568d910d5a 0x1e6c39084250189 0x1b4441787b118b6 0x1096356869b0a5e) (w 0x525b7c1670019 0x21b619b816310da 0x24720a6c1070299 0x42c6004b7f8e0a))) (q (q (w 0x6a60d4816c9707 0x2e4e1c3838d0966 0x2ec635180e31765 0x2964336867f1459) (w 0x22d2516c5310382 0x288a45ac1c10a6a 0x11f43214bb3866a 0xe1c0d4838c8c87)) (q (w 0x142414a800c8353 0x12bc2588405070e 0x1c4c1ce86950d1a 0x142634c8cca852b) (w 0x16ca389c8230da1 0x32c22d6c5ad0cde 0x16ce524842d0e5e 0x139a0f3c69d03cd)))) (q (q (q (w 0x12d409386a911b6 0x123c24686ec824f 0x1a8c0718c5c891f 0xfb405785808cdf) (w 0x38c55941c98392 0x6e62b081b881c7 0x1ffc3958be3097d 0x1ec42ba8b5c8ddb)) (q (w 0x15d6411882f1456 0x1c42397c6ed1051 0x82438b4ab38bf2 0x150c4b54bc18432) (w 0x34040d7856d08aa 0x25a42568cb1147a 0xd441198a048a87 0x28165598a1c92d7))) (q (q (w 0x2ace19680fb06a1 0x355a5e4c69306a1 0x10f441f4bcb820e 0x10f25e7c04310d6) (w 0x1e6c3968c4d0246 0x1e64579843c97c7 0x1f9468e8b390246 0x6e4537874f17c6)) (q (w 0x29be27880ef038e 0x2ce65f285ff0dd1 0xfe44ae8af91125 0x1d4c0914be387fa) (w 0x142c3754753978e 0x48c19080e28a17 0x17262e4874f01c7 0x1b725f3c5ef199d))))) (q (q (q (q (w 0x16ea2a9c5530c7e 0x17c45245958b2a 0x2f0a5f8cd3f0c7f 0x93c13b4c01812e) (w 0xdfc17b45f18be2 0x1584014846e86ff 0x2b7c5f18bcf161e 0x276c3ac86eb15f2)) (q (w 0xc7c1908a2b0bde 0x1ea43d586810d0e 0x1a8c50f8b570f4e 0x71c27880ef06d2) (w 0x2f8e60080970053 0x2e3438e816709c1 0x1af42a98023065e 0x2c3c08f8b9e89c3))) (q (q (w 0x1c1448045538eae 0x14c407144e189c2 0x1d8c0b3863281c7 0xc6c10d86dd0e3a) (w 0x29c45d68adf0a42 0x154c35e80ef0bde 0x13c4077836909c2 0x154e298886489c3)) (q (w 0xfbc5e785c9161d 0x29c43d487570fe6 0xda404b84e10aa6 0x2ffc21984f101de) (w 0xefc1da8c01038e 0x1d3c07144e197c6 0x3bc2a98a708b93 0x38c432463389e2)))) (q (q (q (w 0x30640548be50e9e 0xfbc5e78b0f028e 0x18cc3d487570fe6 0x2f8c1df84e10742) (w 0x13c40e38bff0866 0x25c600836901de 0x2eb467a8ade81c7 0x2fb40718bb689c3)) (q (w 0x84c21240e38d96 0x14a46184425818a 0x18ce2f78d31067e 0x316c2ba81c90849) (w 0x224c44c88891a7e 0x1fdc41787b1107e 0x28ac5ae8561105a 0x1c7629787c51046))) (q (q (w 0x2343c78bc105ed 0x72416480c50e7a 0x17c2ba83e71762 0x1ba42b0871d04ae) (w 0x20fc449889916ba 0x208c51586ad114a 0x20a4395882f0f62 0x14bc3e2882d0fee)) (q (w 0x34fc66f842485ef 0x20fc44988991112 0x14bc3e2882f0f62 0x19450780c4884b) (w 0x274180880d013e 0xf441af8b91025e 0x20fc4498899065e 0x17c04a896315ee))))))) (q (q (q (q (q (q (w 0xefc1de84250bf2 0x229c45282f7076a 0x2be2062c097113e 0x14c20b8147162a) (w 0xbde077868711e2 0x106e20d80030245 0x51a212c4a90d11 0x1094091471d80a6)) (q (w 0x14b45e386b70b16 0x51c029841b14de 0x27ec3fb843d1a96 0xd043c8879915e6) (w 0x71c27880ef06d2 0x36942dc44258e4a 0x31940a3868b0eae 0x18ec00d80530be6))) (q (q (w 0x1a1c17b88f11382 0x272c43f897101de 0xd0453184248037 0x3bc5f2874f0036) (w 0x267c43f897109e2 0xed40e38bff0866 0xda415583bd077e 0x10242dc89d885ef)) (q (w 0x9ac34385dd15f2 0x276c39486370682 0x1d6c3458a730bde 0x2eec02b85990eae) (w 0x3bc54f82f7013e 0x2ffc21989cb09e2 0x9ae1b482ab038e 0x31941c4842116dd)))) (q (q (q (w 0x18ec2f985bb0d16 0x9ac10082151382 0xaac5c4832f1396 0x71c5ff843306d2) (w 0x13c420d426b876a 0x2f1c35b886885ef 0x200c53784150972 0x1fdc3d5843d05ee)) (q (w 0x1e644ea8af313f6 0x17412f82610f22 0x6c5a5833f00a6 0xbd45f287250e9e) (w 0x13c454f839d04d6 0x10cc4cf887f12e2 0xef41df83b517fe 0x3bc0e38a131206))) (q (q (w 0x10f200dc3690556 0x1ea43ab8a770b92 0x6c463853114e2 0x267c43f84f101de) (w 0x6e1df83690556 0xb9c04e82b71029 0xfbc5c8812f0402 0x1d642f787ab15be)) (q (w 0xd7c08f843d0eae 0x239c2fc83d115ee 0xa41da832f0036 0x23dc4e58bff0866) (w 0xda404b82ab038e 0x6e0718a9f018a 0x11d42ff85290f19 0x14743e281b70e7a))))) (q (q (q (q (w 0x1ba450f8c5b1732 0x275451587ab1052 0xa635683690f22 0x9862cc830d0f75) (w 0x2ea4135c5391259 0x1a2c13042b7917e 0x26cc2f986310b76 0x2b7c2198201042a)) (q (w 0x2d3401488fb1922 0x21bc4b0898f01de 0xbde1b482b710e2 0x11d42ff8529189d) (w 0x1f1416481c3036e 0x1ba450f83e70a3a 0x275451587ab1052 0xc3635683690f22))) (q (q (w 0x1ed416481c31985 0x2d743748a1f07ce 0x20bc51587b10e5a 0x14dc3e48d151046) (w 0x34042768b530a52 0x86c27082191366 0x1ab44378961131e 0xc345d6831f15be)) (q (w 0x18ca1a0c36901de 0x14dc325880f043a 0x34c4374851d0a52 0x1e9c3d48a2b13de) (w 0x338c4d9441b8d5a 0xb1430985a504c2 0x20e44f787470a3a 0x6dc1bf8da1106a)))) (q (q (q (w 0x106c50f83e70386 0x23ec18385f1136a 0x10cc10086850682 0xc346488adf175a) (w 0xadc17b88df0bf2 0x25844c780ef06d2 0x1ab44db887110de 0x17fc2b186e6836f)) (q (w 0x263c3928c4f0fde 0xef41df86ad10de 0x147423a87911456 0x275441487c50a52) (w 0x2a4596813c858b 0x2bcc16281c314ca 0x3bc1b48adf0f32 0xeec219832f076a))) (q (q (w 0x1a2c130849485ef 0x23ec2f986310b76 0x263c10a820d1366 0x804438886f12c2) (w 0x30ac57a8874860f 0xc36197839d171a 0x14e409e8d310ead 0x14418688bf1752)) (q (w 0x47c07783690db6 0x18ca186c32f06be 0x330a1a0c9ef1a2a 0x1d5c0a081c3058a) (w 0x13b45a985370682 0x82410c89b31a02 0x47c18688fb0436 0x80418388df06be)))))) (q (q (q (q (q (w 0xef4219832f05ee 0x6dc1da83bb077e 0x258443789b9136e 0xda4077801b131e) (w 0x6e0718a9f018a 0x31610a820d101d 0x6de47880db16ad 0x203c105821d043e)) (q (w 0x1c8a0e1c0c50f92 0x70c1048219036e 0x11d43e787c91066 0x1ba428e87c50bfe) (w 0x157c51585ef13de 0x30d449487a70f52 0x1ab44c5895d10d6 0x1b9c2b980b0836f))) (q (q (w 0x14cc68a85ff00f2 0x28ac4f787c519f6 0x1e9c3d487ad15c2 0x3ac5cc82f500ae) (w 0x20cc19d873917ca 0x1a2203cc6ad038e 0x3ac06d88f10956 0x32419086888163)) (q (w 0x15c405881410246 0x18042ff874f0dce 0x1f145728be50a4a 0x1eac4148cdf0a3a) (w 0x1e644ea8a2b15e6 0x29fc01780790f22 0x262c4ae886b153e 0xefc4d786ad038e)))) (q (q (q (w 0x27c5c886208163 0x21ac4198be50193 0xed444e898b12ba 0x58431041c38776) (w 0xdfc1ce809f0346 0x68e4c5886b11f2 0x472162cd150f01 0x68c1ce822f019e)) (q (w 0x14cc29282c511f2 0xb9c45e86130a42 0x2f6c5a8851d0f8a 0x70c4ea87ab1052) (w 0x2c446e83d106be 0xed44c5895d10d6 0x10cc19783bd077e 0x217c4d781b70776))) (q (q (w 0x2a7c44e89a70672 0x98402582548163 0x18c458f85bb0d16 0x26a447c85f3073a) (w 0x29fc017820d117a 0xed44d78a9f04ae 0xbe10083bb0866 0xe746158af51041)) (q (w 0x4f208ec32f171a 0x22f40738b510eba 0x47c36d8051023a 0x32208ec32f06be) (w 0x2432064c433065e 0x330c38d879901b6 0x340427680c917ca 0x86c10482191352))))) (q (q (q (q (w 0xd7c08f811d11f2 0x80401788dd07a2 0x10cc19789ad0162 0xed41dd83bf077a) (w 0x262c4d781c7036e 0x269c42f886b12ba 0x38c54f801b113a 0x2dec00dc339012e)) (q (w 0x2c602f8d66805f 0x32644883391a7e 0x127c03087330fad 0x51c0558c1d086e) (w 0x38e27884c10b02 0x4762c9879d0b99 0x1c945de87d70af1 0x71453087928347))) (q (q (w 0x13c42978be70fe6 0x5e44a841b781de 0x251c27880c9005e 0x25c00d88911292) (w 0x7c401b880c8037 0xe6c2c3834d019e 0x10cc1938a2506ba 0x2032017c3b50776)) (q (w 0x22220bcc2230462 0x17448741c38c7e 0x95600d8b7e845f 0x9423982ef1945) (w 0xfbc1f48c5b1732 0x276c3d581750982 0xdb43ab87590ed6 0x9407142c581d2)))) (q (q (q (w 0x1d643fb81750982 0x1eac3d7876b13b6 0x13c402f83e90f52 0x38e29880e9038e) (w 0x193217bc2ef1419 0x1f443c6808d0d6a 0x1bb2046c49f0fa6 0x15ea183c46708d6)) (q (w 0x19b459d430d8bca 0x23621b808c8683 0x307a210c01d00e9 0xfe4046442581ae) (w 0x123c0a384c1183a 0x1094046c4f11842 0x119e27885811476 0x119c0558425028d))) (q (q (w 0x1d643fb81b90b02 0x1eac3d78a2b13b6 0x13c41f687a70f52 0x1d640464467838e) (w 0x1ea43d58a2b13b6 0x13c42c08a3b0f4e 0x10940e38c3508d7 0x1fec3d88c34892b)) (q (w 0xd0224ac4950973 0x29643f984e193b6 0x2af22b8c5610372 0x15c424a80af0152) (w 0x71c2788467084a 0x8b419687be88cf 0x29b41aa834f0462 0x15e607f88c4892b))))))))) (q (q (q (q (q (q (q (q (w 0x295c66b80371901 0xfa2bdc49514da 0x29840a345878222 0x1eac3d787590fee) (w 0xac44e886348b4b 0xac635e85531202 0x8c07f81110f81 0x622ddc8ab1196)) (q (w 0xd4c3a185c98222 0x154c48082b10046 0x1af419487050dba 0xfda158c5210866) (w 0xfde45980ff0222 0xdcc36580971809 0x119c29882b10af6 0x2bba158cc0104aa))) (q (q (w 0x119e0e38bbb05ea 0x306a2a9c0ff0b91 0x295c04a803703e6 0x365c2bdcc1f01a2) (w 0xca435e85c9870e 0x17361da83bb0866 0x11aa158c2550562 0x1fdc0e384f10ae2)) (q (w 0x5ac00a446b8f5e 0x8fc60d86270c72 0xd8404a803703e2 0x47c19486bd14ae) (w 0x1d6429081410dba 0xbbc1f687ab08d6 0xa6c0e384f117fa 0x620b5c0d70d7a)))) (q (q (q (w 0x8fe53687050af2 0x8fc5fe846702d5 0x35c2788a57006e 0x1d4c261416b983e) (w 0x1a1c192828907ee 0xddc1bc81f10ce6 0x50408f810906c2 0xc9c60f8a5701ae)) (q (w 0x1fdc2478bf51476 0x1e8451589db0eb2 0x1e9c3d487ab0f5e 0x5ac21986b907d2) (w 0x11aa084c1c709e2 0x14c40b5cc290b4a 0x71c278810901d2 0x300412a82b10b9a))) (q (q (w 0xdc11f8bfc8213 0x8fe1b68c1f14ae 0x2ff416c842d087d 0xed4516855d02e2) (w 0x5c408d80cf144a 0x307c52b8037047e 0x95404b810906da 0x5aa084cc0109e2)) (q (w 0x3a40b5c1c709e2 0xb7c1b7423f8a62 0x1c40ba42b181aa 0x16443b58da113ca) (w 0x1ae43d387a91456 0xb7e1d6886480e3 0x14c407483bb02d5 0x232c02f890082d7))))) (q (q (q (q (w 0x1a7c5f08b08864b 0xe6c3658c0486df 0x8c4111801886f3 0x17dc1b789be87db) (w 0x1c41f5436f8bba 0x9e413e824305ce 0x31e408d802d06de 0x10b44e2843f07da)) (q (w 0xb6443d896d130a 0xdb4192837901c6 0x29642ae848d02d6 0xeec16f80e90a62) (w 0xeac1cd84330d72 0x13c40e38109075a 0x2edc12a8c01012e 0x29b46ca8ba6805b))) (q (q (w 0x1af41cd85c880e3 0xed41dd8433064e 0x42635689f481c7 0x1a6c30d830716bd) (w 0x103c39786cc84ab 0x294c24f861504f3 0x1ab451d858104aa 0x1c943eb869b0a5e)) (q (w 0xc1e088881484ab 0xc9625a812f09c9 0x2232117c22f0289 0x247c356809713ea) (w 0x20bc396822e86df 0x14bc0e384f10f8a 0x47c466891f0d36 0x10cc19783b506be)))) (q (q (q (w 0x8d448c422f8776 0x27c032825504fa 0x4bc180809d0ff2 0x242c42788511722) (w 0x21540e384f11222 0x17e41af83d115ee 0x25c4468711045e 0x247c34d852f0d5a)) (q (w 0xcbc1de83bf076a 0x8be1b783bb0866 0xdb448e805f1199 0x25c446822f06df) (w 0x222c3de88a0845f 0x307c47e82270456 0x2e821bcc327069a 0x1f1444589ef0f52))) (q (q (w 0x221a1fbc8a70752 0xfdc34d88b506f2 0x6c11788b5110e 0xb4453869b0a5e) (w 0x7c447e4379812e 0xfde1cc8c1f14ae 0xbbc44583970441 0xfdc44381c107de)) (q (w 0x1f14417812f0f62 0x10cc1938a2506ba 0x1a6c1bc83b50776 0x25c45388890a5e) (w 0x88600d802d045e 0x71c27884670119 0x1ea44ed87a71456 0x1c72046c7ab0eb2)))))) (q (q (q (q (q (w 0x1a7c186437981da 0x5e45578c06861b 0x10b4451843f0c96 0x192416483270bb6) (w 0x7241f38a750aba 0x1fdc44b8b5d0dd2 0x15d451587b10e56 0x208c4178829105a)) (q (w 0x20fc11088990da2 0xb411780970212 0x1b7c1ef84b70036 0x72629786ad0d36) (w 0x119e36889f117b5 0x1a6c3f989ef0f89 0x9543e6446b8a5e 0xed41af80cf007e))) (q (q (w 0x13c460c83bf077a 0x8e41a78037038e 0xca41cb834d044e 0x1f7a01fc3bb0866) (w 0xd3c06b803f07fa 0xca429786ad072e 0xfe27883bb0866 0x1740a28c710ead)) (q (w 0xfc1af811f11e6 0xed429786ad0d36 0x71c1dd84330652 0x4bc3e0403f89e2) (w 0xd3c01b822706be 0xca41cb8ca9069a 0x1942fc8ae2893f 0x18843df89010462)))) (q (q (q (w 0xd7c1e88af7025e 0x127c4658b9116b6 0x10cc19483b5007e 0xa1c153403f8776) (w 0x126c5e284210c32 0x3a40768d0700c2 0x1d3c0918b0f028a 0xbbc5f2873d0e62)) (q (w 0x2f6c6108c411a3a 0x1ec4396878b0e56 0xfc368882f1052 0xefc1de86ad0d36) (w 0x14bc0e385811832 0x119a01fcd0d09e2 0x11ac2c0803f015e 0xb411781c709e2))) (q (q (w 0x14bc356869b0036 0x1b7c1ef84b70392 0x22942fc827c807f 0x20341f7806505ce) (w 0x4bc3d8809d02f2 0x221c41781c11722 0xf4457b83f70da2 0x8845ad835f06ba)) (q (w 0xeec2198329007e 0x8bc04b81c9076a 0xf7c25b801b005a 0x14bc356869b0dbe) (w 0x235c02f8984807f 0x22ac02f88c480cb 0x35c074834f0732 0x5e6032843b027e))))) (q (q (q (q (w 0x1cb439587f70b02 0x47c4178829105a 0xeec1af84330da2 0x14bc356869b076a) (w 0xdb419384f1038e 0x8860218a5e8393 0x211c4b983230d75 0x21ec12a89be8843)) (q (w 0xd44210805f0466 0x35c07480ed0866 0x126c110813f02f2 0xb2405780650876) (w 0xfac6208d1d0b02 0x1cb439587f70dd2 0x20b43d08a2b0f62 0x1b44411882f1052))) (q (q (w 0x12342b0855f0392 0x71c2788311064e 0xb4117809706da 0x1b7c1ef84b70036) (w 0xfc29786ad0d36 0xe5c11c834c82f3 0x38425487de84ab 0xa9403982870e36)) (q (w 0x95444586190552 0x16041fb8bc5110e 0xef45f2835d0866 0xed41f083bb07c6) (w 0x1fdc6c7882f0f16 0x1a6c29786d1105a 0x226425d88a109de 0xc9c44986ad107e)))) (q (q (q (w 0xd3c53588fc81c3 0xfac0e088870732 0xa1e12a888b05de 0x222c2f986310cd1) (w 0xb9c17788a50932 0xf8627783eb0b02 0x1f7c60382891729 0x20a439588230f42)) (q (w 0x13bc34d852f0da2 0x2892144c73d0ec2 0x4bc4f584b50562 0xd4411e822b1982) (w 0x228a158c32716b6 0xa241158da11572 0xac406b811111fa 0x7044438c8b1116))) (q (q (w 0x1924143843307c2 0x228419380e10dd2 0x1b7c25b83df0976 0x28ac44c8893107e) (w 0x363c41787b11046 0x225c27781b90622 0x1ab4368882d0fee 0x5e40e1869b0a5e)) (q (w 0xb41178097007e 0x1b7c1ef84b70036 0x239c02f89ca807f 0x2702070c8a706da) (w 0xbbc186890304aa 0x1740a282630eae 0x47c27881c7130e 0xed41ae824306be))))))) (q (q (q (q (q (q (w 0x5e61dd89390652 0xca41cc8bfb0699 0x231c298817884c7 0x24e4194835d04c6) (w 0x2bf20bcc3b50776 0xd3c18680d70eae 0x13c412a83971382 0x280404642898652)) (q (w 0xbbc4638a290732 0x261c1448903047e 0x71c51d81b90b02 0x229c070817909e2) (w 0x8bc194803f012e 0xf7c25b801b005a 0x3840bc84b90dbe 0x8bc01f8097114e))) (q (q (w 0xf7c25b801b005a 0x17d4578408d8dbe 0x2054315890305de 0xd341a7803701ae) (w 0x231c1cc8263174a 0x71c194808d0a62 0x229c070817909e2 0x6c117803f012e)) (q (w 0x1b7c1ef84b7005a 0xdc1138cc0811b 0xea41a6834f174a 0x1d643bf8c948513) (w 0xc365d082ef0f56 0x20521f0c4f1038e 0xa245d2832b1806 0x1741f089030752)))) (q (q (q (w 0x231c0bc8881130e 0x384046843302d6 0x25c453801b045e 0xf7c25b802d007e) (w 0x89c40a408d8dbe 0xd341a78ba5006e 0xc2440a41798752 0x1bc1738499013a)) (q (w 0xfbc2c08b91025e 0x1dac3d587f502ea 0x3a458787570eb2 0x47c13181e1118e) (w 0xf441af835d15ee 0x13c40e38881076a 0x8bc04b80e1114e 0xb404688e70036))) (q (q (w 0xfc36f83df096e 0xa261cc8cac80df 0x231c11f853100dd 0x8bc07088a70512) (w 0x23447380970036 0xf7c25b802d007e 0x176c4e3406f8dbe 0x16046c7849b1552)) (q (w 0x1fdc375897110fe 0x19240e384f10f5e 0x30d43d38a2b0dd2 0x24ca144c3bb0d72) (w 0x2aa438f80590ea2 0x21fc2ed89c70c96 0x13c40e3899f12e2 0x14b437486490dd6))))) (q (q (q (q (w 0x2fd451d89870512 0x1ebc51587590fee 0xeec61a87a70f56 0x71c03784330d72) (w 0x25c07088a709e2 0xb401f808d11ce 0xc9c36f83df096e 0x12dc016801b045e)) (q (w 0xfaa01fc6df07be 0x1d9414f838b077a 0x7044bb815d02ea 0x2cf444588870952) (w 0xd3406b83970732 0x8041b9832906a2 0x1dc43d88899107e 0x6e4414872b105e))) (q (q (w 0x1a6c3e2882d0fee 0x1814328406f8a5e 0x102c5638aa9059a 0x1e8459e84c10d0e) (w 0x1fdc6c788290e56 0x1ba42af84ef105a 0x208c51586ad0776 0x236297869b0f8a)) (q (w 0xddc16681ed0921 0x9c1a8831b158e 0xeec374808d01ae 0x6e42af806f0866) (w 0x225c2778d8f0622 0x20b43d08a2b0fee 0x224c44c87c51046 0xf7c36f8097107e)))) (q (q (q (w 0x1ab434d803f0402 0x10ec09f41b98a5e 0xb24057822100ca 0x1cac1f585810dd2) (w 0x1d5c3f988350952 0x2a143ef88290f52 0x72463c80d70f8a 0xdb4188848d0ac2)) (q (w 0x25c0dc81c709e2 0xfc10083df0dbe 0x6e629786ad0d36 0x10cc1dd808d16b9) (w 0x31e406b8bf700de 0x1fdc44b84ef1b1e 0x20a44168a2b0e56 0x20fc44987c51046))) (q (q (w 0x80436f83df012e 0x1be297869b007e 0x2f6c58780af0441 0x1f7c3d487570952) (w 0x30642c080d7150a 0x10cc194846b06a2 0x1ab41dd83bd077e 0x27d427881c70a5e)) (q (w 0xfc10081b900de 0x8840a2406f8d5a 0x2e645ed8d1d04be 0x20a43d8872d0e56) (w 0x14bc34d87c5105e 0x2232046c4f1038e 0x244404640af86de 0x9ea046c3bf077a)))))) (q (q (q (q (q (w 0x20bc5c8872d0602 0x2144297869b0f8a 0x1b7c1ef87110bee 0x6e619781c70d96) (w 0x208c37285df100d 0x1a6c3e2892b121e 0x24642c4852f0d5a 0x13c40e382010372)) (q (w 0x2334127891b0486 0x25c44680af011a 0xcbc1da835d007e 0x6c03783bb120e) (w 0x23636f83df096e 0x223404680af0211 0xf7c25b801b012e 0x239a037c06f0dbe))) (q (q (w 0x236453836d00be 0x1eac0ba829f07dd 0x2c3c3ab87590ed6 0x14c408f8711011a) (w 0x240c5d488c7144a 0xe6c1cb8399114e 0xf7c1a8834d01ae 0x1b7c21983290402)) (q (w 0x2c1a084c3bb076a 0x1fdc60c41b98652 0xf7c04b81088393 0x426037803f0dbe) (w 0x231c11f808d0e21 0x6e41a688a70732 0xf7c36f80970652 0x424037803f0402)))) (q (q (q (w 0x25c25b8ba283db 0x7b403783df0dbe 0x8fe18388c6845f 0xf7c36f80970385) (w 0x126c55441c3845e 0x322409c8837093a 0x9ee25b8c048273 0xa262fb86d90b81)) (q (w 0xe41448139137d 0x2714216843f0236 0x17c16c898512da 0xeb4193855d04f6) (w 0x10cc63c86b90a62 0x12dc52b82df145a 0x17c43d413989e2 0x70c0708139108e))) (q (q (w 0x8041ef86df012e 0x7b4084806f007e 0x2f0c45340e1845e 0x47c3ac8b0e8273) (w 0x8fc61a8a810f56 0x231c4128c7901ae 0xb7a0e1c16b11ce 0x25c09c81c302d6)) (q (w 0x8bc07083df0dbe 0x1bc08481ed0866 0x80452b803f0402 0x2dfc48f403f807e) (w 0xf7c25b801b00de 0x205a01fc03f0dbe 0xd7401b80cf03e2 0x1be52b8a25183e))))) (q (q (q (q (w 0x386177853918e5 0x24c419483b500dd 0x6c01f89170776 0x42636f83df096e) (w 0x2ea434d86ad01c1 0xe644dc88fb117e 0x24c4084839b072e 0x12dc00d89170776)) (q (w 0x25c01f889f06da 0x307a070c3df0dbe 0x8ac55d416b988a 0x26dc2f9816b0387) (w 0x26cc4f786cf0c26 0xbbc5d082d50f52 0x6c5d5891683db 0x23ec36f83df096e))) (q (q (w 0x6c48b816b007e 0xdb407082b702e2 0xb44dc8097113e 0xfc36f83df096e) (w 0x1ab415b817103da 0xdb401689b90d36 0x245c0708097113e 0xf7c25b801b007e)) (q (w 0x6c48b8cdd0dbe 0xfc36f83df096e 0xea415b89b882d7 0xf7c15841ed8756) (w 0x184c0e18c450dbe 0x27bc6b289b70be6 0x5c41cc87a91366 0x1a6c15b83e705aa)))) (q (q (q (w 0x7b447d82ef0d96 0x227c1b680e102d6 0x6c01f8917012e 0x70e36f83df096e) (w 0x1eac3ac8c8512fd 0xeb445f8ba907ca 0x23ec17781c31372 0xdb4070816b03da)) (q (w 0x227c25b801b122e 0xfc1ef86df012e 0x5ae02f89b681c3 0x227c0b58071056d) (w 0x12dc00d8917012e 0x38446f86df07be 0xb2038c109007e 0x245c03889b919ba))) (q (q (w 0x1b7c1ef84b70036 0xeec498402d807e 0x19c2038c39703da 0x47c0a0813d09e6) (w 0x5d4179807306be 0x1ec4396877107de 0x14e407486d1105e 0x22fc5d4869b0d5a)) (q (w 0xca41cd83991372 0xeec1de83bf1262 0x1c447d898f076a 0x9dc1248c448213) (w 0xa1415341c398f2 0x105c20a896700ea 0x158a03ac86f131e 0x1e2c5ae8075177e)))))))) (q (q (q (q (q (w 0x1874411882f1456 0x8cc05f89b31516 0x13b40e18201159a 0x26dc3f785f90d52) (w 0xb9c17582f30e4a 0x21bc4c783e71826 0x24c40b8807111f6 0x5ac08482b70732)) (q (w 0x25c44f80e111be 0x6c01f8917005a 0x1d636f83df096e 0x8cc1be8c4518f1) (w 0x1ea44f78a8b1366 0x1c447d832700ea 0x5ac08482b702e2 0x245c04b889f005a))) (q (q (w 0x1b7c1ef84b70036 0x364c01f80e111be 0x89c3e0402d807e 0x1efa01fc8cb046e) (w 0xfc11682230462 0x223c1cb888a807f 0x1444254815c80e3 0x2fe4ac802c80eb)) (q (w 0x17845ec40e18126 0xe6445541098b12 0x2fc4446415d919e 0x10ca070c0e107be) (w 0x3841da83bb146e 0x34c01b840481c3 0x34e29181b90f12 0x2b4a0b5c5290da1)))) (q (q (q (w 0x88e45181c389fa 0x1c2c2e185a10bf5 0x8be01685070d52 0x28ac5ae855d171d) (w 0x8f400c42318a0e 0x31e4092823f8456 0x141c0eb8107029a 0x8c4389414d8e16)) (q (w 0x10b40a688c50a72 0x170c34d86ad137e 0x2fc117802d0e16 0x1c2c38389cb01c2) (w 0x2fc0168273005a 0x9de34d8a10845f 0x101213dc1bf1129 0x2a04144c10b01f6))) (q (q (w 0x4ac5748a31012a 0x2d6214fc32709fe 0x4ac574829f1502 0x9da14fc32709fe) (w 0x103c153c53918da 0xade34d89bf118a 0x2ba433d82510511 0x1c2c2fd82c995ce)) (q (w 0xf7c28380950d52 0xb56193802d0dbe 0x29a2153c69b054d 0xb7e545861d0422) (w 0x230c5ae8aab04ed 0x2ba45c781070aba 0xb42838cf7085a 0xb5616a86ad064e))))) (q (q (q (q (w 0x25438382c9138d 0xc9c1ef85070d52 0xb2616a802d0dbe 0xb561ef86df053d) (w 0x1b7c1ef829f0591 0x2fc117829f805a 0x2e4c29140e181c2 0x141c67b422f8d7a)) (q (w 0x1aa438585fa8593 0x2472183c50705d7 0x384016870b02f6 0x2fc139802c81c3) (w 0x1ffc3ee40bf81c2 0x386545861d1052 0x9620bdc6ad054d 0x13f467b42a786da))) (q (q (w 0x10cc63788c48623 0x103c4808ca9182e 0x27144e589bf01c2 0x4cc02f81c309e6) (w 0xc6e01680bf054e 0xc6a1b7c853197d 0x2fc01682a708b6 0xb4153805f130a)) (q (w 0xb438380bf0266 0xdb405888cc854f 0x2fc15383690266 0x57c06a40b187be) (w 0x141c45240bf825a 0x24c11840d585d6 0x1ab401682771046 0x272c2168107118a)))) (w 0x93914a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,974901),(2,14942159955973048942596),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,131952268165252),(13,76775054641742657115570229),(15,1035930730243580061),(17,102815948365981),(20,231232853102051010385962577899660846315608738462113798),(21,869290396399902854),(22,1008876143438897217),(23,76471236496596944869122072),(26,125358017388685),(31,815242252061605928),(34,49187399129987718734547296325957074952),(35,459406197741830160),(36,7969952806080905289881),(47,132502493790265),(48,9740205152083120300036),(49,7969714099905478402181),(50,83567716016168),(53,1044941228167471256),(54,5152358504695218541333062987612313),(55,8264997132317320691808),(56,6973684494961540956184),(58,10404346509174138716187),(59,990910679573217413),(60,126710229215432097226422660199090496280484685690361199054863671302),(61,107598678076772488548261924),(70,9298244464231016046649),(73,41875550215036853859685914157905354776),(74,17047224455),(75,1144037463540572278),(76,20771337609745775615846075549136060422),(77,1031441424804159622),(78,95668115996806),(80,95044101740926990575655208515817080290632987318616070),(83,693273020692386448246155976724),(86,29233534136493622385881975315623118314917106745350),(87,810731500172943412),(88,572022029566877753),(91,129207918698628),(92,76473782489601626667851933),(94,1144003375592882181),(95,7748434239113395339411),(98,2211045117290069552543043246432293),(100,864774695634280501),(102,124824616366432827151122451),(105,9335070417629304078470),(106,8855473108654306426904),(111,8052879218775196943829091290947590),(112,38388006922709196346040365),(113,76776124462820892407767103),(120,71947041425103900986016088329340297222),(122,38387674710155991842136105),(126,990910679572750483),(132,107598678076772488548032553),(140,8855464092647414898713),(142,8560329707622122340521),(145,152834129715218),(147,118758598451347),(154,108203214751036998446268454),(155,693273020692386448246155976712),(156,10201563160),(157,76775202269751642232078534),(164,53198971810228306418278551),(166,1031448021873959065),(167,8412688192243150135444),(169,2832537682726624852710283599872585828775657606),(173,103065206019002957306298388),(174,6973684503757633945628),(181,14020088513050675208277),(183,465521675725584822268471689356),(188,9297974262550314066044),(189,38388006855146405641093149),(193,1148544912666878115),(198,1711436584656314445),(199,792376530320781444725915140127),(200,12986944727638819987479),(206,8560329705974532554918),(208,797232802361991302),(209,263409272937642501940649484378308195340484861755523078),(212,619035913036677177452637946002),(213,139653010940059),(214,9371954901324368175222),(219,309514329408669446731498463249),(220,139100771754148),(225,15503990953),(228,1932097572362117152),(229,11601962820216946878485948419953238019131937325062),(231,1013405584475791494),(233,1013405584475758726),(237,584365431650461100515561529484),(238,9408695264887715373203),(240,1008911880453062808),(241,37178453918299658727628836),(243,38388006873144859285667876),(245,89464347826477860678557704),(246,304924407444105785802163019478566166790169),(247,124825206662251983023669283),(253,124807321895075),(259,1393944954803470532306562123364968728857985028),(271,11419197076555677939049360733958707010131013451780),(272,2877899257575767162896),(273,1013402835092291608),(274,118761551216711),(279,5132009235448043028563448061722770),(285,8671001134076987064454),(287,1080989816798355602),(290,1324114368627277863),(291,1126003273486426285),(293,1040434329870950557),(298,1031427131153203373),(300,15100870696),(304,619042866131027389897327747206),(305,9298001285796943077500),(306,1416248423091988033481182587699682476560818212),(308,97020134199069293020495880),(309,314474552046588807581108797469),(311,140199075184697),(313,15100879001),(315,1711436586065502237),(316,20771662175345689855908208085115150372),(317,11806208975237504278545),(323,435599482603439360429872265861721431023640),(324,7785341239708695568518),(326,16913277052),(330,534854480056560543610554261638),(332,4787228078621724427735860405092492),(335,448180540319912394638469111870),(341,4612122914324245553177),(343,1144042962843959422),(344,76776087735971982475698324),(345,71636086715060426458071173),(346,93394131773725468516982820),(347,4868342852687034235629198266482761),(349,8671001142324062691491),(354,3133427579123855402170244827257285444032995334),(356,127008962781337),(359,815240603533221972),(361,2576175540642705705175091887144992),(362,8301850077620853530689),(363,129757741392035),(364,15503532188),(365,3568249913155088812064343509009544805508907014),(366,628941851350168897899961024675),(367,314474553190462601977850601513),(368,76775645036654204836135110),(369,8449568151996413976710),(370,287234733911821993950197489705),(373,1035953273722044584),(376,90673421170501635002310673),(379,732891031327407791653662302216),(381,58337570675921678262050950),(382,117110941851805),(383,122059079704743),(384,1085464828318040198),(385,106115422822557),(387,1035953273721651353),(388,62870636635070970534658181),(390,30075568417629788494987425366887571464),(392,15504023777),(393,128654404575399),(394,4612122914324044128281),(395,594281343638853625652685619364),(396,14497235079),(402,14899937427),(413,1387139475112755220),(416,12544339963460102823956),(417,37782510914145868839157785),(418,107598235323386771469148165),(429,12752142471),(439,8560050449808729768085),(440,8560081976655388778629),(444,693273021504043192437245681669),(447,193133457167108237248782532614),(448,1080990369708310633),(450,855787295844155546),(455,5152286702964014169661390554677405),(458,1076465876877131927),(471,2474746160557239841456742784737316),(484,7121289991997915218074),(485,869299743993495686),(486,106115691053190),(487,17047494782),(492,140199679353001),(493,1148515772857000080),(494,41874333087229187229039169096309547060),(502,1080963427713982610),(507,842272647329062936),(512,887298196832829572),(513,109412279795844),(514,950348591616016516),(515,1022406185653944452),(524,11953868503918762827780),(525,16120375857754640730406887427721876629759675142266378432708614),(526,1053968221517553861),(530,12617949205),(531,125358017388676),(533,21878325319),(534,1884359),(537,1523770),(541,841827035144221047638863323145),(542,84628386424216047893815318),(545,812120101089506725772310945817),(546,8560158537849054044293),(548,1085496718316232877),(551,14942340130748496445506),(552,103366241001625),(553,923326993851793540),(556,1703885830509216145507382959587332),(557,15369773225),(558,986377388634980484),(559,1058434982672908420),(561,128657491853447),(564,45037099016155850905133138),(567,19948530537359028045004804),(579,172884213936240866156669451851383288602630),(580,314474553190408551636637728836),(583,210015244378174),(585,15369314457),(586,846776247090577452),(587,127007888580761),(591,855786745685712936),(593,131956429430988),(597,1787978535727161362),(605,20771662138204163540983990606809604102),(606,71333560125763489279156357),(608,12544200349672429617172),(612,284361177756170221796309551647464946200717684679688196),(614,1843272),(623,128108541059174),(624,15385138550811373772820),(635,1053966022762799317),(637,5071181823651981825033096855437474),(644,517250301749810843667535316035428029693958),(645,115457101795695840377659454),(650,121510733480134),(651,8154447273364238590130),(654,1711437685778710636),(657,1139534964633067701),(659,106390158035981287140098077),(670,2150173130585465956269840052797468),(671,230483558957223623723880102295105530239482859937120260),(673,9372085523309976527017),(675,118759269539972),(681,1080963427244155029),(683,1135030266232471708),(685,96717644530285398754402329),(690,1576329145188302878),(691,127008157163689),(694,1144037465621479582),(699,19275915537287626663686616996913905672),(701,628949104905095594524336808091),(702,69219268129524795267235936),(703,15436882022),(706,102763085447249917576388681),(707,6678451024144154902535),(714,1062978720246833316),(716,9224214305103387164806),(719,1053968771944571042),(726,13134568226422339960868),(729,76775276056727937070284948),(731,12550717590),(733,56523960545025250742829084),(735,1067479020399337635),(738,68614657803417266240544902),(743,127558852591779),(744,8818584123553336336530),(746,11363446580123690835993),(747,869292596295499910),(749,15973802153),(755,1085494519158710445),(759,3416373),(760,127005405552804),(771,128452869835063674763231274),(774,619026846056096037842839535750),(775,97867340628112),(776,71949171231644356034646393823357567001),(786,72543814273084859612110904),(798,1711436585864274005),(801,8855504637150434468012),(803,314471831225597886820583243808),(807,534847829414918055874192785541),(809,1648386740300103726),(810,7121285480700699680902),(812,1139513522210021539),(813,37782916796574630708224025),(814,869292046472691846),(815,58337681405928465400856710),(816,869290396399935622),(817,628942759225260356822481027206),(818,15503532185),(819,1144040759390822424),(823,12544182333623511719955),(829,8597223188623923757209),(836,124826092412252981700476978),(868,1144037465151553689),(873,208915598770268),(875,8560320691625230835845),(877,1085462629294833800),(880,15302664292),(887,841892317138444206068432543769),(890,7121240442505805373574),(892,15101231188),(906,262470492148165809933201719312),(907,14499438098204019703812),(908,1825580282690812405835944039596036),(909,14647012050793696116740),(911,14794766178158820032578),(912,14610172612439680614406),(914,15089787958356128956422),(915,131953006452788),(917,3449173),(918,3547417),(920,3252489),(921,3350793),(922,465521676315952699018717667461),(923,869292046204256390),(925,127243058301481241373081635),(926,14462598659850004201478),(927,1801489334609272850),(928,2150183033198643116711202311913476),(930,3481929),(931,3481959),(932,3252501),(933,70730573135648049870381204),(934,3136320309993406652420),(935,3252503),(940,3449113),(942,3121433),(943,693275741144415467583658205204),(947,3350811),(949,3416349),(951,3514653),(952,3547421),(953,9298244510967307911292),(954,3514697),(955,3449161),(956,66498779121444518171295876),(958,3350823),(959,3449129),(961,3547433),(963,3416365),(964,139100771754132),(965,3547437),(966,14499618272979467206722),(970,140202900865211),(973,3547445),(975,66497819940297229112336524),(976,3383611),(978,89070240825416),(984,3547457),(985,3252551),(987,3252549),(988,17046683744),(990,314474552636884617939814555689),(993,1144003375592931454),(994,1711437685778710620),(995,9224227824150619988131),(996,14610298737421724516418),(997,517249968956006826527591291397097729949702),(998,1026909785281298532),(999,15053020595190753755202),(1002,8117526774614708166789),(1004,729668911339962396),(1005,779215655408902277),(1006,13134568225872584286281),(1007,37783433282890696774795284),(1009,37782916756040584928665625),(1011,732891937394506636878170759173),(1012,12950091770787864870978),(1013,1801509126556827678),(1014,954852191243370580),(1019,3514721),(1020,810737003167514676),(1022,3416421),(1023,3449189),(1024,3121509),(1026,588039170568839486738460496904724199129156),(1029,864780198695960640),(1030,729666712316706840),(1031,269902968788186869195566759980),(1032,1026915284315185189),(1034,1134996176338190460),(1035,1008895386771816544),(1036,8560320698772056490117),(1037,9224218816401005355167),(1038,309517654655852325396332036132),(1039,11401164267690621059134),(1043,139100369035427),(1048,3137845),(1049,65969186582489334403039671526820618246),(1058,8080516166485946712196),(1060,66801232054392092378579076),(1062,990909029164671124),(1068,12953542822),(1069,17046683772),(1070,17114292374),(1073,2089056),(1074,16979820572),(1078,619035913626977496358974627987),(1082,1053965472738410592),(1083,16174981289),(1084,972894631593811989),(1101,8634107674520561860821),(1114,314474553190431056988847144989),(1117,631425288764845945698136006820),(1120,5111731767930927968618614777880617),(1130,1067470223769706644),(1133,15637995689),(1144,14647012061241271173124),(1151,311989604766107510881617313798),(1161,71335257478451739890499797),(1170,217897094246444150419315933192),(1171,1144040764223455385),(1172,2576175540340474259265989263163417),(1173,309521886338924840862301749280),(1174,314474552304933298255260221472),(1175,309521886338974385956365025316),(1178,8052879218775196943829091290873862),(1183,140200283291802),(1186,75566313316601913243377842),(1195,1126029114828538034),(1196,15100739608),(1197,127008090267801),(1199,107598788725701835930017828),(1204,14497145001),(1205,65289853518020815200002196),(1207,15436783769),(1211,85838345315541998721253396),(1213,7969714102104837202053),(1217,1053967671761666148),(1222,17114382489),(1224,127006345076886),(1226,1144052859253260407),(1228,12953542809),(1230,75565722854139123649912966),(1232,1139529467276206237),(1234,8634071639123788275764),(1257,1711436585663037499),(1258,3449141),(1259,2150158270771006118228631549427716),(1261,3416405),(1262,3481957),(1263,2924853),(1264,314474553301111532426422059033),(1265,9372081023559176749248),(1266,25942680003081725013854013281011702741382419578886),(1267,2629929),(1268,1053968771944571045),(1269,1360019),(1270,3383655),(1271,3416445),(1272,3121473),(1273,1445724208050896988),(1274,309521885637894506920878211097),(1275,1715907196317270048),(1276,11363716799401210322964),(1278,3121461),(1279,93091568209845899315527721),(1281,1085493419445690532),(1282,9372081019710147657897),(1283,93091568007182266615046185),(1284,106390084249006641569333277),(1285,38388006855146403896139805),(1289,19647110842789501572743188),(1290,842272647731773588),(1291,309521885785414416314422108201),(1292,122060287942854),(1293,1126024166355148978),(1294,1900757),(1295,11806208975238309609497),(1296,137454121820338),(1297,1139534964633067698),(1298,12752167062),(1299,2072648),(1301,3383679),(1303,314474552489441284032781615133),(1304,118761350283417),(1305,8449599694789078581381),(1306,12752142489),(1308,117110606307475),(1309,106390158035981287140532256),(1310,118761551610006),(1311,108205022599511317783584838),(1312,21103644591356310488466182758950109190),(1313,15571001497),(1314,117112082825364),(1315,309520072655024979795715162144),(1316,14765695124),(1317,8302007727800892760212),(1318,2535519103596072255525511036608534),(1319,1135036313747824796),(1320,948297132778747783099900665892),(1321,2150158270771006118235229424582662),(1322,1085493417432350883),(1323,12617949348),(1325,63473212966842433501781209536843579458),(1326,7859114700806403817619),(1329,2629941),(1331,103366240968851),(1333,125906699329699),(1334,103366241099939),(1340,1026913077574344741),(1341,106114617516182),(1342,299484376366985256033329863855825597407268),(1345,11806208971939237928992),(1346,15385147560759205765140),(1347,1715907196317204512),(1348,1711436585662906427),(1349,1711437685778587693),(1350,8560320698774942154884),(1351,125358554120309),(1352,6936791021115491508372),(1353,140199679221910),(1354,6936791021115491385477),(1355,8892375578158967365768),(1356,11363757331797856657428),(1357,1062977070912282820),(1358,309521886338924840862033125405),(1360,71333560175307484032245923),(1361,1035930729908027542),(1362,12953542806),(1363,41875347296859793057666902220791292051),(1364,34894767854672817126366638836999545505940800405510),(1366,115459721359460046180343870),(1368,37178306330818128227246116),(1369,99516809420947),(1370,7084364968756828586048),(1371,9224227823600461521050),(1375,208915598639155),(1376,517249969381964668627612078815670905651204),(1377,5111763961927625013061165240360985),(1378,1720444882952634419),(1379,11585127269531094761514),(1380,940937193163764738970788470804),(1381,11363716799401210322980),(1383,123709756735686),(1384,1026937827122905220),(1385,15503917225),(1386,311984466277949301900057903110),(1387,106115422920868),(1388,995382389537726610),(1389,11363757330148387864612),(1390,309521885453440587977176940564),(1391,11363577186163292930073),(1395,11946737817),(1396,118759202431124),(1397,93091568020694714965925929),(1398,2629913),(1401,3514649),(1402,8080529691580627828893),(1403,12752068771),(1405,1031430429688086701),(1406,693272114366956623696335413268),(1407,139653614968958),(1408,17047724158),(1409,102762421346446116274118676),(1410,1143983581363347525),(1412,102762421346442267177754644),(1413,102762421346442267177951261),(1414,1900697),(1416,128454530014980119596441636),(1417,93091568047714662321692692),(1419,1053962173263855674),(1420,11806208975238510911513),(1421,2109531549725297279084583215955976),(1422,13134644787066249257001),(1424,8449455562006669402260),(1425,257511175282179366483094929416),(1426,127006345150633),(1427,71334187369105191335133341),(1428,959370086871089309),(1429,287228687880555185774088364040),(1431,786496),(1432,106389051208817216625811481),(1433,126035128817723472588546068),(1434,1031448572636504228),(1435,139653614477438),(1436,539070742415733368559597862355100313452550),(1438,102763306790159455309414420),(1439,102816485187732),(1440,37782916828106975730884644),(1441,106179065807071620372715647736749119029252),(1442,7969952814327443783833),(1443,1445686270268571668),(1444,217897094025047192737782349832),(1446,2398355981899217051668),(1447,21104029974469940051260169932947824646),(1448,14020097521899197440029),(1449,37782326460230224478380057),(1450,102816485187737),(1453,1458311),(1454,14093884498194169839678),(1456,11363716799401008857108),(1457,9371986444118174113945),(1458,1072121363874657347115990556708),(1459,208915598762085),(1460,118761349890143),(1461,118761349439511),(1462,11363649245406799765540),(1464,1080989263283986477),(1465,15385147558010628513860),(1466,14094388902452215595070),(1467,104465551450281),(1468,118757994471572),(1469,2072640),(1470,1026915276597567525),(1471,16980017204),(1472,8892375604548789969060),(1473,846776247359053957),(1474,8412471985915394564120),(1475,84628054292737532555853841),(1476,1058450378654703789),(1477,8670825501388973645981),(1478,1058450378587480221),(1479,122060287819929),(1480,12752142495),(1483,12752142483),(1484,1441187617638129681),(1485,1711436584052023349),(1486,11363757331797655191572),(1488,11806208975238511042601),(1490,103366241001619),(1492,1008892082800304153),(1493,103366241132707),(1494,11363577186163293044761),(1495,1053962173263904832),(1497,1139534964633067683),(1498,131957100593356),(1500,732891937394475107832152924165),(1503,562999987106652228),(1505,16979787800),(1508,124806717800596),(1509,815246651317002393),(1510,129757876101284),(1512,102762974748764479068282905),(1513,864790645868568640),(1514,9371954915622247874758),(1515,49187115366896639304732956867984433177),(1517,11806353092075854364697),(1518,8782731524110712790393974876741640),(1519,250093207523047756379608817689),(1522,119688341966159519812812806),(1523,1032469801304868079467978063892),(1524,314471831225597886820583211028),(1525,1053962173263708200),(1527,96718751334931471333040153),(1529,84629862177247794328444948),(1530,14093884494344469569567),(1531,102762974748767778006278164),(1532,37782510914145868839198745),(1534,16979918888),(1537,846776247359086725),(1540,15237560108917600051250),(1541,1720444884832141391),(1543,11806208973589243617321),(1544,5679763010282744592117905645256712),(1545,11806208973589243486233),(1546,12544308436063486500884),(1547,131953543454877),(1548,1585320401054588960),(1549,9224173766658688598148),(1550,12544182333624384331796),(1551,12617949332),(1552,10330573028833030774791),(1554,96718751334931471333171241),(1555,107599010100150317097525289),(1556,11806353092076257083421),(1558,172876403707595627457809703618777637322758),(1559,107598678076773038303813667),(1561,11363577187812761837593),(1562,11806353092076257083417),(1564,119988322805682997972582406),(1565,1062975419295498403),(1567,425883413369146834369548369936),(1568,12544308438262711230531),(1569,1585320401323098191),(1570,8264956585624875040796),(1571,125352782102624),(1572,8264992624863697272860),(1573,1080967826564808732),(1576,72539460291987127899766800),(1577,628911625031406149845175746576),(1579,144294678971646624732516993322805027389446),(1580,130857454854307),(1581,11806488200064675471401),(1584,2048768509300306193827614299308036),(1585,1711436583582261277),(1587,982954919004746136508650536964),(1588,37783433336941040000933929),(1589,20771662175345689708212640710629072921),(1594,102763306790157805840179220),(1595,37782916823603376439337033),(1596,12148048020),(1597,309521886043776930733535469588),(1598,2150185509078721673959301611405318),(1599,309517654655852331994207133737),(1600,56826192017950459277180956),(1601,448179029088805865161474457692),(1602,84627943648315082530856985),(1603,28683330126454147512456834814838538996538088325138),(1605,125906229502109),(1607,63144577316795908696795696862088044594),(1609,1391681010508718133),(1611,3726625148993387438105),(1613,954862638415978580),(1614,108313908920452),(1616,63308864819695143553438011185487355924),(1617,25942680003083386629978382538154258800297690316804),(1618,1080992018975752295),(1619,126033652970117782038814745),(1620,102816485318825),(1621,9224227824150619857043),(1624,14899912902),(1626,25692072022796068251238425),(1627,1445724208050897004),(1628,11806353092076257083423),(1630,990910679572963476),(1631,8560050449808729768068),(1632,628949709146599426510627586180),(1633,28135200068020461697807341610531828997469971202052),(1634,38091780385586143998081506818097288760665661710342),(1635,119988322805688494725439494),(1636,12147007509),(1640,14295810143),(1642,20771662175345689708302712703713312793),(1645,120960776315076),(1647,11806353092075854307345),(1650,693275741697817789794676293649),(1651,14093884496544902397999),(1652,102763306790159455309299732),(1653,16175128792),(1655,1900769),(1656,11843363701851131650084),(1657,628949710806950531974747799715),(1659,15504023768),(1660,170157966931520221232220264438032161382406),(1661,8032775075259351767879019085283394),(1662,1711436585662898205),(1663,1711436585662947419),(1664,15369699497),(1665,84630304754977180672507912),(1668,8302007727800892956829),(1669,106390084249006641368006681),(1670,106390084249006641368277017),(1673,311992929939422357805041467422),(1674,1711436585663029293),(1678,102762974726248130400165907),(1681,972865491113812104),(1682,14295810201),(1685,103366643851412),(1686,7708157486397560813708492415868948),(1687,1080989266975457317),(1688,15385147558008480768020),(1689,693275741144415467583859531796),(1690,15301853284),(1691,8456503303),(1693,19647110842791150504615961),(1694,864774695164485673),(1695,864783497632882741),(1697,131956697014313),(1698,972865490711134341),(1699,65288193085858804929790084),(1700,15503483030),(1701,84628386370172851560062996),(1704,115153431089379335219609608),(1709,14228660308),(1712,17047232638),(1713,1581182),(1716,115457101795695840645857311),(1721,544758907139085341769740632196),(1723,125356406186101),(1724,15435874368),(1726,1843264),(1727,1032256),(1728,1015872),(1729,16107708540),(1730,1581180),(1731,127005539770518),(1733,16107159676),(1734,1032316),(1735,106389051208817216156344337),(1737,15033401440),(1738,846776247090651269),(1740,37783433264874648796110873),(1742,9371761233896812986494),(1744,14093884496543895527471),(1752,8412688192243149996164),(1753,15369674921),(1755,7859263334438789087366),(1756,1556615),(1761,980563363679120080605477978178),(1762,119307212849176)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478315 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2096c2270031 0x534553415f81aa 0xf7c452814d8032 0x8e41158c1f005a) (w 0x24c63c815f047a 0x1eac05684328127 0x1e444ea80230f42 0x41407c833b0032)) (q (w 0x266c43d88a501ae 0x2c443cb415f918a 0x8341da833b06ba 0x2b2118c2ef169a) (w 0xeec3c8841b0f42 0x57c011843313f2 0x6419882311202 0x15bc06b810501f2))) (q (q (w 0x231445280b1005a 0x21ec4b6899b090e 0x17740eb8b790d36 0x141c24386a9118a) (w 0x21ec4cd896d123a 0x1a6c049802d114a 0x24e47289cb138a 0x2a8a056c9f104ed)) (q (w 0xdc113811b019e 0x305c1cb8a57183e 0x4162c48c6881f3 0x62153c381137e) (w 0x307c5d2831b806e 0xe641beca5714d6 0x20bc13b838b918a 0x13cc2f1805d17ba)))) (q (q (q (w 0x240417782a7130a 0x3e609984b701f2 0x2f5a135c1bb04d5 0x1dfc4c284f30bc6) (w 0xbbc5d087ab0eb2 0x9ac4628c171202 0x1ab407c84330776 0x1b442948c5081f3)) (q (w 0x186c1de83bf1732 0xa43d588290c2a 0x34bc19d89d5056a 0x21ec0588381137e) (w 0x1ab434d896d1336 0x2ce2153c91d01de 0x10445cc880f11e2 0x329c3d5833f0a3a))) (q (q (w 0x1d6451585ef13de 0x47c0a187550eae 0x8c4480801f1546 0x231407786ad065e) (w 0x266c43d896d090e 0x14a429b805d0d36 0x7e05884f316a6 0x10cc61983bb0051)) (q (w 0x16844c285e3003e 0x1a6c07c891d054e 0x272c43d899b12da 0x7e4e280930162) (w 0x2392049c75d0281 0x42c096401f803e 0xe5c1a7834d14ce 0x65416d40f98652))))) (q (q (q (q (w 0x52096cc5b07d2 0x15340a0c86d0d8a 0x1b1c0a041438a82 0x614040807d0c1a) (w 0x3c0b181430f3e 0x154c50a82370032 0x2eb46168ade80fb 0x1ea40a1c79b1732)) (q (w 0x1a6c3688d31105e 0x14fa0cac0ef0d5a 0x8c650f8c5b1732 0x2852153c9fd0675) (w 0xa7a16dc8cb0b76 0x240407c84330776 0x17744c2840f05be 0x170c16486a9137e))) (q (q (w 0x3e601685070d36 0x49404e897b0031 0xd7c12982510252 0x10cc197809506ba) (w 0x1b7c1ef83b50776 0x1ec40968b5c853f 0x4b6411882f1456 0x62c0b1807f0031)) (q (w 0x10cc1ce824b030a 0x284480815f0396 0x21ec47289bf1a5e 0x286462891d1336) (w 0x4b436885210592 0x121c46281d7053e 0x229428380f9123a 0x1a6c058802d0ade)))) (q (q (q (w 0x266c43d88e50d5a 0xb1464240f992da 0x57e0dd8539025b 0xb7c4808c17118a) (w 0x26146a184f3081e 0x21ec34d8311137e 0x8c03e41cb9336 0xb203ec3290732)) (q (w 0x1f4462424b8396 0x20a45cc87ca80fb 0x34bc56f89d50f56 0x266c43d88e5137e) (w 0x50a14fc91d12da 0x19bc60841438f62 0x2f94279805d0e9e 0x2bcc3d58b99130a))) (q (q (w 0x102456f879913aa 0x184c5e68a9b0402 0x50c3f2882f0a3a 0x14dc294829f0bd2) (w 0x1a6c1de83bf032a 0x25b44cd887b11ca 0x8c20a1c91d01de 0x184c28e882f0f62)) (q (w 0x8046978213179a 0xa45d68adf063e 0x3e4125891d0286 0x239443d899b12da) (w 0x272c00f80b10d36 0xa6385802c803f 0x24c13b401f803e 0x57a049c1bb01d2)))))) (q (q (q (q (q (w 0x8dc50a40f989e6 0x20a43ff85ae8287 0x1ab40f386d10d0a 0xc8410e821e82bf) (w 0x14745458b67063e 0x1e6c4148bad15be 0x65634d87e50e56 0x7e0168707003d)) (q (w 0x3214118caed17dd 0xa7e383802c8497 0x228444580e10445 0x32a416a88a7112e) (w 0x36841bf83e68447 0x28ac3d881bf036a 0x14e4411882f125a 0x8b45e588c518c6))) (q (q (w 0x26144e280e11202 0x26fc452850715a6 0xeec4e5887b1336 0xb411184330d72) (w 0x6d600f82570162 0x2712070c0e11309 0xb1607082238386 0x7c0168ca91202)) (q (w 0x154c24a42d5937e 0xb144628c4b14da 0xb5421983bb04d6 0xb40da89cb137e) (w 0x22920dac01f0162 0xb1600f802d04e6 0x1f741a284c90b5d 0x1e5c4ea89dd1052)))) (q (q (q (w 0x2efc0ca86ef0cde 0x261427985df081e 0x7c12b80b101c2 0x16244b6899b10f6) (w 0x26fc48e82c50446 0x12dc0da8a8f1396 0xa7c014801f005a 0x2c61198a568053)) (q (w 0x2062070c55318f1 0x8cc65f836f1792 0x33bc01641958bee 0x7e00f80290bee) (w 0xa602581310139 0x9d2016c321067d 0x11fc01a41b580d2 0x88e3168772806b))) (q (q (w 0xaaa14fc04b0b89 0x1a7428e42c586d2 0x5061ce814085ab 0x49a188c3971541) (w 0xccc05f41278a02 0xd16280895a817f 0x1ba1c0c3671505 0xd9c172406f864e)) (q (w 0xad634c82b485cb 0x193a1e8c5010cf5 0x1a8452843e1800e 0x102e1ff8c6087cb) (w 0x197a20bc4f90a85 0xda4419441b9b72 0xebe00083ae8843 0x47221fc6791559))))) (q (q (q (q (w 0xca4117411d8bd6 0xb7619882dc845f 0x15ea233c6a319a9 0x1c14561446b864e) (w 0xe3e27c838e88ff 0x29f20afc69d02bd 0xda466244878d42 0x54e1a381528923)) (q (w 0x9520d1cc430345 0xda469d42558652 0xb9635082e4868f 0x8ba24cc3671425) (w 0x8e40a9422f8736 0xbe017888c82a7 0xf4225ac1c30e21 0x35243548ae90512))) (q (q (w 0x278a144c12b0a02 0x73c0c543d18a02 0x1b7c1ef80e2839f 0x4bc01b8c1a81c7) (w 0xd341a78a6d1b72 0xda446644b986be 0x4ac45344c986da 0x13fe51a888c89cb)) (q (w 0x225c44f84ef1539 0x139451a86750cd6 0xfdc443451186be 0xcbc1ae8511146a) (w 0xbc4ac832f09fe 0x1b8c1dd8433076a 0x10cc19783b5146a 0x2712017c01f0776)))) (q (q (q (w 0xa2619388a50512 0x199c280870b124d 0xac4143888887ef 0x31e42c288a10466) (w 0x20a406b87b10e56 0x14bc31e87df105e 0xf7c453889f112e 0x140419386790cea)) (q (w 0x17b438586a909da 0xf7c04a828907ee 0x7c352802f0dbe 0x246c2808cea805f) (w 0x1a94017888d123a 0x1c14144402f803e 0xf7c0178b7f012a 0xbe00f86a50dbe))) (q (q (w 0xa1e085823d06a1 0xa2644580711755 0x1aa4268822b14a9 0x33445ae44ff8be6) (w 0x208c1dd8a2b0a23 0x1a6408286d10512 0x40c40684ff1142 0xa2635286ad022e)) (q (w 0x1ec45ae827b1551 0x208c41783bb1456 0x414368861b00e2 0x228434c85891906) (w 0xa2460f8a1d0be6 0x178c385889f0a6a 0x1ab44528897085a 0x224c41f86a50b86))))))) (q (q (q (q (q (q (w 0x41415888a084f7 0xea444588970bc6 0x221c08a8b290732 0x1b7c1ef889d04f6) (w 0x1b2c1938339005e 0x43c4d641058d5a 0x170c12b80d484f7 0x1b7c1ef86a5012e)) (q (w 0x8f40a640d5820a 0xd3c1a8822b0472 0xce4017827b01aa 0x170c3658257064e) (w 0xf7c3528105012e 0x200436840d58dbe 0x1a642f085890b5e 0x25c38580d4829b))) (q (q (w 0x1b7c1ef86a5020a 0x41623a8c8681ab 0x229413dc5ed1439 0xce4017889d1146) (w 0x43c57440d581aa 0xbc1938507135a 0xf7c38880d50672 0xfda144c6cb0dbe)) (q (w 0x1b7c385809707a2 0xf7c36580d50512 0xa260fb899c81ab 0xbaa1e8c0d50271) (w 0x141c38389af0136 0xf7c2e186a5012e 0xc9c5ad82570dbe 0xfde1a289c68137)))) (q (q (q (w 0x3541e8809b135e 0x2d8a27fc339005e 0x1b228ec9ab0a02 0x13fc383851d0a0a) (w 0xbc36f83df0136 0xf4406a82570672 0x1aa42fc88a480db 0x35644484f90137)) (q (w 0x22721e8c707082d 0x1b419c802f01aa 0x105e37c809681ab 0x237433289ab0d4a) (w 0x2ba227fc6df07be 0x13fc28ec10f0a0a 0xce401780d500da 0x54c1a8406d864e))) (q (q (w 0x15140a040d5869e 0x7c6e241538a9e 0x121a27fc88d0002 0x12b450c8bd50a26) (w 0x17cc4508b850b12 0x278c38888a3085a 0xf7c35485dd12b2 0x400f889d0dbe)) (q (w 0x1b2c27f836704ae 0x3c44174529911a 0x4e629481388a5b 0x13fc09c809b1111) (w 0xbc48a409b80da 0xf7c20b402f80da 0xbc000801f0dbe 0xd1448d402f8136))))) (q (q (q (q (w 0x105e385891c8273 0x25a09cc6a50271 0x1b7c1ef8139082e 0x1b4429688c489ff) (w 0x25a294c5210a96 0x436f83df060e 0x26c01785c309fe 0x434031430780da)) (q (w 0x94c00c81d3013a 0xd74094812504a2 0xeec49b832f06be 0x1b7c1ef8095076a) (w 0x23140eb80a080c7 0x2d9c13240a18ade 0xb5467e86e90c36 0x4078882f107a))) (q (q (w 0x8541b3869d0d5a 0x23142a580a0821b 0x27146a18063021a 0xd9c4cd896d10f6) (w 0x1b7c1ef80970a02 0x18e27f869d0002 0x1c2c031834511c5 0x1b7c1ef8097060e)) (q (w 0x26c01784ff0002 0x170c175406380da 0xd144de40a18a02 0xf7c04b80630142) (w 0xbc27f80010dbe 0x25a031c06d0136 0x436f83df04e6 0x13fc031809b0143)))) (q (q (q (w 0x18e036809b005e 0xf7c04b870707ed 0x18c18380010dbe 0x1b404d802f09fe) (w 0x26c01784ff0142 0x170c4b7406380da 0x284164891a8143 0xf7c36f8139012e)) (q (w 0x1b1c20e84d4821b 0x1a5a092c68d0d8a 0x14a2094c4d50b6a 0x25b44cd869d0d5a) (w 0xb244b7413990f6 0x436f83df012e 0xbc036809b021a 0x1ae41d7402f80c6))) (q (q (w 0x16c0df8b2280c7 0x2d9c62b8cfd14a6 0x3c4295853b105e 0x16e2f283bd077e) (w 0x203a036c03b0801 0x37c4ea87ab1742 0x1ba423a85ff0f92 0x20f416a86d119fa)) (q (w 0x1ab400080f1105e 0x109c23e82bc8137 0x7c4d640df806a 0x27140e589ca821b) (w 0x1a944d6891d11ca 0x8c40a341bf821a 0x31e41cb80d70866 0x74e01781bb14ae)))))) (q (q (q (q (q (w 0x6fe017870b037d 0x75e3548ad309bd 0x6fc08686a509fa 0x1c9c48041bf8e16) (w 0x13d46a18c69056e 0x261433a86770cf2 0x26fc4db88e51396 0x1fb2118c9ad003e)) (q (w 0x8dc1138a25025e 0x22f445a81d3076a 0x26bc34c805d1936 0x13d446e836d1352) (w 0x31aa129c02f12fa 0x9961b686990c3a 0xd541a6832b059d 0x99412988f884e7))) (q (q (w 0x23744d386ad04a7 0x7c48a89af1352 0x12ea15bc02f037e 0x23ec477884b11ea) (w 0x19ac20785e505be 0x9944bf42c98cea 0xb2633a82c911e6 0x35c2978c49183d)) (q (w 0x19e433584c5097e 0x295c67d81ec85bf 0x80430a87b3077e 0xfec245842b008e) (w 0xbd4220895f0b52 0x1d144ee882905da 0x1f943f0872b17ba 0x103c2f2817b05be)))) (q (q (q (w 0x19d4335805d09e6 0xdb435286790cee 0x27844bf40478536 0x11e1b682c9008e) (w 0xdb402389e11365 0x103c2978488808f 0x238446b88df09e6 0xbc33c866b008e)) (q (w 0xbbc5ee8804808f 0x5e421989030732 0x17945ef88c708fe 0xc9c02e84f3081e) (w 0x239c4c3808d1372 0xbc09980471382 0x269a023c6790cee 0x26bc4d488dd04a6))) (q (q (w 0x11e33a802f008e 0x16a451d80dd040d 0x1fd46a5837912be 0x1cac24d872d13ba) (w 0x16142bb87e50fc2 0x103c2f2852f038e 0x233448b805d09e6 0x244448c891f121e)) (q (w 0x132448a884f1216 0x19ac33b8679008e 0x6fc0178231056e 0x16a42188144808f) (w 0x16242ef8135023e 0x93c1da89ab144a 0x18443ff83e90486 0x20a44f687b10e5a))))) (q (q (q (q (w 0x18745458823105e 0x2361938699003e 0x326c02881d31179 0x23447c822d0db6) (w 0xbc099805f003e 0x269c27a81c70bf2 0x4344be89af1352 0x11c0df802f003e)) (q (w 0x27ac32b85d0811b 0x93c2ed8135833a 0x5e64db89b50bf2 0x2784244840f00c9) (w 0x4cc19381790a5e 0x1a9433c866b04ae 0x17c4f0417b89da 0x5ec4df89b303a7))) (q (q (w 0xc9c09a417b8266 0x4d62f6824f0bb6 0x1a940bd89c71396 0x26ac09a84b482f7) (w 0x23435281d702f6 0x6fc01786df07be 0x2bc1694047808e 0x7c279852f038e)) (q (w 0x245448f890f122e 0xbc09981bf008e 0x103430d8c7e808f 0x143429e408d8bca) (w 0x1a1c40e81e70c2a 0x1dec62d8044815f 0x20bc00287b10f06 0x1f1418f83210826)))) (q (q (q (w 0x179410a81e702be 0x6c00f86f8800b 0x11600086df07be 0x11a09ac5a70881) (w 0x186c5204045808a 0xbaa023cb6719fa 0x5ee2e182570a06 0x4ee27c84ad0275)) (q (w 0x170c21686df02f6 0x27bc02386ce82f7 0x2d240a282f50eae 0xdb434c86ad124a) (w 0x5ec02240478376 0xfa44f3826682f7 0x28941b083b50486 0xa4416e41bf864e))) (q (q (w 0x89c2cd825103fe 0x240406a81170032 0x356193870b05d6 0x4ec0f6c9e30859) (w 0x4bc06a41ff89f2 0x95c59181bf05de 0x7fc27c84ad0632 0x40c06a41bf87be)) (q (w 0x6fc100821118f2 0xc6412b83df03fe 0x11a06ac4f9095a 0x245c27a83dd16d6) (w 0x242c488891d0e16 0x5c40dd80d5109e 0x1741b686990dbe 0x11e27c84ad0bca)))))))) (q (q (q (q (q (q (q (w 0x1c2c06acd091189 0x13e436f83df03fe 0xe3a0dfc045095a 0x10cc2248023134a) (w 0x1c2c36f83b50776 0x1d2420980f6840f 0x370c6a584410242 0x27bc3ac87770a12)) (q (w 0x30d449287a90f56 0x23ac17682f5040e 0x13d40e382651646 0x1c2c09d89170852) (w 0x1ab425b86df123a 0x1794017805d06da 0x22bc488890b109e 0x32740118cf281ef))) (q (q (w 0x1dc0808401084e 0xc642a58a4b19b6 0x4d43674121895a 0x1ea43d589ef0eee) (w 0x13d448e8207186a 0x48409d89170852 0x246c07b821111d6 0x13e402381bf115e)) (q (w 0x1a6435680450dbe 0xbc02e817b06da 0x35448e40478bca 0x24a45b5892481ab) (w 0xf7c26681fe81ef 0x11e02380450dbe 0x4d608b81030031 0xc4406f81fd05b9)))) (q (q (q (w 0xfac54582e71202 0x20f441a87b113de 0x92423e83b516ba 0x1dc09a842715ee) (w 0x160c1f6896b19b6 0xf7c193870b05d6 0x4bc36f813b095a 0x32c42ae84f9147a)) (q (w 0x6ec06a40df885a 0x4ec20b80df0e16 0x1b7c2e186a5085a 0x96206ac4ad09f2) (w 0x7fc06fc57f0386 0xbc36f83df01aa 0x2a5a023c047008a 0xea424a405180a2))) (q (q (w 0x1dc080840081ab 0x152c525817b89aa 0x70e03b8d72837f 0x7fa0fec023037d) (w 0x3da103c3df0dc2 0x1b7c10340f7838e 0x1b845024207808a 0x11c103423191c2)) (q (w 0xf7c14681fe808f 0x21e422042078dbe 0x1743ac87771a96 0x11c103425389ea) (w 0x40400c4047808a 0xfa212cc4d700ee 0xda40dd80e7168e 0x44c03f81ce84cf))))) (q (q (q (q (w 0x12c41238019000e 0xe7401182590d1a 0x20bc67e8a40839f 0x1a741a380f105ea) (w 0x91e4fe850881e3 0x966120803b0fa9 0xb9c0c381b31645 0x9841618b270706)) (q (w 0x98631b8081073a 0x121434684a10b31 0x984120803b04b2 0x2bd443a80810c6e) (w 0x2e341ce80230a42 0x23ec45f89b7000a 0xce4437896110e2 0x285c10a82570d3a))) (q (q (w 0x90619785e50d5a 0x9660808113102d 0x73a0fec29503f9 0x73e48088c50a96) (w 0x2712130c70b10f5 0x25b215bc8e515a6 0xc8410f42c38e16 0xcfc16a8b6719fa)) (q (w 0x1ea410fc5ef13de 0xda40dd80e707d2 0x82c10e821b0d3a 0x73e38581ce8593) (w 0x2c944da42d38a06 0x1ea461a42dd91be 0x71c0e442df8922 0x1ab4605898f1076)))) (q (q (q (w 0xbae29084868393 0x73e3568a17039d 0x185409e804301e1 0xcec3cc82b515e6) (w 0xda40e781bb01ce 0x179402e808d042a 0xffc175815e81e3 0x175445c42b587f2)) (q (w 0x23d441e81fd0f36 0x179415a80f11816 0x1ab41b48001142e 0xbc26683b5042a) (w 0xe3a078c3bb0866 0x148442588430046 0x20a417a86d10a12 0x9040e382531646))) (q (q (w 0x1ab450b869d0dbe 0x8542f282b500ba 0x7f61b484f9095a 0x13d4437805b0009) (w 0xed434e81fd1656 0xad402e83bd077e 0x13e425682150bca 0x13d40e4405b86d2)) (q (w 0x16e000805b131e 0x1ea403c8b99048d 0x21844bf8491169e 0x170c02d897912aa) (w 0x3c409d8429085a 0xeec1df83bd0866 0xbc1b480010dbe 0x12b418c869d0d5a)))))) (q (q (q (q (q (w 0x142a02dc21509f2 0x162c2d1853d07ca 0xc7403181e7103a 0x12dc0e780af0866) (w 0x99c34e86ad0002 0x179415a808d0ade 0x18e0178369042a 0xf942a5840919b5)) (q (w 0x17940318c0b1172 0x13e435683690002 0xbc10a8267095a 0x9643a54063899a) (w 0x23ec45f84490046 0x13d407b40af936e 0x3162078c3690002 0x1e4412c8a2b16ea))) (q (q (w 0x10cc2908acb1492 0x22fc05780050bda 0xad4078886f136e 0x1ab4000805d0bca) (w 0x1ef427c84ad0d3a 0xbc10a826706d2 0x18c09d842d0b86 0x25fa002c6df00b6)) (q (w 0x25e44aa886105be 0x85402d8063000a 0x16356802f06d2 0x1f142048b65105d) (w 0x177c243852102be 0x16e34e80df0b12 0x87410d869d043d 0x1641bf40638416)))) (q (q (q (w 0x1ea43ab83ef027a 0x98451e811f00c6 0xef41df85c3085a 0x13e4256805b0436) (w 0x37c07381bb06d2 0x12b402d821b05a6 0x265a02cc36909f2 0x2b4c3a3835d147e)) (q (w 0x122c60588d91072 0x1ab400082c300b2 0x133419783b509f2 0x14d46508b5080b3) (w 0x1082031c69d01ce 0xbcc41787210f36 0x14841c740af9516 0x232c1bf80231b1e))) (q (q (w 0x1ea43f98bdb015e 0x236435686df0922 0x18c45588d3108e 0x13e425681c709ea) (w 0x153c5f540af86d2 0x8c1ce838f15ea 0x22ac0578811171a 0x235c0e384f500c6)) (q (w 0x10b42e18ad305ba 0x10cc19780590276 0xed41dd83bf077a 0xda427c84ad0dbe) (w 0x10ca02cc005005e 0x323c0dd831d05a6 0x1ec43cd89ef143e 0xbc1b4883d106a))))) (q (q (q (q (w 0xb22031c21b0d5a 0x204409088ab091e 0x10b4569884711a6 0x18c375855d1962) (w 0x1ab4000802f0dbe 0x16400284ad09f2 0x1332031c045008e 0xbc1b4806300b6)) (q (w 0x11c00284ad09f2 0x2b04647405b808a 0x1ea402a85ef13de 0x235c46f8c3501e2) (w 0x2b4c46c884711a6 0x16402d813b085a 0xbc1b486df000a 0x13e425686ad008e))) (q (q (w 0x1563708005808a 0x5145cc80db0441 0x275457987ab1a96 0x71c02e83690f32) (w 0x153c4c1405989ea 0x8c1ce838f15ea 0x16403c8b7d171a 0xefc1de8433065e)) (q (w 0x2d3c07883b50776 0x17402a89b31182 0x12b434e80010dbe 0x26044c9896510e6) (w 0xbc1b484f9000a 0x141188047008a 0x1602286df07be 0x135a023c1130315)))) (q (q (q (w 0x14103405582f6 0xe2c48e4005808a 0x166000810c808b 0x108461c80db1269) (w 0x166385805880b7 0x239435281cb1389 0x1c2c4d6801f123a 0x14017805908b6)) (q (w 0x13cc297892a80b3 0xdb41f1806511be 0x22fa031c69b0266 0x237c07c806f0732) (w 0x21bc4c7897f122e 0x18c1da801f13c2 0x18e356801f0dc6 0x47c47c82ef1691))) (q (q (w 0x71c27a836d04aa 0x269c46e805d144a 0xed4031897d122a 0x1f7c0ae842480c7) (w 0x237c279852f1b32 0x4cc1b684c900ca 0x295c535857c80df 0x245c45f8399174a)) (q (w 0x1ab4037826b13ea 0x1be00f867906e6 0xdb412a830d11f1 0x237402e81c709ea) (w 0x1bc4be8915134e 0x13cc234406380c6 0x132403282b111be 0x19609983df06da))))))) (q (q (q (q (q (q (w 0xac40ce82511889 0xc9c2f9859313c6 0x27d448b89b7136a 0x1b7c1ef806504d6) (w 0x7c35286790d5a 0x352c06b82b080cb 0xdb41f487ab0eb2 0x24544d388dd038e)) (q (w 0x10cc1dd806512fa 0xbc36f83df00c6 0x5e2031c059000a 0x1aa4388805f13c2) (w 0x4cc36f83df065e 0x19600f86a50bee 0x47438881d31369 0x1a9409986df07be))) (q (q (w 0x46a032c065003e 0x2e44097830106e2 0x1d645f9406f944a 0xfa418087ab04fa) (w 0x17c03783b507a6 0xe641a880d70266 0x71c2fb8329069a 0x1344be89a709ea)) (q (w 0x1be0998233032a 0x35c1d98051028d 0x2c41248c79059e 0xeec1f487ab0eb2) (w 0x1c4402f806f0866 0x65411981c709ea 0x1944be8915134e 0x1b7c1ef80630bee)))) (q (q (q (w 0x164002802f0266 0x18e000801a80a3 0x1b7c1ef805900a2 0x1661b688e480a3) (w 0x6ec177826907dd 0x19612a80451202 0xbc032805d1309 0x1d646818c7880cb)) (q (w 0xbbc58d87ab0402 0x240402e81bb1742 0x47c1da8985008a 0x19412185b706ba) (w 0x1aa412a85dd11ca 0x140c3858059065e 0x14385891d005e 0x1a94288404580a2))) (q (q (w 0x1e9c4e280599456 0xdb421683bb184a 0x2c6402c87a680cb 0x27141dd802f06da) (w 0x1944808c8b118a 0x10b42198051005e 0x2474472800519ee 0x11402885030e16)) (q (w 0x14428180051a02 0x2b3c4ab889a808b 0x4e40928059895a 0x1c2c197842d11ca) (w 0x160c27b40658a06 0x12b434b86c5024a 0x140c19780650b26 0x1960228051000a))))) (q (q (q (q (w 0x66428780db0209 0x2d7454c82d51736 0x28ac2f789ef06ee 0x1ab43d387a90f42) (w 0xc741dd83690002 0xaec0c082bc80df 0x226c11485bf0526 0x2b3c5248319037e)) (q (w 0x1bc1f382e7095a 0x240409c809b118a 0x266c4b6887b01ea 0xda42d0842d11ca) (w 0x140c38583bb0d3a 0x6ec0738be880df 0x8ec5e6407986d2 0xb840df86290962))) (q (q (w 0x17a4281870b0b9e 0x207c54c409b8b26 0x29240df80d718b2 0x13404d40af895a) (w 0x26e2c985e90bb2 0x240404d804f015d 0x239446280f50272 0x1b7c385806f0bd2)) (q (w 0xda400085030d5a 0x10cc34e80790776 0x144002802f00ca 0x142818d01008a) (w 0xda402d404580a2 0x1b1c20e405b8d3a 0x1be27c805080cb 0x100203cc6c71435)))) (q (q (q (w 0x336c03b86970b2e 0x2f5406785130d8e 0x10b42d98a3d1962 0x26e2568319065e) (w 0x2be25683190cc5 0x1bc36f83df03da 0x1160228051000a 0x13e404d4051851a)) (q (w 0x1b7c4ca801f135e 0x231c298812c80df 0x247c354819d04c6 0x21fc4cf801f0002) (w 0x17a419784f5038e 0x88c48940b18b26 0x1a5c38886c50d8e 0x164c05889af095a))) (q (q (w 0xf7c197806f0bd2 0x239c4dc89870dbe 0x13e42568b688163 0x247c000801b0dd6) (w 0x1d646a580d70562 0x1e9c3d5811f1456 0x1b7c1ef83e9124a 0xdb44dc84f5038e)) (q (w 0x1ae41dd898700ba 0xbc47380b10866 0x2c60228051000a 0x17dc354856700dd) (w 0x26bc4ca801e80df 0x1b7c1ef8a05023a 0x11402880b100de 0x18643e74005800a)))))) (q (q (q (q (q (w 0x1c1c00d40458c3e 0x1b7c1ef8b7f0002 0xbbc1a388648037 0x190a028ca7917fa) (w 0x1c14037cbb30b3a 0xe8402a86dd19b6 0x1af414d80510aa2 0x14627c84ad0632)) (q (w 0xc940988ad9053d 0x10b42e981ab06ca 0xe7c3e38a230712 0x1c1c465832f0276) (w 0x2c635e84f9095a 0x231427a86a11655 0x1c146c989bf1a5e 0x2c402e80df8d96))) (q (q (w 0x1bc66d40b18e0e 0x2e41d080550dba 0x12b418c86bd0aa2 0x2dfc02880b080df) (w 0x13e436f870500de 0x289c07183b50036 0x38c1e8801a80a3 0x162028c6df00a2)) (q (w 0x164c216809b0a92 0x13e435e832f1446 0x1b7c071801b095a 0x141dd843300a2) (w 0x8541334051805e 0x1664878981116e 0x34bc0e386a10c8d 0x132448e89b7137e)))) (q (q (q (w 0x2e610a8b6c8163 0x12071c1191239 0x1cb469940f18e0e 0x19e460f880501ae) (w 0x7c279840f0cee 0x26dc4d681c706da 0x3d66a18985137e 0xc640dc8289029d)) (q (w 0x3d427c84ad0a46 0x3de35e839b0652 0x16402e80df1239 0x3dc07184f900de) (w 0x23141d680f480b3 0x26144d6824b064e 0x894129406f86da 0x30a449287ab023e))) (q (q (w 0x1744db88c509ea 0x26845d484ad06da 0x350c037898509f2 0x3c402c84330162) (w 0x1c140178051000a 0x2ff40024051800a 0x164c069405180a2 0x1a944e28a6b012a)) (q (w 0xe6c36f83df003e 0xeb41be4059935a 0x26b41b6824b118a 0x1444c280590866) (w 0x14382802f000a 0x10b202cc0050036 0x13e4057806f99ee 0x1402c86df0e0e))))) (q (q (q (q (w 0x1460028bfd00a2 0x154c35282d91389 0x19643c489ad003e 0x2c941ca8d8680b3) (w 0x1a9419389c50bb6 0x1644d683df003e 0x6c02880050e0a 0x1b7c02883d1000a)) (q (w 0x2b141bb4005800a 0x6e35c81570ac2 0x7e1cc83971159 0xa9a028ca630701) (w 0x16634e8b5101ce 0x1c6c478820915b5 0x1e7c0408140812b 0xc8c1428ac6815f))) (q (q (w 0x22fc38188c48163 0x1ac40b540d39192 0x1c0c48040df8d36 0x311a071c90511f6) (w 0x3c619480e31642 0x23a40ee803f05b5 0x1c7a07ac01f1156 0x2dcc62086af08e2)) (q (w 0x276c34d86d10da6 0x3c207bc9ef01be 0x7c60f40f18c36 0x275a082c0d701f3) (w 0x43606f8abf03de 0x4765c38aed1731 0x29b46408d951159 0x161a090c01f1952)))) (q (q (q (w 0x212c421802301fe 0xdcc08e8c1f15aa 0x48407a8105003e 0x26da08ec005076a) (w 0x47c512407d80fa 0x15c3d58759027a 0x13c469b8ad51732 0x3d40828373023a)) (q (w 0x15e00283b50242 0x47654287f31a15 0x295c113870b1889 0x3e400f80e300fa) (w 0x41402b819f023a 0x7c43d24057800a 0x295c1ae80cf006e 0x3e406b8afd144a))) (q (q (w 0x1eac3ac812101ea 0x1402b82c707de 0x7e00f8329076a 0x7c1b6812101e9) (w 0x293200fc3b5000a 0x328a02bc0930cfe 0x5d4054801d08ee 0x1f943968771028e)) (q (w 0x3a413b86d30682 0x1f602b80430a72 0x2a400e84731945 0x1cac0a381750982) (w 0x20bc414872d0ee2 0x10c29c80e900fa 0xd0413b401d80ae 0xfbc3d489db13de))))))))) (q (q (q (q (q (q (q (q (w 0x7629c80e9003a 0x34408d803f0979 0x38a03ec397156e 0x9dc0aa86ab156e) (w 0x14e43b589ef02e6 0x8601080608127 0xf14041819b027a 0x1c7c3e487a30e62)) (q (w 0x1db439584c707f2 0x2adc078815502e6 0x4cc479807d072e 0xdcc34d83b5096e) (w 0x184c06f80e902e2 0x131a03ec5390da6 0x334395810d08e2 0x97c12d805304fe))) (q (q (w 0x4f41c387690eda 0x65c0cd839702e6 0xbd456a895501c6 0x19f433f86af00fa) (w 0x9dc55f86d30d56 0x13cc29c83290d36 0xfbc17387571a6e 0x7427880930f52)) (q (w 0xed400f80e906e6 0x28c56a4053800a 0x1dc40b98175032e 0x1ea41f78053105e) (w 0x742788d370126 0x14e407483b5000a 0x24a00ec373003e 0x14e0748005150a)))) (q (q (q (w 0x1ea400e82c707dd 0x761da801f00a6 0x127c482826f1195 0x14099801d06da) (w 0xe64069401d876a 0x25d4381896c803f 0x2cfc464405392c2 0x1bf4628407d8d86)) (q (w 0x20e1798d1518a6 0x2312049c6c30f71 0xe6446480a38dfa 0x20c30f86d28153) (w 0x307a041c69b01be 0x218c3dc40a98152 0x342a069c52f019b 0x1cb43fb8c2111fe))) (q (q (w 0x38e278882f105a 0x171c14e82450219 0x18432984390862 0x1e34399877d1026) (w 0x2dcc0a28c41008a 0x3b44f6872d13b6 0x1fc43fd87f301ba 0x66c0cf8d0d023a)) (q (w 0x19f430f82a1010e 0x18f436886d30106 0x13c407180df1a2a 0x1a6c00280d3019a) (w 0xbbc16382f306e6 0x218c2354061803a 0x1faa043c389070e 0x14bc68580f7033e))))) (q (q (q (q (w 0x7c04340d389e2 0xed400283df0126 0x14069801f8652 0x27bc06f87af0fee) (w 0x18603083ef0f52 0x1a6c29b861f148d 0x5cc0cb8ad4810f 0x14e4074882f0ee2)) (q (w 0x842634093858e 0x13cc3ac872b027a 0x5d439980570eda 0x19fc15180450336) (w 0x37c13b86d30106 0x1469b80530126 0x14e407483730d36 0xbbc16382f300c2))) (q (q (w 0x13cc3a04021803a 0x19fc1a08053098e 0x5d406f827700e6 0x18643b589db13de) (w 0x21c52387a90c3a 0x1a6c002802107de 0x18429c80e9003a 0xbcc1638ad48043)) (q (w 0x1ea40cf804307de 0x13c4542811d00ae 0x741b980050042 0x114a010c06101d2) (w 0xabc07f8af70222 0x1f447488851192 0x14e36186c50d8e 0xe640ae826f1191)))) (q (q (q (w 0xdc52b406186e6 0x3440fc831308be 0xe241c38d2b06ba 0xca41ad805300c2) (w 0x18600280cc80a7 0x181c2b28c1d0fd1 0xff434184a70e56 0x1f8c414882b0cfe)) (q (w 0x1f629c80e90da6 0x305403a87670089 0x1cac4bb8b3d17ee 0x1a6c41788290ee2) (w 0x11406f8d12808b 0x1403e861f0c32 0x160408e84f101d2 0x13c40748a850fe6))) (q (q (w 0x9bc4ba40458a72 0xb44165804511a6 0x4fc02080ab15aa 0x67c2c0835f023e) (w 0x2a1408e87570fe6 0x3a429c806109e2 0xa6c010836d00a6 0xed40028133003a)) (q (w 0x7a00ec32906e6 0x7600e81c70376 0x268a00fc1111529 0x306a010c0050dfe) (w 0xd4c4c981f3047a 0x47436980d70c3a 0x27bc2978867091a 0x71c2788c190fe6)))))) (q (q (q (q (q (w 0x1f1c00f8c1a8083 0x32ac1c38041187e 0x22404283290732 0x113422584470116) (w 0x144d186c310ce 0x47200fc021131e 0x71c00f88b901d2 0x742468021131e)) (q (w 0xdb42ad401d876a 0xecc0888c78803f 0x2bdc25c83ed0032 0x2894097832711ca) (w 0x8636583df0dfa 0x2314278826f00ad 0x10609989b711ca 0x128c23c84570531))) (q (q (w 0xf6401483050612 0xea4020400b8016 0x4bc01f86fd14ae 0x8414d8a25023e) (w 0x27cc00f40218dfe 0x1a6c4db89010a5e 0x13c402b403f8d66 0xfc60b89b7118a)) (q (w 0x289408f86fd007f 0xed437f802106da 0xf3a010c01d0866 0xac44e14045800a) (w 0x2fdc5df80d7081e 0x363c39287ef0aca 0x1a6c36583df1312 0x26ec29789a31106)))) (q (q (q (w 0x20a4416872b0fee 0x13c429786d11256 0x1a6c02289bb038e 0x1421986b3008b) (w 0x10cc1db83b90042 0xfb40704021803a 0x4bc12b86fd0082 0x1a3c1af811f15ee)) (q (w 0x10601083b50dfe 0xfa029c6fd11c9 0x47c02986fd06da 0x7421983b5144a) (w 0x11201fc6ff0082 0x24ec1db83b9000a 0x7401086ab007e 0x9bc264401d800a))) (q (q (w 0xfe0c980a68043 0x12dc09986fd0c49 0x8400e80418dfe 0x1ee2010c01d0266) (w 0x740028921058a 0x14c40b9401d8042 0x1bf437d89ca8043 0x7940b74045803a)) (q (w 0x1d637e89ca80af 0x1f621e811f10b9 0xdb4474805f1399 0x74022885a8107) (w 0xc9c5ad401d800a 0x2164fb86ce808b 0x307c0f981111835 0xe641c38cab14ae))))) (q (q (q (q (w 0xc9c5ad86c307aa 0x1acc4fa89b6810f 0x1bfc37e80870866 0x1d603a80a3003a) (w 0x1d6403e40418082 0xfa465a87ab0866 0x247c37f89b9038e 0x1bec00e80750082)) (q (w 0xdb413780528083 0x106099804100eb 0x1ea203ec0ad07d1 0x14e41f4807d09c2) (w 0x1f40028d8a80fb 0x3a437e886309e2 0x10600e80410376 0x106020813300e9))) (q (q (w 0x35c07480a91275 0x27d454289210d66 0xfa44e787a9058a 0x26ec0e3801d0e0a) (w 0x273400280410e16 0x1040418041000a 0x61200ec0050266 0x882020c1890166)) (q (w 0x87463340758322 0x2dc410d881c80fb 0x17e42fb89cb137e 0x36c04a40838bba) (w 0x33ea043c8f1067e 0xb3a044c7c90d62 0xf6463c83170492 0x1bf42fb83270466)))) (q (q (q (w 0x7437e89ac8117 0x24fc1d880408127 0x12c426d841d02ca 0x36dc27c896a812b) (w 0x24c1938045022a 0x16241758b40808b 0x287415b85dd0106 0x26fc10d84f9095a)) (q (w 0x11448e80839396 0x1160498db30dfa 0x2542a785451769 0xf644ab809d052e) (w 0x12c40808333017e 0x2561ef887d0032 0x1b0435f841d0b71 0x24c36b80950d16))) (q (q (w 0x17dc04582d70dfa 0x22e309801d07be 0x22c37e8b711395 0x2402022c053008a) (w 0x11637d80450dfa 0x2a62045c68b1175 0x25aa04acb9b13fa 0x20a051c327133a)) (q (w 0x272c480891d16e2 0x2bdc05186fd0df6 0x340418c86f10dee 0x10b427c84ad1962) (w 0x2394022809305b2 0xc1439a40458dfa 0x8b463c40838122 0x29e1998b968123))))))) (q (q (q (q (q (q (w 0xd8c127842d05fd 0x15c2b581311526 0x1fc05386ff0106 0x20e14d80d480af) (w 0x1bdc57b80a31239 0xc6446d8cb10de2 0x1bf427c84ad143a 0x18a42ca40a98126)) (q (w 0x1a7435089c08157 0x167c5c68a4e815b 0x12b46808795053e 0x2c9442e86ff09f2) (w 0x1141ea8af7065e 0xbe401440b38126 0x2c1ac87db04ea 0xd4018805702fe))) (q (q (w 0x35c0a784d91b62 0x1bfc02a8521012a 0x12b418c8d010dfa 0x1bdc57b84f9147a) (w 0x2e50e88db1962 0x148429a80770fb1 0x39c27a88b68053 0x26dc01480951256)) (q (w 0x4cc359800b1752 0x1bf437f804507be 0x28f409784ad0866 0x1bdc57b855d09f2) (w 0x272c50e88db1962 0x1bf427c8d01015a 0x2e05480b30126 0x2e3402a854f09f5)))) (q (q (q (w 0xa61978023073a 0xc637d800b00a5 0x11604382190841 0xd7202bc193026d) (w 0x307a03bc1f103ea 0x4bc52e4087822a 0x5c37e80188127 0x2d6c20340a9801a)) (q (w 0xec52240ad864e 0x1a5c2ce80ad18f2 0x24c19380a90d7e 0x153c2a28327022a) (w 0xee256808702fa 0x16c2043c2ef11c9 0x7c33e87a90ffa 0x1a64108861d04ca))) (q (q (w 0x45401d8a488153 0x248c30e89d28077 0x2b64a5895111da 0x309a059c1031429) (w 0x1e45d740bf8bca 0x164c54d86230c5e 0x345467d40798be6 0x25c000890881a7)) (q (w 0x3760818ab481ab 0x253a070c6c50351 0xba415240e38e16 0xbc44f280ed8506) (w 0x1b5441787710f16 0x3c634c861d0d66 0x149c09f80c70815 0x250427a805d017e))))) (q (q (q (q (w 0x1fdc0b9817500e6 0x20b439687710ffe 0x254c232882f1052 0x1aac3618baf0daa) (w 0x215c4a181a901c2 0x14d430e8699037a 0x12bc0c140739162 0x4245a8894d12a6)) (q (w 0x1db43b787ff105a 0x1b1c1c6815502e6 0x1a6430e853500e6 0x2542039c8b1037a) (w 0x25244688073045e 0x14d407840739122 0x248c5bd895101c3 0x38c4a481bd00e6))) (q (q (w 0x35c42b8943127a 0x454458810f1122 0x40c40581e911a2 0x6f407040739296) (w 0x38e27c8cda81c3 0x7cc0fb807311d9 0x374405822b044e 0x8041a583490206)) (q (w 0x17cc4a74073806e 0xdd416686e881bb 0x1c2c0d640f18782 0x1b7c48480011a7a) (w 0x26c400e88a881eb 0xa3c1e440f7800a 0x9e207cc39d0cc2 0x1baa082c69b0c3a)))) (q (q (q (w 0x4261e183770332 0x2b22086c50102a1 0x46e34d89db13de 0x1d3412182810e75) (w 0x804193836100ea 0x164c2f385bd11da 0x253c4a5813f0be6 0x10b44a0840f086e)) (q (w 0x13c42c0894309d6 0x10243418687094a 0x4fc21b894080eb 0x1d5c0748075023e) (w 0x28242ae85390b02 0x34740de84f10fe6 0x840cc882917a2 0x1fcc2c080a51412))) (q (q (w 0x1dc40ba80250236 0x1a6c1a086d1105e 0x13c429c84c1037a 0x324155407581d2) (w 0x1abc68940a58266 0x37c368819908da 0x20a4010817516a2 0x1d43f2872b0ee2)) (q (w 0x160450480a51212 0x250c49e811b0fe6 0x13c429c80e90d36 0x2d446bf4021837a) (w 0x1bec4a940758d3e 0x25341288ae6814b 0x29436f80970d4a 0x1cac414807512a2)))))) (q (q (q (q (q (w 0xcac6be89491612 0x3ec08588b11016 0x1d64a580d7020e 0x25e280832715d1) (w 0x1aa203ac94100ea 0x1d603a850101ba 0x251c04bc10f012d 0x1b14032407580ea)) (q (w 0x253c2f98a1c80cb 0x2942978946814b 0x1c146c080ad0da2 0x165c54640ad929e) (w 0x3fc088880b01bb 0x1c142f982b10696 0x332408240df8dfa 0x250406f894b1606))) (q (q (w 0x13c405688290e56 0x2cbc25b869b0a5e 0x23b46bf8d810d5a 0xec403a88910766) (w 0x2532056c94f0e0a 0x20a43ff807b04f6 0x1a6430e8a8b0402 0x4544a0894b18f2)) (q (w 0x36040568947014a 0xecc1d888ed1afe 0x307a03dc94f0e0a 0x2ad2056ca5700e6) (w 0x24244588a57174a 0x21dc4a380630042 0x29ac4a540df8dfa 0xdc4a081051016)))) (q (q (q (w 0x295c60f8ba50402 0x13c401089091162 0x35f44a380630a5e 0x1ab44a786fd165e) (w 0x48a07fcd7f1b02 0x13d46998ce501b6 0x1d3c52981c51282 0x2fd407880d31a2a)) (q (w 0x1e845158af31052 0x1e644ea85330a4a 0x2bac18e81e70f22 0x3d4000869d041a) (w 0x234407f80ad1212 0x215c4a1893d01be 0x36043568b2f1afa 0x253c49188ed1afe))) (q (q (w 0x1d406a407b80f6 0x164c0328696815b 0x13e4197809b00f2 0x1a1405f4065895a) (w 0x1e6c3ff88d1067a 0x10b4417882915a6 0x252c09d8a8b0436 0x18c34e84f900ca)) (q (w 0x6f451740659282 0x23b40328d8080f3 0x224403d8d7f0192 0x35f44a786fd015a) (w 0xe6445840659212 0x36044a380ff0042 0x224403d88ed165e 0x35f44a786fd015a))))) (q (q (q (q (w 0x2940ff406580ca 0x1bf4382806500f7 0x18a032cd7d129e 0x35f437e8d7f09f2) (w 0x1945e98909129e 0x10b42f9813a8137 0x1bf438289e30d52 0x1bf46bf80630136)) (q (w 0x2f4c484894f1afa 0x165c501406580ca 0x251c382807a8137 0x2cbc03288b10042) (w 0x1bf405688911b02 0x2a42032cd7d129e 0x84458407b8656 0x2962f98b808043))) (q (q (w 0x34fa031c06312a5 0x1bec03140ad84de 0x4ac42e40638e0e 0x2b9c34a8a308193) (w 0x1a1449740d38a02 0x35634c881d03c6 0x54200840509a9 0x37e2318017001a)) (q (w 0x3d6196810312d5 0x1c0421685050d91 0x3fe1a283df1afa 0x35146a34107935a) (w 0x41e38681068223 0x2b1c0ab81591685 0x111208ec6b906ee 0x1ae43444121846a)))) (q (q (q (w 0xb2091c001063a 0x1f4210402d81b6 0x4962df8c3a80fb 0x61a096c26f0061) (w 0x11a07cc39d01f2 0x6d41ed404780fe 0x2712098c3310492 0x35e400289c90dfa)) (q (w 0x6e1e1801a826f 0x1c82070c21101c1 0xdea09cc37f00b6 0x331c19d413f863a) (w 0x5160a981848283 0x51e2cb83310d2d 0x2e6a0aac5011461 0x2661dc83b70132))) (q (q (w 0xe1a0abc52f1511 0x2de20aec3c7065e 0x6bc088415f8a02 0x12c27c8a3c8223) (w 0x1c3443e404b809e 0x74069884082d7 0x12c3f6816b1016 0x1340088007001e)) (q (w 0x17b409b4007809e 0x462e1842c801f 0x27a2025c593026d 0x17a409b404d8b86) (w 0x34e1278136809f 0x4da0b5c59b026d 0x33dc09b416f84a2 0x5e616c813682eb)))))))) (q (q (q (q (q (w 0x4da0bdc497026d 0x264409b417d868a 0x4de2f8813682ff 0x148404a8795162d) (w 0x117c26c80df01ae 0x101c229840108ba 0x743f68369080a 0x13e400380050f86)) (q (w 0x38a0c0c01d0fda 0x117401d86ff0ab2 0x1fe436584530802 0x1f0c00e87ed0302) (w 0x1f0a0c0c007000a 0x60440a80050df6 0x10e021846e8303 0x60e025804f0b79))) (q (q (w 0x61e2a3812b1a89 0x64e24085171769 0x28ca0ccc8d51769 0x23545da86410a2e) (w 0x276003809c833b 0x18320cfc0070795 0x1c1e641ab800e 0x6d60038654835b)) (q (w 0xbea0dcc00708a5 0x1c42441bb800e 0x7160038404837f 0x11720e4c00708bd) (w 0x1c20341cb800e 0x74e0038400839f 0x21120eec0070cb9 0x1c64e41e3800e)))) (q (q (q (w 0x7b600385d683cf 0x6820f8c0070de9 0x1c66041a1800e 0x7d6003873683e7) (w 0x26720fbc00705c5 0x1c01541f9800e 0x7f600387788057 0x70a0ffc0070529)) (q (w 0x1c02a41c3800e 0x28e00380a280ab 0x1b2014c0070051 0x1c07c406d800e) (w 0x108c23e8640800f 0xf1c0c980e281f3 0x253c30580f9065e 0xae2103c94f0e12))) (q (q (w 0x41c452420983ba 0xe1c346819c820f 0x235428c8bb4833b 0x3e40ce8695109a) (w 0x69c55240f9870a 0x3e4089800902da 0x253c38483c7070a 0x8243224009840e)) (q (w 0xdc004845502d2 0xf1c1c280f90066 0x26103894f0e12 0x81c004860902b9) (w 0xcdc00c4009929e 0x182c0ae4033866a 0x3440cc40378c12 0x253a068c01903c6))))) (q (q (q (q (w 0x11f407140f98e12 0x64c1c486c7176a 0x4c25880d1078e 0x38a019c033006e) (w 0x572068c47d0902 0x2ed432286c70522 0xdc019801901a2 0x6a2004c94f0012)) (q (w 0x4e00982910046 0x2649b80f90011 0x2cba019c4f1165d 0xde00e8d810556) (w 0x34638787010275 0x1bc437b8af70145 0x3444a78005139a 0x4465884ad09f2))) (q (q (w 0x4ec0028d7c8147 0x236c27c8d01139a 0x2c6bf40d1943a 0x1b7c38086fb015a) (w 0x247469288a501a2 0x28c50e88db04ae 0x2e27c81d71a02 0x32c2014c1ff0051)) (q (w 0x1a40a840a38022 0x2c6058811c815b 0x4b2068c327050d 0x1459740f984ae) (w 0x4b643189bb023b 0xeca09dc50102e9 0x1b426c415d8192 0xd3c1aa86950656)))) (q (q (q (w 0x1b6533810f0a0a 0x274a0b4c0111461 0x584003416d8d3a 0x1e0dd81dd055a) (w 0x1be280806f1319 0x27bc4ed85391a59 0x1040d5818482c3 0x5160b181448083)) (q (w 0xac126814914f5 0x50e08b81428293 0x35201fc03f1ad1 0x2c020c9c2150bc2) (w 0x144e78199800a 0xb6016807c833b 0x250a03eca1d01ed 0x1bf44d180050e1a))) (q (q (w 0x1c3c09641a79336 0x6ae283812c8353 0x4b20ddc70b0259 0x15bc2ab412d83be) (w 0x77e2b7856c83af 0x15520f0c56f03c1 0x15bc2ac41e38ade 0x7962b781e483ff)) (q (w 0x2e2103c56f0e21 0x1a7456540b986ce 0x3e609980f88413 0x3c2084c6b90211) (w 0xf18d72 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,974901),(2,1040449),(3,8117436689976502100125),(4,8855504625602876932154),(5,16107872425),(6,128657491853445),(7,16175145062),(8,1630311),(9,75565907353110007013286051),(10,128657491853459),(11,128657491853475),(12,131952268165252),(13,115464000900485858732531741),(14,5704785945),(15,11806353092075116109849),(16,58034195288656483206037529),(17,102815948365981),(20,75565833678725352730763421),(21,106114550341785),(22,540419576483876432314330892642533704409094),(23,8523358232),(24,1148453642865803289),(25,48933972213785),(26,15302434957),(27,46733002711065),(29,140202028212381),(31,519997982211214556927826553360643860406292),(32,619036517499586984766352867476),(33,2435123356611209478148),(34,540419576483876421736193036992334555979782),(35,66498779238551853317988485),(36,7969952806080905289881),(37,15369789542),(38,1053967672365326439),(39,15638241382),(40,11400380600668360351776),(41,17114136616),(42,8117540287063797285021),(43,84628054283738580041015304),(44,314474552489270128004347174937),(45,8052879221495280078494403580338182),(47,132502493790265),(48,786497),(49,1139527266842705973),(50,1572928),(53,1044941228167471256),(54,117110606307481),(55,17114636441),(56,6973684494961540956184),(57,7859177766045600620608),(58,105565264224320),(59,12752036003),(60,314474552489441284032781590553),(61,846776247359135892),(62,139653547229249),(65,815246651652546708),(66,309521886338974364513270693920),(67,1080956273908129837),(68,8032775075259130361909189219549250),(69,77078282319927483605622948),(70,37782658452077358883446825),(72,99517413531796),(73,959364587500765331),(74,4612100382032457539604),(75,14295670937),(76,4237311746518517397143803490016924065893318662),(77,1085493415888847011),(78,11678236816),(80,14295441511),(81,14899912807),(82,1085493417432424612),(83,1556627),(84,309515538777264968922904731673),(85,1058473471150235812),(86,7969754636150751019153),(87,66498963701488990584733843),(88,3501389872573015421419716306270022617006129156),(89,7859155248048000762003),(91,129207918698628),(92,11363649248705535975465),(94,1144003375592882181),(95,107599010086637867270250537),(98,2211045117290069552543043246432293),(100,17114292377),(102,1032288),(104,125906229338245),(105,11342766182),(106,37782916828106973314981924),(110,8560320691075139526788),(111,8634067138275356352716),(112,11419107861322724522003086430493069305592831705094),(113,14765695172),(118,90673421233555328924459044),(120,115464000900497403604779055),(122,7969952822024025219219),(123,139652205051969),(124,140199074471961),(126,990910679572750483),(127,14295769241),(130,2535603288354815978322932367990820),(131,131954348032024),(132,115464000900497403604779039),(134,87971199107208),(136,67405584193648128016195728),(140,8855464092647414898713),(141,15385147558010628513812),(142,1040480),(144,8560320680630114459781),(145,124826276870676622862671925),(146,8449590678241492107427),(147,11342651539),(148,619040448021282386037536604338),(150,88520954880096),(152,9408632204046028267673),(154,1080981020705308821),(155,96768365985894),(156,28135300421373855268153165861266239352507086274566),(157,15369183334),(159,11585104749883287748634),(160,8052879203663255250252853686771718),(161,959369537115234437),(162,527419283148955378952613036179),(163,137454323122339),(164,7121235938906043850905),(166,309521885859327508243240263716),(167,8412688192243150135444),(169,8154420250116200046739),(170,14094483609),(171,14020088509750865207355),(173,103065206019002957306298388),(174,77078319024240803349495961),(175,10738671764),(176,1032479775976001168672167272468),(180,118761349914727),(181,15235047526),(182,1711436585125765173),(183,11208515686),(186,15369699430),(188,11342676070),(189,117109331009638),(190,14295441510),(191,104464947265638),(192,729663412841750553),(193,125907236061286),(195,118759269597337),(198,1711436584656314445),(199,792376530320781444725915140127),(200,12986944727638819987479),(201,37782916823603373687611433),(202,1031423831812915352),(204,17047724097),(206,17046667329),(207,106115691405456),(208,97318457319579),(209,32154452262895813225176938406413438834025812852742),(211,79),(212,1581152),(213,14563876960),(214,12953575568),(218,869297544030847129),(219,309514329408669446731498463249),(220,112710814679172),(221,1974368),(223,8154447272264659714180),(225,8117540287063797440674),(226,116009349562500),(228,129203489095812),(229,120407396073604),(231,124805442584708),(233,108312768168068),(235,1135028616360591457),(237,584365431650461100515561529484),(238,106114751766686),(239,1144036915529629793),(240,864779649611399265),(241,9298154428528259072097),(242,7084274890716094791777),(243,13221912708),(245,89464347826477860678557704),(246,106114818883728),(247,124825206662251983023669283),(248,869292046204321945),(249,76776087542309500306473092),(250,106114751733918),(251,1031441424804249753),(252,9224331403093154742421),(253,124807321895075),(254,8117526748223207784580),(255,9298154428527721807969),(259,1144052859924906081),(260,11363757331797856657444),(272,2877899257575767162896),(287,1080989816798355602),(306,309521885785522502704942096409),(311,140199075184697),(313,846776246755106900),(341,4612122914324245553177),(345,71636086715060426458071173),(370,32644797613773472336879657),(376,90673421170501635002310673),(379,732891031327407791653662302216),(382,117110941851805),(385,106115422822557),(394,4612122914324044128281),(397,1080954631151067282),(416,12544339963460102823956),(417,37782510914145868839157785),(439,8560050449808729768085),(450,855787295844155546),(471,302092432050332777377320837156),(493,1148515772857000080),(496,65289041676625739242455173),(513,109412279795844),(524,11953868503918762827780),(525,7121298999747127124128),(526,1053968221517553861),(533,21878325319),(537,1523770),(541,841827035144221047638863323145),(543,14094204267512212381758),(545,812120101089506725772310945817),(551,14942340130748496445506),(552,103366241001625),(556,1703885830509216145507382959587332),(563,2535603290470620616562527376277529),(579,36558151411985504444145716676465696804),(585,15369314457),(588,2398315445104255696916),(597,1787978535727161362),(605,20771662138204163540983990606809604102),(608,12544200349672429617172),(626,138548599554072),(650,121510733480134),(654,117110136520857),(659,106390158035981287140098077),(675,118759269539972),(681,1080963427244155029),(726,13134568226422339960868),(759,3416373),(775,97867340628112),(813,37782916796574630708224025),(836,124826092412252981700476978),(873,208915598770268),(877,1085462629294833800),(906,262470492148165809933201719312),(907,14499438098204019703812),(908,1825580282690812405835944039596036),(909,14647012050793696116740),(911,14794766178158820032578),(912,14610172612439680614406),(914,15089787958356128956422),(917,3449173),(918,3547417),(926,14462598659850004201478),(927,1801489334609272850),(940,3449113),(943,693275741144415467583658205204),(952,3547421),(954,3514697),(959,3449129),(961,3547433),(963,3416365),(965,3547437),(973,3547445),(976,3383611),(984,3547457),(985,3252551),(987,3252549),(988,17046683744),(993,1144003375592931454),(994,1711437685778710620),(996,14610298737421724516418),(998,1026909785281298532),(999,15053020595190753755202),(1007,37783433282890696774795284),(1011,732891937394506636878170759173),(1019,3514721),(1022,3416421),(1023,3449189),(1029,864780198695960640),(1030,729666712316706840),(1031,269902968788186869195566759980),(1037,9224218816401005355167),(1043,139100369035427),(1048,3137845),(1062,990909029164671124),(1068,12953542822),(1069,17046683772),(1073,2089056),(1083,16174981289),(1144,14647012061241271173124),(1186,75566313316601913243377842),(1204,14497145001),(1211,85838345315541998721253396),(1222,17114382489),(1228,12953542809),(1257,1711436585663037499),(1258,3449141),(1259,2150158270771006118228631549427716),(1263,2924853),(1271,3416445),(1276,11363716799401210322964),(1279,93091568209845899315527721),(1283,93091568007182266615046185),(1285,38388006855146403896139805),(1290,842272647731773588),(1293,1126024166355148978),(1294,1900757),(1296,137454121820338),(1301,3383679),(1304,118761350283417),(1306,12752142489),(1308,117110606307475),(1313,15571001497),(1315,309520072655024979795715162144),(1321,2150158270771006118235229424582662),(1323,12617949348),(1325,63473212966842433501781209536843579458),(1331,103366240968851),(1333,125906699329699),(1334,103366241099939),(1341,106114617516182),(1347,1715907196317204512),(1349,1711437685778587693),(1356,11363757331797856657428),(1362,12953542806),(1368,37178306330818128227246116),(1369,99516809420947),(1375,208915598639155),(1381,11363716799401210322980),(1384,1026937827122905220),(1386,311984466277949301900057903110),(1387,106115422920868),(1390,309521885453440587977176940564),(1395,11946737817),(1401,3514649),(1402,8080529691580627828893),(1405,1031430429688086701),(1407,139653614968958),(1409,102762421346446116274118676),(1410,1143983581363347525),(1412,102762421346442267177754644),(1413,102762421346442267177951261),(1414,1900697),(1417,93091568047714662321692692),(1422,13134644787066249257001),(1425,257511175282179366483094929416),(1431,786496),(1432,106389051208817216625811481),(1433,126035128817723472588546068),(1434,1031448572636504228),(1435,139653614477438),(1442,7969952814327443783833),(1444,217897094025047192737782349832),(1448,14020097521899197440029),(1450,102816485187737),(1456,11363716799401008857108),(1459,208915598762085),(1464,1080989263283986477),(1467,104465551450281),(1473,846776247359053957),(1476,1058450378654703789),(1477,8670825501388973645981),(1478,1058450378587480221),(1479,122060287819929),(1484,1441187617638129681),(1485,1711436584052023349),(1486,11363757331797655191572),(1490,103366241001619),(1493,103366241132707),(1498,131957100593356),(1500,732891937394475107832152924165),(1505,16979787800),(1512,102762974748764479068282905),(1517,11806353092075854364697),(1523,1032469801304868079467978063892),(1532,37782510914145868839198745),(1537,846776247359086725),(1540,15237560108917600051250),(1543,11806208973589243617321),(1545,11806208973589243486233),(1551,12617949332),(1552,10330573028833030774791),(1559,107598678076773038303813667),(1562,11806353092076257083417),(1594,102763306790157805840179220),(1595,37782916823603376439337033),(1596,12148048020),(1597,309521886043776930733535469588),(1598,2150185509078721673959301611405318),(1607,63144577316795908696795696862088044594),(1609,1391681010508718133),(1611,3726625148993387438105),(1618,1080992018975752295),(1624,14899912902),(1627,1445724208050897004),(1628,11806353092076257083423),(1630,990910679572963476),(1633,28135200068020461697807341610531828997469971202052),(1645,120960776315076),(1647,11806353092075854307345),(1651,14093884496544902397999),(1652,102763306790159455309299732),(1656,11843363701851131650084),(1660,170157966931520221232220264438032161382406),(1661,8032775075259351767879019085283394),(1663,1711436585662947419),(1681,972865491113812104),(1682,14295810201),(1685,103366643851412),(1687,1080989266975457317),(1689,693275741144415467583859531796),(1690,15301853284),(1697,131956697014313),(1698,972865490711134341),(1701,84628386370172851560062996),(1704,115153431089379335219609608),(1709,14228660308),(1712,17047232638),(1713,1581182),(1723,125356406186101),(1727,1032256),(1728,1015872),(1729,16107708540),(1730,1581180),(1733,16107159676),(1734,1032316),(1738,846776247090651269),(1742,9371761233896812986494),(1761,980563363679120080605477978178)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478315 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2aca105c1a719f1 0x1c24031420d8466 0x8660d38ad480c7 0x1f2210ec1a70e41) (w 0x69c39e421f834e 0x8960d387248447 0x1c7a114c1a70f9d 0x69c227422b834e)) (q (w 0x8c60d3880e845f 0x12ea11ac1a714a5 0x69c661423b834e 0x9060d38cfa847b) (w 0x370a122c1a718f9 0x69c1104247834e 0x3160d380c48443 0x1c52125c1a713ad))) (q (q (w 0x69c070424f834e 0x2660d3809881c3 0x2c209cc1a70271 0x69c04440b1834e) (w 0x69e00280648113 0x2c32128c3a51749 0x187463b8253801e 0x27340dd8705139e)) (q (w 0x3c58e88e884ab 0x9544d88a430bf2 0x1acc36788290ffe 0x1c144e7861d0d32) (w 0x23a43ff8b1c84b3 0x14140248829001e 0x14d44d886d31486 0xca45aa88c904aa)))) (q (q (q (w 0x9644e7893b0c3a 0x270c4e681bb0e0a 0x2bfc354400f9312 0x3640b940498a02) (w 0x59c02040d982b2 0x30c38c40418d8e 0x180c09f8375032e 0x9e0138205018a)) (q (w 0x1f0a061c3b91971 0x12dc2fb80d101ba 0x26c2062c20d0466 0x31611980c503ee) (w 0x3672068c10f18f1 0x31400740dd824e 0x52c1958350818b 0x17e403386a90f86))) (q (q (w 0x31448289cd0db6 0x1b4a033c0dd1566 0x2ddc0f640c58a62 0x35844a940dd835a) (w 0x92459b836e824f 0x31e408b81030302 0x19c454801d1362 0x13e407a414b824e)) (q (w 0x26c40a58d9d0962 0x19c4548127003a 0x3d610d80d480cf 0x299c5c18bab0f85) (w 0x52e10b8bb8824f 0x119c340815b0681 0x13c429780ef0d3a 0x3d630e80f482b7))))) (q (q (q (q (w 0x23144808007126d 0x59e25881c4800f 0x61e0a48501030d 0x61e0c3827103e1) (w 0x7440c385011a45 0xe40f341c583ea 0xd6435381508073 0x71413a827d0292)) (q (w 0x61e51a8149830e 0xfcc03486a704f9 0x2b9a0c3c187035a 0x2b406e41c58292) (w 0x714126802b0256 0xd8a056c149030e 0x2b41368069035a 0x6e40ff80de815b))) (q (q (w 0x2c206ec1c90396 0xac086409f813e 0xae0958a7b015a 0x2482056c6ad15b9) (w 0x1a540b440b1800a 0x14040958a3502fe 0x4b41ab860e81bf 0x37c0958d4507c2)) (q (w 0x4b40a8410d8356 0x445c7412d80d2 0x5a604e81b10293 0x2b9c12680d3025a) (w 0x4ac0d5810d0a8e 0x5a4069410d81be 0x1a42a38ae7049a 0x37c09581511a8a)))) (q (q (q (w 0xd5c1f0854680d3 0x77a096c0df0256 0x25a451884b3131a 0x37c03481a5021a) (w 0x4b457380d30292 0x8ec3dc40698a02 0x49c1cb84330d66 0x220c007885b120a)) (q (w 0x1244e1898912ea 0x3e47480971362 0x1260de8d5116a1 0x14476409781ce) (w 0x240437e870d120a 0x37e5cc823c81a7 0x43635786b1043d 0x3632093c5351661))) (q (q (w 0x2372096cd81000a 0x4120a4c8891a4a 0x1ab4277852f0422 0x5461eb8386820b) (w 0x24220b4c0cb0955 0x2c638686fd0162 0x23e04781d10221 0x34a058c0b11239)) (q (w 0xc2c06941118726 0x61e5b3823482ff 0x78a0d2c3d50051 0x3720d5c1b90396) (w 0x6aa0d8c117099e 0x2eac0eb82511806 0x9cc0d841ab8746 0x6c651c84b706aa)))))) (q (q (q (q (q (w 0x6e40e582fd03fd 0x6ac51c81b1046e 0x6ae1d18bab0352 0x28e440681811015) (w 0x72c0ff41b180da 0x12c456841b98372 0x72603a8890838b 0x23a20dcc1c50371)) (q (w 0xd2c0dc41c580a6 0x8dc0d581b10752 0x1920dcc239044e 0x6fc00941d18356) (w 0x50c36181f90522 0x75e1948397142a 0x32c2041c1150105 0x4423d81ff0ad2))) (q (q (w 0x2294282817b168a 0x74437e80f90106 0x1b0409240838372 0x20c0294125828e) (w 0x1bf406888a480a7 0x49409a40838372 0x34663c84d30996 0x1774121814b0e2d)) (q (w 0x1aa40f4835d02b2 0x4d41da822302e6 0x30d460780d7099e 0xc9c63c8cdf1826) (w 0x20bc3d887710f06 0x34469a86990da2 0x21ec4b688c50d66 0x20c0e3836d1b16)))) (q (q (q (w 0x75c21980530076 0x140dc85210dfa 0x1d7c4c4403b83a2 0x20bc3968c7901ae) (w 0x23a41b686b30da2 0x31e2029c00500ce 0x1a644e180a509a6 0x20e002852100a6)) (q (w 0x19c041800f1151 0x120c1604083800a 0xa440df81ff0902 0x50c05984cf01ba) (w 0x20c2198397142a 0x1410389cf1192 0x6ac0dc81d10076 0x1acc60480988107))) (q (q (w 0x73a04cc69d0002 0x7445040a582d6 0xee01d80d28167 0x252a068cc930411) (w 0x273206ec9c3000a 0x209c0694125834e 0x50e11c80d2826b 0x34a0a5c3ab01a5)) (q (w 0x12dc0314159851e 0x1a4452416b803a 0x6a42778a0a82f7 0x253c38089cd130a) (w 0x1bc45241b99b02 0x6fe1ef8125003a 0x13bc26184a51461 0x14040ba89850022))))) (q (q (q (q (w 0x3cc351894f0352 0xdac0dc41758a72 0x25a0dcc1bf11ca 0x4421d84eb023e) (w 0x1fcc2ae81790b02 0x46c03c81bd094a 0x358c0d489850986 0x22940dc8033006e)) (q (w 0x1a8c0b8853902ea 0x36040df894f01e6 0x2c2c4c24033837e 0x2d844cc8432806f) (w 0x1a8c01b87e50f36 0x239410a81a901e6 0x358a01bc94f0056 0x1cac4148d8116a2))) (q (q (w 0x1a8c01b89bf0066 0x26fa01bc94f0352 0x1cac4c280331612 0x1a6c6b18b511052) (w 0x744a781a91b02 0x172a019c8a501d2 0x196c4048435085e 0x60c121861302c2)) (q (w 0x17dc11981950b82 0x10244c28b09137e 0x2f4426086790d06 0x13c46c0852f0d36) (w 0x3a400e894f0352 0x20a45a84079914a 0xcc48e80790e56 0x1a6c4a781a91ac6)))) (q (q (q (w 0xce452801d1b02 0x2e945368d950031 0xed421f4079874a 0x4dc053812f0022) (w 0x13c463a80ad0402 0x1cac4118a2b01de 0x1a8c29787c51052 0xae01588a4812f)) (q (w 0x252005c00b1ab5 0x10cc00580ef0a5e 0x6204acd830606 0x7b41878121012e) (w 0x2cd403586930b2e 0x2c0c20489bf0bee 0x20a4100872b19d2 0x272c29781570686))) (q (q (w 0x9bc38489cd130a 0x13c41818433012a 0x2c07786a30266 0x4cc01988c50352) (w 0xcc462406b8016 0x4cc035891d00f2 0x5ea005c02b0016 0x2c092894f01f2)) (q (w 0x2eac5c180188017 0x6a4092402b94ce 0x2a1a035c8630067 0x21c03b80c5076a) (w 0x34c00c8b710382 0x299c085823f118a 0x307c52b84510056 0xae00e88a50016))))))) (q (q (q (q (q (q (w 0x74452829b02b9 0x8ec4c24079929e 0xe5c21986b3012b 0x21ec4df807901a6) (w 0xac00588e512da 0x2294037894f1396 0x26b4035894f003a 0x1bc04a89be8057)) (q (w 0xac5aa84330d66 0x21ec4a7801d114a 0x26b400588e512da 0xae38089cb00d6) (w 0x23944b6887b0475 0x1e64c286ad0016 0x34ac03b80cf0635 0xf1c552839115ae))) (q (q (w 0x25603c89be80ef 0x23141da809f0359 0x29ac11f8553014e 0x34c4b6887b14ae) (w 0x88204bc32715f6 0x1740938049093a 0x27c0aa88a4813f 0xd2c46281830022)) (q (w 0x4240788097074a 0x129434386790952 0x33a43ef84090822 0x1ab400588e501ae) (w 0x1cac4118a2b0f42 0x1f1441687f71052 0x2614277852f0d36 0x8fc1f880a6812f)))) (q (q (q (w 0x10cc04b8c1f18f2 0x2734092809500ee 0x26b44e5806b0056 0x1ae1d180d28057) (w 0x34a03bc3a901a5 0xe9c0694095873a 0x27e11680d2812f 0x34a053c30501a5)) (q (w 0x89c06940ad846e 0x33e1cb80d2818b 0x34a074c1db01a5 0xafc06940818102) (w 0x1fe03f80d281e7 0x34a07ccb8d01a5 0x6d406941099712 0x47e0ee80d28237))) (q (q (w 0x34a090c2b301a5 0x8c06941278836 0x2ae05580d28047 0x34a097c15301a5) (w 0x1ec06940918122 0x26e04d80d280f7 0x34a023c04701a5 0x2e2c06941379756)) (q (w 0x5160a280d282a7 0x34a014c02901a5 0x2e0c06940138026 0x2be05780d282ab) (w 0x34a0abc1a501a5 0x20c069415d8356 0x34e0028d808107 0x6ec01941619b16))))) (q (q (q (q (w 0x10602080ae8067 0xca057c0b31295 0x43c1a840b390c6 0x10740458a1a821f) (w 0x12c0c1804f0156 0x22e0c0880c8097 0x12a055c6990b5d 0x1bcc510404b8286)) (q (w 0x294045816f06ba 0x43c63c81170206 0x13e40a740a5864e 0x3140d881670696) (w 0xc9c02580a5015a 0x2dc026404b87be 0x136c1a88143015a 0x1bdc051404d8d22))) (q (q (w 0xec02681f903f6 0x1a2c02580b30df6 0x28e3608a1a809b 0x3600a800d0115) (w 0x1aa426a841d1949 0x2b40628166802b 0x1a5c35f80148117 0x28c02584ad09f2)) (q (w 0x1bec01d86fd009a 0xc9c37e800b0166 0x60201dc199002b 0x295c09b8a39015a) (w 0x1400a806d1152 0x45c08181f28097 0x1b627c81c2809b 0x13463c808b0106)))) (q (q (q (w 0x33c03b83270166 0x20e00a803b0096 0x14e29a869900a5 0x14c4e1809b0249) (w 0x3c4548083018a 0x33c03b84331192 0x19c01d89cf0096 0x2cc1ef8005002a)) (q (w 0xee035834c802b 0x12e00a832b00ca 0x12c193804d18f1 0x12c0678a568097) (w 0x13600a80648097 0x22c026815d00d9 0x1c24025c04b018a 0x45c0568354809b))) (q (q (w 0x12c0a581350362 0x1cc52b404b809a 0x12c00a8c1f0e02 0x1360a18c788097) (w 0x54025806b00c9 0x1dc0108950802b 0x7244a38c1f0296 0xaa010c0150166)) (q (w 0x140e2404b8dfa 0x225a029c0210122 0x229c03886b30476 0x20fc4498bc3183e) (w 0x3a036c01d0166 0x12a038c0050096 0x540078c1f0296 0x14c0368257000a)))))) (q (q (q (q (q (w 0x1bec02540538042 0x5400289b100db 0x26a2010c02100a6 0x8400a804d015e) (w 0x5402580dc80a7 0x1f32025c021009a 0x1ce03d8a6702aa 0x134039814b0095)) (q (w 0x307a010c02100a6 0xaa010c02100d6 0x3a025c0150e1a 0x100c4c6404d800a) (w 0x12c03881c880a7 0x722025c133002a 0x12c38486fb009a 0x4c4029404b8266))) (q (q (w 0x1403383db014e 0x12c04f803b0392 0x4cc08580fb064e 0x5403640218042) (w 0x1c34384802a8077 0xec07b8065002a 0x3200ac0150042 0x2c472400d802e)) (q (w 0x860738b32802f 0xa201dc01d1785 0x1c6c044402989f2 0xf5436180288097) (w 0x2e44ef80aa8053 0x9a029c589042a 0x17bc3ac8acb1842 0x39c18e87a90f56)))) (q (q (q (w 0x1a240b4837a804f 0x1494114858f0c06 0x5b410e82250a66 0x30c6078cdf1736) (w 0x27543d087ab1052 0x1acc18e80010f22 0x143411a406b8d3a 0x63c66f8c0f0da2)) (q (w 0x18543d087ab1052 0x11c41d7879113aa 0x8541b380b905ca 0x1a743598053063a) (w 0x220c4ba89cf0162 0x1402685890bc2 0x1c34382806501ba 0x26c2026c2570dfa))) (q (q (w 0x1294290852f090e 0x1e4400086890da2 0x1a8419e89d51052 0x28458289b080a7) (w 0x8c05e406d8dfa 0x26c4464824b01fa 0x14d4292831f0642 0x53402985210a5e)) (q (w 0x185430d806d1562 0x273c1b3819301ea 0x220c3828d7f0a02 0x17842c486fd12ea) (w 0x270c0268433042a 0x3c058404d8dfa 0x3e12b86fd009a 0x14026c70d00c9))))) (q (q (q (q (w 0x1a4474400f801e 0x3c37e8065000a 0x3e0dd82530e1a 0x2c32029c0150161) (w 0x112007c00f0be6 0x17cc03e40458d3a 0xb2034c6fd001e 0x19c09680b11aee)) (q (w 0x22a44ba888300be 0x1a406e8005001e 0x216a016c6fd07be 0xbdc00a80b100b6) (w 0xb4474836d00ba 0x1ea43d585ef0efe 0x262445489751106 0x1a406e8005001e))) (q (q (w 0x672016c6fd07be 0x33fc11a405f8dfa 0x2bcc41482ed00ae 0x2f6c61a8b990c2a) (w 0x23406a879913aa 0x54058821500b6 0x179402f8699003e 0x25d4441836d00ba)) (q (w 0x13d41ef806901ba 0x3c4c488a90376 0xb601686fd000a 0xb402dc87711d1) (w 0x1bf4002800f01ee 0x91c0c6810c805b 0x3c02d80f680cf 0x87202dc6fd000a)))) (q (q (q (w 0x30d45cc805705da 0x20bc3d8872d17b6 0x25d4441836d00ce 0x16c02e805f000a) (w 0x3740dd84f5005a 0x14454898900d2 0x13400786fd07be 0x25457a800c801f)) (q (w 0x2754589402d81f2 0x4f44bb825f0eda 0x2312026c19b032e 0x23c0ef4057801e) (w 0x16e27384e90966 0x11410e405f8256 0x303c60980de808b 0x19e5658213040a))) (q (q (w 0x2732034c28b027d 0x3c00b406d801e 0x1ce04b805680e3 0x253a02ac16700a9) (w 0x140078133020e 0x139402d407780da 0x4ec00881330926 0x6a4036800512a2)) (q (w 0x1b400289511382 0x1d4031890880b7 0x1dc25b806d000a 0x16e02d870900b6) (w 0x44007800b00bd 0x17c09d89be80bf 0x1b2c0078207001e 0xce280803300b6)))))))) (q (q (q (q (q (q (q (w 0x253c38480791395 0x2cbc00780770066 0x102019c06d000a 0x45402b4041825e) (w 0x17e080814480b7 0x32da028c051140d 0x18e02883ef0d02 0x16aa03ac00f1149)) (q (w 0x15a03bc58b0c2e 0x178c4c240798a8a 0x1f60078d4280f7 0xa92041c18b00ad) (w 0xc8c61781ef04ba 0x226108858d050a 0x2d9c66f809907d1 0x20a43d58791063a))) (q (q (w 0x3022045c0b913aa 0x1a7400086b3063a 0xda40228138811b 0x23e00789ac808b) (w 0x542048c3d50211 0x1bc036409782b2 0x10619b80408133 0x1404dc6fb00d9)) (q (w 0x286007896c813f 0xc2051c00f1395 0x1a74002806d009a 0x30d45ed8757038e) (w 0x1361b480210f52 0x30d45cc82ed0432 0xc401087a917b6 0x2961b4800500da)))) (q (q (q (w 0x44c08080230301 0x23c21980a500ae 0x1b40188499003a 0x35c0e38369000a) (w 0x29c03589f8814f 0x140368031003a 0x28406b869d06d2 0x2612035c00f10f6)) (q (w 0x3c3cc8af31a66 0x1b40e383690062 0x60c69740a7800a 0x1ac0538b130402) (w 0xce406b800f00c2 0x14036803104ae 0x15a035c69d06d2 0x23c43d80a50052))) (q (q (w 0x1b40188499003a 0x10cc0e38369000a 0xa600280cd001e 0x2841208c2111e1) (w 0x1a0430c89ef0eb2 0x14403187a90f56 0x1b401882ef003e 0x71c34e8369000a)) (q (w 0x12140a9800c814b 0x33c404240ab81d2 0x4841c383b5186a 0xf410080ab0c26) (w 0x206c0f280b50176 0x1fc02381890342 0x4cc1ef84af02ce 0x8c0e3869d06d2))))) (q (q (q (q (w 0x39c02b8095012e 0x1b4219884d0d86 0x137427680a5000a 0x18400e808f00d6) (w 0x23c26d802901d6 0x2afa01ec06b003a 0x242035c7a913de 0x34002806d012a)) (q (w 0x23c2a281330a9e 0x1ac028400d803a 0xf4290800d003e 0x39c02b8061038e) (w 0x1b401884330052 0xa634e8369000a 0x19c01ec00f10f5 0x20bc04687b10f36))) (q (q (w 0x1403680311046 0x38a033c69d06d2 0xa40338b9b0a42 0x2a62014c01d011e) (w 0x1e8404685ef004e 0x1b401887a70f52 0x71c3598369000a 0x14cc34e89d319fe)) (q (w 0x323a013c0671736 0x19c2f784ed095a 0x1ea4013831d0d66 0xed41ea8c350866) (w 0x14036801d011e 0x9e051806106d2 0x1344020841f03a5 0x55c04a8023005a)))) (q (q (q (w 0x34d2016c32f0d86 0x1403680310152 0x28c014840906d2 0x1469a404180c2) (w 0x21601e808a80d7 0x104016843300d6 0xc400e808f004e 0xa41b4800500da)) (q (w 0x4cc0f081c70146 0x26fa020c06107be 0x15a428f406b801e 0x15140a381cb02ca) (w 0x108c20e84af0d82 0x1b400e808f0082 0x7840518029000a 0x10603083df0266))) (q (q (w 0x11840f384ad1289 0x108c002806d0d7e 0x28c014801d011e 0x21421940418082) (w 0x1ac0548027005a 0xc400e808f0082 0x10241b4800500da 0x7840e380a30052)) (q (w 0x9e03083df0266 0x274c67f85a10461 0x19c5cd85330d3a 0xc2016c0610146) (w 0xda4002806d010a 0x10603081c70146 0x24a042c00f1309 0x1540e584d102ca)))))) (q (q (q (q (q (w 0x12bc36081e7028e 0x28401685fd083a 0x1484020806b0846 0x7404780671736) (w 0x28c014800500da 0x11c02f81d2805b 0x10cc04a8023001a 0xa400e808f005a)) (q (w 0x12a006c0270146 0x18644f780a1007a 0x3ac06d831f0c3e 0x126402880630f52) (w 0x1b401882ef003e 0x28c34e8369000a 0x112011c061038e 0x28401e82ed014e))) (q (q (w 0x1343d48bdb1732 0x3402b80e70042 0xc405180610046 0x27c1b4800500da) (w 0x262010c075001b 0x8e010800d005e 0xca005c00f0015 0x218c01940278192)) (q (w 0xb603780328053 0x4a017c6fb0065 0x46400b4013866a 0x1e0bf80068063) (w 0x15a019c6df03bd 0x5dc02b404182c6 0x11e2a78056808b 0x15a025c08100ad)))) (q (q (q (w 0xe9402b404d8202 0x1560ea805680a3 0x15a02fc1d900ad 0x1fc02b40618226) (w 0x19e0e6805680c7 0xca02bc18500ad 0x23a019c4e7035e 0x34058406d803a)) (q (w 0x16c60f406f864e 0x11c025808280ff 0xf1c1978126808f 0x20603e80168097) (w 0x2c2045c3670161 0x3c01840218042 0xde01b80748063 0xf4050820b0109))) (q (q (w 0x23c066806b0146 0x246007802a811b 0x236038808d0162 0x23403280910115) (w 0x303c0c3408d80e2 0x1eac414818f19be 0x275429985250f42 0x1acc05c80d10f22)) (q (w 0xf40138433063a 0x1ac05882150142 0x194010808b019a 0xc9c28e808c8043) (w 0x8605180750042 0x12dc0a4801102f9 0x8604680211112 0x1062006c00d00a5))))) (q (q (q (q (w 0xaa405f87b7004a 0x14cc3c387fd021a 0x19f452380a10f52 0x84430e801f0152) (w 0x1a64006826505de 0xdb40e3801d00d6 0x28c0108065019a 0x2e005809b00e2)) (q (w 0x22944e5836b01e9 0x2a006c07d001e 0x1e45da400b9ac6 0x860228384803b) (w 0x62012c0d30015 0x21200cc061009a 0x9e005806b020a 0x9c018802900e9))) (q (q (w 0x2c40128071096e 0x1ac365800c804f 0x94013808f01fe 0x2c002806500e2) (w 0x1b2c0b0400d8162 0x3400780ff0056 0x9e005800500ca 0x39438b80ed0445)) (q (w 0x22400d80d901c2 0x1e8429a81bd0d32 0x1ffc3b888231456 0x187410882f11052) (w 0x2c545882f0f16 0x1fc015401b80d6 0x1940288d810d96 0x34007800b000a)))) (q (q (q (w 0x149c06382448053 0x30bc2d681730092 0x35c02e84f500ee 0x1ffc3fb80850102) (w 0x20b41c88d2b0ee2 0x2d44219882f1052 0x1a6430e85350036 0x84401481bd004a)) (q (w 0x9c03a800f002e 0x1403280a1007a 0x36006800b00d6 0x3400bc11d0015) (w 0x20d401f81a2801b 0x6dc5f387570fe6 0x6e278852f0d5a 0x1454013c03309c5))) (q (q (w 0x32f401c8cda8053 0x1a3425780128063 0x186c20a8c7a8027 0x5c00586ad00d6) (w 0x2e7406b815e8067 0x14bc5cd882f0f36 0x19408d8433002e 0x2c410a800b000a)) (q (w 0x1ac038800d002a 0x2c002806500aa 0x2c002803700ea 0x3400a80b1001e) (w 0x16040d9804a806f 0x6c673855f049e 0x185408887f3106a 0x2f9c050803d0066))))))) (q (q (q (q (q (w 0x325c0db815b0866 0x2fe427880ef06d6 0x2c40008215006e 0x14bc0388065002a) (w 0x5c006806b0d5a 0x16012800b000a 0x3fc03a401b811e 0x32c03440258036)) (q (w 0x4c26d40038006 0x104031803503fa 0x4e00680570106 0x3400980470039) (w 0x840794013801e 0x47c0cf809d02b2 0x76039806700be 0x8541b5814113fd))) (q (q (w 0x87c52d88310043 0x1ab403586990c2a 0x5c29985250016 0x1f403840018002) (w 0x10ac3ba84428067 0x15cc3d98799010a 0x1854000821f0042 0x14cc292806b0d32)) (q (w 0xcc06a803d002e 0x2c410a802506d6 0x1ac038800d002a 0xce27a80848003) (w 0x600b80250002 0x2164009816f0031 0xf1c084801d001e 0x22009c00d00e6)))) (q (q (q (w 0xf7c0098009801e 0x344219800d00e6 0x54058836b042a 0x1c40358025001a) (w 0x6002808f0002 0x3c409180030e7d 0x14006800b063a 0x1e8411787850456)) (q (w 0x87c01087911456 0x741fa400380d6 0xc2198007078e 0x9403986130c2a) (w 0x1a942c486ad0d32 0x1ac03880010016 0x5c29985250a42 0xf400680150162))) (q (q (w 0xdac00085e101aa 0x540588215004a 0x60358071001a 0xcbc039801d024d) (w 0x340398009078e 0x34421983df0036 0x4058836b042a 0x340358071002a)) (q (w 0x28438480a3004a 0xe06084588003 0x60058001034d 0x5c1b580590145) (w 0x2c403882150002 0x1ac006800b002a 0x2c0d380ff00ea 0x23c00581a70e12))))) (q (q (q (q (w 0x161198001800a 0x2003c1290001 0xb40004009809e 0x2c401180008017) (w 0x2872006c0650003 0x5e04780138012 0x28c03a831500e1 0x340d480b1002e)) (q (w 0x24400486a90a02 0x3638480098026 0x34032803b011d 0x260098009005e) (w 0xa428d8031000d 0x12b427c8a1d004e 0x24003c0111962 0x5ac15580a2801b))) (q (q (w 0x23c03888a506d6 0x6a400680b1001e 0x1b2c0158d630016 0x3614004800f000e) (w 0x1e03281a91ac6 0x3600a80018002 0x1d7c0c880c10085 0x80c10787590fee)) (q (w 0x2d2459187ab0f5e 0xbbc0e38535003e 0x4602e8007001a 0xa002c00506a1) (w 0x1746a58b4903d6 0x419c80a1010a 0x1f9c0e387591842 0xdb400f87ab0efe)))) (q (q (w 0x21c25b800d000e 0x14038807b001a 0x402d800700de 0x212000c009001e) (w 0x3c050807b0022 0x1c038836d0002 0x1d4019812d0012 0x403680748003)) (w 0x580b3000e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h30 h56 h64 h91 h92 h100 h107 h122 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478315 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,(R u1 Z5 1),(R u1 Z5 1)⟩,Z864,(R u101 (R u65 Z1692 65) 101),(R u37 Z2706 37)⟩,⟨⟨Z293,Z3936,Z293,Z293⟩,Z1024,(R u101 Z1939 101),(R u57 Z2925 57)⟩,⟨⟨Z473,(R Z4013 u56 56),Z473,Z473⟩,Z1215,(R u124 (R u107 Z2259 107) 124),(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨Z695,(R Z4108 u100 100),Z695,Z695⟩,Z1489,(R Z2461 u64 64),Z3512⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,Z891,Z1757,(R Z2776 u56 56)⟩,⟨⟨(R u7 Z336 7),Z3954,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1089,Z2053,(R u57 Z2955 57)⟩,⟨⟨Z494,Z4033,Z494,Z494⟩,(R u57 Z1245 57),Z2329,Z3325⟩,⟨⟨(R u71 Z733 71),Z4129,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1536,Z2541,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3896,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z914,Z1842,Z2800⟩,⟨⟨(R u1 Z389 1),Z3974,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1127,Z2139,(R u121 Z3143 121)⟩,⟨⟨Z569,(R Z4067 u100 100),Z569,Z569⟩,Z1312,Z2359,Z3386⟩,⟨⟨Z774,Z4156,Z774,Z774⟩,Z1568,(R Z2593 u122 122),Z3656⟩⟩,⟨⟨⟨Z164,(R Z3915 u100 100),Z164,Z164⟩,Z989,(R u101 Z1901 101),Z2858⟩,⟨⟨Z447,Z3993,Z447,Z447⟩,(R u71 Z1174 71),(R u107 Z2205 107),Z3228⟩,⟨⟨Z628,Z4089,Z628,Z628⟩,(R (R (R u91 Z1391 91) u92 92) u123 123),Z2392,Z3443⟩,⟨Z807,Z1611,Z2651,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3786,(R u65 Z21 65),(R u65 Z21 65)⟩,Z869,Z1712,(R u101 Z2734 101)⟩,⟨⟨(R u7 Z315 7),Z3940,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1032,(R u37 (R u7 Z1962 7) 37),(R u57 Z2929 57)⟩,⟨⟨Z479,Z4019,Z479,Z479⟩,Z1222,Z2276,(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨Z703,(R Z4113 u100 100),Z703,Z703⟩,Z1496,(R u57 Z2490 57),Z3531⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R u1 Z45 1),(R u1 Z45 1)⟩,Z897,Z1765,Z2786⟩,⟨⟨(R u7 Z340 7),Z3959,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1102 u30 30),(R u57 Z2074 57),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R u91 Z525 91),(R Z4053 u100 100),(R u91 Z525 91),(R u91 Z525 91)⟩,(R u121 Z1268 121),Z2335,Z3335⟩,⟨⟨(R u71 Z745 71),Z4134,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1543,Z2562,Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3900,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u91 Z945 91),(R u37 Z1876 37),Z2806⟩,⟨⟨(R u1 Z402 1),Z3979,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u7 Z1139 7),Z2143,Z3155⟩,⟨⟨Z577,Z4072,Z577,Z577⟩,Z1322,Z2367,Z3415⟩,⟨⟨Z778,Z4161,Z778,Z778⟩,Z1581,Z2616,Z3665⟩⟩,⟨⟨⟨Z184,Z3920,Z184,Z184⟩,Z995,(R u37 Z1907 37),Z2908⟩,⟨⟨Z453,Z3998,Z453,Z453⟩,Z1183,(R (R u107 Z2221 107) u123 123),(R Z3233 u64 64)⟩,⟨⟨Z641,Z4093,Z641,Z641⟩,Z1406,(R u107 Z2420 107),Z3451⟩,⟨Z811,(R (R Z1629 u30 30) u64 64),(R u124 Z2675 124),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3817,(R u65 Z26 65),(R u65 Z26 65)⟩,Z877,Z1727,Z2748⟩,⟨⟨(R u71 Z321 71),Z3945,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1054,(R u101 (R u71 Z1988 71) 101),(R u121 Z2942 121)⟩,⟨⟨Z483,Z4023,Z483,Z483⟩,Z1226,(R u37 Z2294 37),(R u128 Z3314 128)⟩,⟨⟨(R u7 Z710 7),Z4119,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1527,(R u57 Z2503 57),Z3563⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R u65 Z65 65),(R u65 Z65 65)⟩,Z904,Z1822,Z2792⟩,⟨⟨Z360,Z3965,Z360,Z360⟩,Z1109,(R u121 Z2100 121),(R u57 Z3111 57)⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z4058,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,(R u121 (R u91 Z1276 91) 121),Z2342,Z3353⟩,⟨⟨(R u71 Z751 71),Z4139,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1548,Z2566,Z3619⟩⟩,⟨⟨⟨Z141,Z3904,Z141,Z141⟩,(R u91 Z958 91),(R u101 Z1889 101),(R Z2829 u56 56)⟩,⟨⟨(R u65 Z418 65),Z3984,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1149 7),Z2158,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R Z597 u92 92),Z4077,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1338 u92 92) u122 122),Z2374,Z3427⟩,⟨Z790,(R u91 Z1590 91),Z2632,Z3689⟩⟩,⟨⟨⟨Z261,Z3926,Z261,Z261⟩,Z1002,(R u37 Z1911 37),(R u57 Z2917 57)⟩,⟨⟨Z457,Z4004,Z457,Z457⟩,Z1194,Z2236,(R u128 Z3240 128)⟩,⟨⟨Z652,Z4099,Z652,Z652⟩,(R (R Z1418 u27 27) u60 60),Z2436,Z3458⟩,⟨(R u65 Z840 65),(R u128 Z1636 128),(R u124 Z2682 124),Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3833,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z881,Z1734,Z2762⟩,⟨⟨(R u71 Z331 71),Z3949,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1075 u69 69),Z2011,(R u57 Z2951 57)⟩,⟨⟨Z487,Z4028,Z487,Z487⟩,Z1233,(R u101 Z2311 101),Z3321⟩,⟨⟨(R u7 Z720 7),Z4123,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1532,(R u121 Z2525 121),Z3569⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,(R u65 Z70 65),(R u65 Z70 65)⟩,Z908,Z1834,Z2796⟩,⟨⟨(R u71 Z368 71),Z3969,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1123,Z2122,(R u57 Z3118 57)⟩,⟨⟨Z560,Z4063,Z560,Z560⟩,Z1288,Z2348,Z3375⟩,⟨⟨Z768,Z4151,Z768,Z768⟩,Z1556,(R Z2588 u122 122),Z3645⟩⟩,⟨⟨⟨Z159,Z3910,Z159,Z159⟩,Z973,(R u101 Z1895 101),Z2853⟩,⟨⟨Z441,Z3988,Z441,Z441⟩,(R u71 Z1165 71),(R Z2167 u122 122),(R u128 Z3199 128)⟩,⟨⟨Z605,Z4082,Z605,Z605⟩,(R u91 Z1381 91),Z2379,Z3434⟩,⟨Z798,(R u91 Z1597 91),(R Z2644 u123 123),Z3701⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3930,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1020 u92 92),(R u101 Z1934 101),(R u57 Z2921 57)⟩,⟨⟨Z467,Z4008,Z467,Z467⟩,Z1209,(R u124 (R u107 Z2252 107) 124),(R Z3263 u123 123)⟩,⟨⟨Z682,(R Z4103 u100 100),Z682,Z682⟩,(R Z1471 u30 30),(R Z2456 u64 64),Z3488⟩,⟨(R u65 Z849 65),(R u37 (R u1 Z1666 1) 37),(R u124 Z2691 124),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3782,(R u1 Z15 1),(R u1 Z15 1)⟩,Z865,(R u101 (R u65 Z1698 65) 101),(R u37 Z2710 37)⟩,⟨⟨(R u7 Z304 7),Z3937,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1025,(R u101 Z1940 101),(R u57 Z2926 57)⟩,⟨⟨Z476,Z4015,Z476,Z476⟩,Z1219,(R u124 Z2261 124),(R u128 Z3298 128)⟩,⟨⟨Z699,(R Z4109 u100 100),Z699,Z699⟩,Z1493,(R u128 Z2464 128),Z3515⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,(R u1 Z40 1),(R u1 Z40 1)⟩,Z892,Z1758,Z2780⟩,⟨⟨(R u7 Z337 7),Z3955,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1092,(R Z2058 u100 100),(R u57 Z2956 57)⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4050,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,(R u57 Z1253 57),Z2330,Z3327⟩,⟨⟨(R u71 Z736 71),Z4130,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1537,Z2547,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3897,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z917,Z1843,Z2802⟩,⟨⟨(R u1 Z392 1),Z3975,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1128,Z2140,(R u121 Z3144 121)⟩,⟨⟨Z570,Z4068,Z570,Z570⟩,(R Z1313 u30 30),Z2361,Z3390⟩,⟨⟨Z775,Z4157,Z775,Z775⟩,Z1569,Z2594,Z3658⟩⟩,⟨⟨⟨Z178,(R Z3916 u100 100),Z178,Z178⟩,Z991,(R u101 (R Z1904 u69 69) 101),(R u128 Z2887 128)⟩,⟨⟨Z450,Z3994,Z450,Z450⟩,(R u71 Z1175 71),(R (R u107 Z2217 107) u123 123),Z3230⟩,⟨⟨Z631,Z4090,Z631,Z631⟩,(R (R (R u91 Z1392 91) u92 92) u123 123),(R Z2404 u43 43),Z3445⟩,⟨Z808,Z1612,Z2657,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R u65 Z22 65),(R u65 Z22 65)⟩,Z873,Z1723,(R u101 Z2736 101)⟩,⟨⟨(R u7 Z316 7),Z3941,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1971 7) 37),(R u121 Z2939 121)⟩,⟨⟨Z480,Z4020,Z480,Z480⟩,Z1223,(R u37 Z2278 37),(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨Z704,Z4114,Z704,Z704⟩,Z1497,(R u57 Z2493 57),Z3534⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3877,(R u65 Z62 65),(R u65 Z62 65)⟩,Z899,(R Z1791 u43 43),Z2788⟩,⟨⟨(R u7 Z341 7),Z3960,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1103,(R Z2086 u43 43),Z3105⟩,⟨⟨(R u107 (R u91 Z529 91) 107),Z4054,(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,(R u121 Z1270 121),Z2339,Z3337⟩,⟨⟨(R u71 Z746 71),Z4135,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1544,Z2563,Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3901,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z947,(R u37 Z1879 37),Z2817⟩,⟨⟨(R u1 Z405 1),Z3980,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u7 Z1143 7),Z2150,Z3158⟩,⟨⟨Z587,Z4073,Z587,Z587⟩,Z1331,Z2368,Z3417⟩,⟨⟨Z780,(R Z4163 u56 56),Z780,Z780⟩,Z1582,Z2618,Z3666⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3921,(R Z189 u100 100),(R Z189 u100 100)⟩,Z996,(R u37 Z1908 37),(R u57 Z2914 57)⟩,⟨⟨Z454,Z3999,Z454,Z454⟩,Z1184,(R (R u107 Z2222 107) u123 123),(R Z3234 u64 64)⟩,⟨⟨Z644,Z4094,Z644,Z644⟩,Z1408,(R u107 Z2427 107),Z3452⟩,⟨(R u1 Z814 1),(R (R Z1630 u30 30) u64 64),Z2677,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3820,(R u65 Z31 65),(R u65 Z31 65)⟩,Z878,Z1728,Z2753⟩,⟨⟨(R u71 Z322 71),Z3946,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1056,(R u101 (R u71 Z1997 71) 101),(R u121 Z2943 121)⟩,⟨⟨Z484,Z4024,Z484,Z484⟩,Z1227,(R u101 Z2304 101),Z3317⟩,⟨⟨(R u7 Z713 7),Z4120,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1528,(R u121 Z2516 121),Z3564⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,Z905,Z1825,Z2793⟩,⟨⟨(R u71 Z362 71),Z3966,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1112,(R u121 (R u107 Z2102 107) 121),(R u57 Z3112 57)⟩,⟨⟨Z546,Z4059,Z546,Z546⟩,(R u121 (R u91 Z1277 91) 121),Z2343,Z3359⟩,⟨⟨Z758,Z4147,Z758,Z758⟩,Z1550,Z2567,Z3620⟩⟩,⟨⟨⟨Z155,Z3907,Z155,Z155⟩,(R u91 Z961 91),(R u101 Z1890 101),(R Z2830 u56 56)⟩,⟨⟨(R u65 Z422 65),Z3985,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1151,Z2161,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z598 u92 92),Z4078,(R Z598 u92 92),(R Z598 u92 92)⟩,(R Z1339 u122 122),Z2375,Z3430⟩,⟨Z791,(R u91 Z1591 91),Z2636,Z3690⟩⟩,⟨⟨⟨Z264,Z3927,Z264,Z264⟩,Z1006,(R u37 Z1912 37),(R u57 Z2918 57)⟩,⟨⟨Z459,(R Z4005 u100 100),Z459,Z459⟩,Z1196,Z2238,(R u128 Z3241 128)⟩,⟨⟨(R Z675 u30 30),Z4100,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1447,Z2437,Z3469⟩,⟨(R u65 Z843 65),(R u128 Z1641 128),(R u124 Z2684 124),Z3759⟩⟩⟩,⟨⟨⟨⟨Z35,Z3854,Z35,Z35⟩,Z882,Z1735,Z2770⟩,⟨⟨(R u71 Z332 71),Z3950,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1076,Z2022,(R u57 Z2952 57)⟩,⟨⟨Z488,Z4029,Z488,Z488⟩,Z1235,(R u101 Z2316 101),Z3322⟩,⟨⟨(R u7 Z722 7),(R Z4124 u56 56),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1533,(R u121 Z2529 121),Z3570⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R u65 Z71 65),(R u65 Z71 65)⟩,Z909,Z1836,Z2797⟩,⟨⟨(R u71 Z369 71),Z3970,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1124,Z2126,(R u57 Z3123 57)⟩,⟨⟨Z563,Z4064,Z563,Z563⟩,(R Z1309 u30 30),Z2349,Z3382⟩,⟨⟨Z770,Z4152,Z770,Z770⟩,Z1557,(R Z2589 u122 122),Z3651⟩⟩,⟨⟨⟨Z160,Z3912,Z160,Z160⟩,Z976,(R u101 Z1896 101),Z2855⟩,⟨⟨Z443,Z3989,Z443,Z443⟩,(R u71 Z1167 71),(R Z2168 u122 122),(R u128 Z3200 128)⟩,⟨⟨(R Z621 u5 5),Z4084,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R u91 Z1388 91) u92 92),Z2381,Z3436⟩,⟨Z799,(R u91 Z1598 91),(R Z2645 u123 123),Z3703⟩⟩,⟨⟨⟨Z285,(R Z3931 u56 56),Z285,Z285⟩,(R Z1021 u92 92),(R u101 Z1936 101),(R u57 Z2922 57)⟩,⟨⟨Z469,Z4010,Z469,Z469⟩,Z1210,(R u107 Z2253 107),(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨Z685,(R Z4104 u100 100),Z685,Z685⟩,(R Z1472 u30 30),(R Z2458 u64 64),Z3505⟩,⟨(R u65 Z853 65),(R u37 (R u1 Z1672 1) 37),(R Z2696 u100 100),Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3783,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z866,(R u101 (R u65 Z1703 65) 101),(R u37 Z2716 37)⟩,⟨⟨(R u7 Z306 7),Z3938,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1028,Z1957,(R u57 Z2927 57)⟩,⟨⟨Z477,Z4016,Z477,Z477⟩,Z1220,(R u124 Z2265 124),(R u128 (R u124 Z3301 124) 128)⟩,⟨⟨Z701,(R (R Z4110 u56 56) u100 100),Z701,Z701⟩,Z1494,(R u128 Z2471 128),Z3524⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R u1 Z42 1),(R u1 Z42 1)⟩,Z894,(R Z1760 u100 100),Z2783⟩,⟨⟨(R u7 Z338 7),(R Z3956 u56 56),(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1098 u30 30),Z2064,(R u57 Z3010 57)⟩,⟨⟨(R u91 Z522 91),Z4051,(R u91 Z522 91),(R u91 Z522 91)⟩,(R u57 Z1254 57),Z2332,Z3328⟩,⟨⟨(R u71 Z739 71),Z4131,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1538,Z2554,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3898,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z942 u27 27),Z1844,Z2803⟩,⟨⟨(R u1 Z395 1),(R Z3976 u56 56),(R u1 Z395 1),(R u1 Z395 1)⟩,(R u7 Z1135 7),Z2141,(R u121 Z3149 121)⟩,⟨⟨Z571,Z4069,Z571,Z571⟩,(R Z1314 u30 30),Z2362,Z3395⟩,⟨⟨Z776,(R Z4158 u56 56),Z776,Z776⟩,(R Z1579 u27 27),Z2600,Z3661⟩⟩,⟨⟨⟨Z179,Z3918,Z179,Z179⟩,Z992,Z1905,(R u128 Z2894 128)⟩,⟨⟨Z451,(R Z3995 u56 56),Z451,Z451⟩,Z1177,(R (R u107 Z2219 107) u123 123),Z3231⟩,⟨⟨Z632,Z4091,Z632,Z632⟩,(R (R u91 Z1393 91) u123 123),(R Z2408 u43 43),Z3446⟩,⟨Z809,(R Z1627 u30 30),Z2663,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3806,(R u65 Z23 65),(R u65 Z23 65)⟩,Z875,Z1724,(R u101 Z2738 101)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3942,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1048 u5 5),(R u37 (R u7 Z1973 7) 37),(R u121 Z2940 121)⟩,⟨⟨Z481,Z4021,Z481,Z481⟩,Z1224,(R u37 Z2281 37),(R u128 (R u124 Z3308 124) 128)⟩,⟨⟨Z705,Z4115,Z705,Z705⟩,Z1498,(R u57 Z2497 57),Z3540⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,(R u65 Z63 65),(R u65 Z63 65)⟩,Z901,(R Z1814 u100 100),Z2790⟩,⟨⟨(R u7 Z342 7),Z3961,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1105,(R u121 (R u107 Z2093 107) 121),(R u57 Z3106 57)⟩,⟨⟨(R u91 Z531 91),Z4055,(R u91 Z531 91),(R u91 Z531 91)⟩,(R u121 Z1271 121),Z2340,Z3339⟩,⟨⟨(R u71 Z748 71),(R Z4136 u56 56),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1545,Z2564,Z3617⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3902,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u91 Z948 91),(R u37 Z1880 37),Z2821⟩,⟨⟨Z410,Z3981,Z410,Z410⟩,(R u7 Z1145 7),Z2152,(R Z3179 u64 64)⟩,⟨⟨(R Z595 u92 92),Z4074,(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R Z1336 u92 92) u122 122),Z2370,Z3424⟩,⟨⟨Z787,(R Z4164 u56 56),Z787,Z787⟩,(R u91 Z1584 91),Z2619,Z3668⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3922,(R Z190 u100 100),(R Z190 u100 100)⟩,Z999,(R u37 Z1909 37),(R u57 Z2915 57)⟩,⟨⟨Z455,Z4002,Z455,Z455⟩,Z1187,Z2223,(R Z3235 u64 64)⟩,⟨⟨(R Z647 u69 69),(R Z4095 u56 56),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1411,Z2432,Z3454⟩,⟨(R u1 Z817 1),(R Z1631 u64 64),(R u124 Z2678 124),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,Z879,Z1729,Z2758⟩,⟨⟨(R u71 Z327 71),Z3947,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1058,(R u101 (R u71 Z1999 71) 101),(R u121 Z2944 121)⟩,⟨⟨Z485,Z4025,Z485,Z485⟩,Z1229,(R u101 Z2307 101),Z3318⟩,⟨⟨(R u7 Z714 7),Z4121,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1529,(R u121 Z2519 121),Z3566⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R u65 Z68 65),(R u65 Z68 65)⟩,Z906,Z1830,Z2794⟩,⟨⟨(R u71 Z365 71),Z3967,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1115,(R u121 (R u107 Z2106 107) 121),(R u57 Z3116 57)⟩,⟨⟨Z558,Z4060,Z558,Z558⟩,(R u121 Z1279 121),Z2345,Z3372⟩,⟨⟨Z761,Z4148,Z761,Z761⟩,Z1553,Z2570,Z3632⟩⟩,⟨⟨⟨Z156,Z3908,Z156,Z156⟩,Z966,(R u101 Z1891 101),Z2833⟩,⟨⟨Z436,Z3986,Z436,Z436⟩,(R u71 Z1161 71),(R Z2164 u122 122),(R Z3183 u30 30)⟩,⟨⟨Z599,(R Z4079 u100 100),Z599,Z599⟩,(R (R Z1340 u92 92) u122 122),Z2376,Z3432⟩,⟨Z796,(R u91 Z1592 91),(R Z2641 u123 123),Z3691⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3928,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1017 u92 92),(R u37 Z1913 37),(R u57 Z2919 57)⟩,⟨⟨Z460,Z4006,Z460,Z460⟩,Z1199,Z2241,(R u128 Z3246 128)⟩,⟨⟨(R Z678 u30 30),Z4101,(R Z678 u30 30),(R Z678 u30 30)⟩,(R Z1469 u30 30),Z2442,Z3477⟩,⟨(R u65 Z845 65),(R Z1653 u92 92),Z2686,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,Z884,Z1755,Z2771⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3951,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1080,Z2029,(R u57 Z2953 57)⟩,⟨⟨Z490,(R Z4030 u56 56),Z490,Z490⟩,(R u57 Z1242 57),(R u101 Z2317 101),Z3323⟩,⟨⟨(R u7 Z723 7),(R Z4125 u56 56),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1534,(R u121 Z2532 121),Z3582⟩⟩,⟨⟨⟨Z87,Z3886,Z87,Z87⟩,Z910,Z1837,Z2798⟩,⟨⟨Z386,Z3971,Z386,Z386⟩,Z1125,Z2135,(R u121 Z3138 121)⟩,⟨⟨Z567,Z4065,Z567,Z567⟩,(R Z1310 u30 30),Z2351,Z3384⟩,⟨⟨Z771,Z4153,Z771,Z771⟩,Z1562,(R Z2591 u122 122),Z3653⟩⟩,⟨⟨⟨Z161,Z3913,Z161,Z161⟩,Z977,(R u101 Z1898 101),Z2856⟩,⟨⟨Z444,Z3990,Z444,Z444⟩,(R u71 Z1169 71),(R Z2169 u122 122),(R Z3209 u122 122)⟩,⟨⟨(R Z625 u5 5),Z4085,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2382,Z3437⟩,⟨Z801,Z1603,Z2647,Z3708⟩⟩,⟨⟨⟨Z287,(R Z3932 u56 56),Z287,Z287⟩,(R Z1022 u92 92),(R u101 Z1937 101),(R u57 Z2923 57)⟩,⟨⟨Z470,Z4011,Z470,Z470⟩,Z1212,(R u124 (R u107 Z2255 107) 124),(R u128 (R u124 Z3295 124) 128)⟩,⟨⟨Z688,(R Z4105 u100 100),Z688,Z688⟩,Z1475,(R Z2459 u64 64),Z3506⟩,⟨(R u65 Z856 65),(R u37 (R u1 Z1677 1) 37),Z2700,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3784,(R u65 Z19 65),(R u65 Z19 65)⟩,Z868,(R u101 (R u65 Z1704 65) 101),Z2722⟩,⟨⟨(R u7 Z311 7),Z3939,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1030,Z1958,(R u57 Z2928 57)⟩,⟨⟨Z478,Z4018,Z478,Z478⟩,Z1221,(R u124 Z2268 124),(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨Z702,(R Z4112 u100 100),Z702,Z702⟩,Z1495,Z2488,Z3528⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,Z895,(R Z1761 u100 100),Z2784⟩,⟨⟨(R u7 Z339 7),Z3958,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1101 u30 30),(R u57 Z2070 57),(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R u107 Z523 107),Z4052,(R u107 Z523 107),(R u107 Z523 107)⟩,(R u121 (R u91 Z1265 91) 121),Z2333,Z3333⟩,⟨⟨(R u71 Z742 71),Z4133,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1540,Z2560,Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3899,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z943 u27 27),(R u37 Z1873 37),Z2804⟩,⟨⟨(R u1 Z398 1),Z3978,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1137 7),Z2142,(R u121 Z3150 121)⟩,⟨⟨Z572,Z4070,Z572,Z572⟩,Z1319,Z2366,Z3401⟩,⟨⟨Z777,Z4160,Z777,Z777⟩,(R u91 Z1580 91),Z2615,Z3663⟩⟩,⟨⟨⟨Z181,Z3919,Z181,Z181⟩,Z994,(R u37 Z1906 37),(R u128 Z2900 128)⟩,⟨⟨Z452,Z3997,Z452,Z452⟩,Z1182,(R (R u107 Z2220 107) u123 123),(R Z3232 u64 64)⟩,⟨⟨Z635,Z4092,Z635,Z635⟩,Z1405,(R u107 Z2409 107),Z3449⟩,⟨Z810,(R (R Z1628 u30 30) u64 64),Z2674,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R u65 Z25 65),(R u65 Z25 65)⟩,Z876,Z1726,(R u101 Z2740 101)⟩,⟨⟨(R u71 Z320 71),Z3944,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1051,(R u37 (R u7 Z1974 7) 37),(R u121 Z2941 121)⟩,⟨⟨Z482,(R Z4022 u100 100),Z482,Z482⟩,Z1225,(R u37 Z2291 37),(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨(R u7 Z707 7),Z4118,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1499,(R u57 Z2499 57),Z3545⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3879,(R u65 Z64 65),(R u65 Z64 65)⟩,Z902,Z1819,Z2791⟩,⟨⟨(R u7 Z344 7),Z3962,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1107,(R u121 Z2096 121),(R u57 Z3110 57)⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z4056,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,(R u121 (R u91 Z1274 91) 121),Z2341,Z3351⟩,⟨⟨(R u71 Z749 71),Z4138,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1546,Z2565,Z3618⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3903,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u91 Z952 91),(R u37 (R Z1888 u5 5) 37),Z2824⟩,⟨⟨(R u65 Z415 65),Z3983,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1148 7),Z2156,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R Z596 u92 92),(R Z4075 u56 56),(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R Z1337 u92 92) u122 122),Z2373,Z3425⟩,⟨⟨Z788,Z4167,Z788,Z788⟩,(R u91 Z1585 91),Z2630,Z3670⟩⟩,⟨⟨⟨Z247,Z3925,Z247,Z247⟩,Z1000,(R u37 Z1910 37),(R u57 Z2916 57)⟩,⟨⟨Z456,Z4003,Z456,Z456⟩,Z1193,Z2234,(R Z3236 u64 64)⟩,⟨⟨(R Z651 u69 69),(R Z4096 u56 56),(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1416 u27 27) u60 60),Z2435,Z3456⟩,⟨Z833,(R (R Z1632 u30 30) u64 64),Z2680,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,Z880,Z1732,Z2760⟩,⟨⟨(R u71 Z328 71),(R Z3948 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1072 u69 69),(R u101 (R u71 Z2000 71) 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z486,Z4027,Z486,Z486⟩,Z1232,(R u101 Z2310 101),Z3319⟩,⟨⟨(R u7 Z719 7),Z4122,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1531,(R u121 Z2523 121),Z3568⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,(R u65 Z69 65),(R u65 Z69 65)⟩,Z907,Z1831,Z2795⟩,⟨⟨(R u71 Z366 71),(R Z3968 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1117,Z2117,(R u57 Z3117 57)⟩,⟨⟨Z559,(R Z4061 u56 56),Z559,Z559⟩,(R u121 Z1280 121),Z2346,Z3373⟩,⟨⟨Z764,(R Z4149 u56 56),Z764,Z764⟩,Z1555,Z2583,Z3635⟩⟩,⟨⟨⟨Z158,Z3909,Z158,Z158⟩,Z970,(R u101 Z1892 101),Z2839⟩,⟨⟨Z440,(R Z3987 u100 100),Z440,Z440⟩,(R u71 Z1163 71),(R Z2166 u122 122),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z602,(R Z4080 u100 100),Z602,Z602⟩,(R u91 Z1378 91),Z2378,Z3433⟩,⟨Z797,Z1594,(R Z2642 u123 123),Z3696⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3929,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1018 u92 92),(R u37 Z1915 37),(R u57 Z2920 57)⟩,⟨⟨Z465,Z4007,Z465,Z465⟩,(R Z1205 u56 56),(R u107 Z2250 107),(R u128 Z3247 128)⟩,⟨⟨Z680,Z4102,Z680,Z680⟩,(R Z1470 u30 30),Z2444,Z3481⟩,⟨(R u65 Z847 65),Z1659,(R u124 Z2688 124),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,Z887,Z1756,Z2773⟩,⟨⟨Z334,Z3953,Z334,Z334⟩,Z1088,(R Z2034 u56 56),(R u57 Z2954 57)⟩,⟨⟨Z493,Z4032,Z493,Z493⟩,(R u57 Z1244 57),Z2325,Z3324⟩,⟨⟨(R u7 Z725 7),Z4128,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1535,Z2537,Z3583⟩⟩,⟨⟨⟨Z88,Z3895,Z88,Z88⟩,Z913,Z1840,Z2799⟩,⟨⟨Z387,Z3973,Z387,Z387⟩,Z1126,Z2138,(R u121 Z3142 121)⟩,⟨⟨Z568,Z4066,Z568,Z568⟩,(R Z1311 u30 30),Z2356,Z3385⟩,⟨⟨Z772,(R Z4154 u56 56),Z772,Z772⟩,Z1563,(R Z2592 u122 122),Z3654⟩⟩,⟨⟨⟨Z162,Z3914,Z162,Z162⟩,Z982,(R u101 Z1899 101),Z2857⟩,⟨⟨Z446,Z3992,Z446,Z446⟩,(R u71 Z1172 71),(R u107 Z2200 107),Z3211⟩,⟨⟨Z626,Z4086,Z626,Z626⟩,(R (R (R u91 Z1390 91) u92 92) u123 123),Z2385,Z3439⟩,⟨Z802,Z1606,Z2650,Z3710⟩⟩,⟨⟨⟨Z290,Z3935,Z290,Z290⟩,Z1023,(R u101 Z1938 101),(R u57 Z2924 57)⟩,⟨⟨Z472,Z4012,Z472,Z472⟩,Z1213,(R u107 Z2256 107),(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨Z694,(R Z4107 u100 100),Z694,Z694⟩,Z1487,(R Z2460 u64 64),Z3510⟩,⟨Z859,(R u37 (R u1 Z1678 1) 37),(R u37 Z2703 37),Z3778⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
