import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s1947873 : Store4 := (node (node (node (node (node (lf 155653) (lf 1513262256791060496) (lf 17248952545) (lf 155653)) (node (lf 1261056276323024916) (lf 121510733455517) (lf 3342667) (lf 1261056276323024916)) (node (lf 7046832137) (lf 15638257893) (lf 1966192) (lf 7046832137)) (node (lf 138001528610971) (lf 1007715) (lf 138001528610971) (lf 138001528610971))) (node (node (lf 139273) (lf 12544182333624451366932) (lf 3162383) (lf 139273)) (node (lf 121506572230805) (lf 17114603743) (lf 3391845) (lf 121506572230805)) (node (lf 97318390292645) (lf 68727060930661) (lf 138554572243056) (lf 97318390292645)) (node (lf 8523341871) (lf 2056315) (lf 8523341871) (lf 8523341871))) (node (node (lf 5436219409) (lf 1777753) (lf 3490077) (lf 5436219409)) (node (lf 14966595743) (lf 9445746396616225063072) (lf 3219847) (lf 14966595743)) (node (lf 8781505959783715651750) (lf 139104396091621) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1613893) (lf 16846119099) (lf 1613893) (lf 1613893))) (node (node (lf 5704491029) (lf 1810525) (lf 3350935) (lf 5704491029)) (node (lf 88521290514576) (lf 1062977070778040516) (lf 131951865233436) (lf 88521290514576)) (node (lf 1466515) (lf 140203907735783) (lf 1466515) (lf 1466515)) (node (lf 1679437) (lf 14093884496544902398014) (lf 1679437) (lf 1679437)))) (node (node (node (lf 1335443) (lf 132506252353681) (lf 3227907) (lf 1335443)) (node (lf 50031738724379) (lf 123709890928797) (lf 3227987) (lf 50031738724379)) (node (lf 32438747504683) (lf 7449976939) (lf 125358553464916) (lf 32438747504683)) (node (lf 9224227824150619963546) (lf 679987) (lf 9224227824150619963546) (lf 9224227824150619963546))) (node (node (lf 95117487743109) (lf 121510599237829) (lf 3326223) (lf 95117487743109)) (node (lf 8117414157133615939724) (lf 17114587295) (lf 3309933) (lf 8117414157133615939724)) (node (lf 130304007577765) (lf 68727060930605) (lf 130304007577765) (lf 130304007577765)) (node (lf 12819325087) (lf 8389615675) (lf 12819325087) (lf 12819325087))) (node (node (lf 11879587985) (lf 1843417) (lf 3457321) (lf 11879587985)) (node (lf 2214846493) (lf 15504023779) (lf 3441021) (lf 2214846493)) (node (lf 7583703085) (lf 139104396091565) (lf 7583703085) (lf 7583703085)) (node (lf 117111747289221) (lf 208915598884956) (lf 117111747289221) (lf 117111747289221))) (node (node (lf 5704425477) (lf 68725718605853) (lf 3473729) (lf 5704425477)) (node (lf 1335331) (lf 108203214782563847118798918) (lf 123156845821996) (lf 1335331)) (node (lf 2523186) (lf 1080995317913796782) (lf 2523186) (lf 2523186)) (node (lf 5436448781) (lf 140203773386943) (lf 5436448781) (lf 5436448781)))) (node (node (node (lf 4630618117) (lf 1745107) (lf 3449251) (lf 4630618117)) (node (lf 102814874558611) (lf 121510330736797) (lf 3539285) (lf 102814874558611)) (node (lf 102815948431523) (lf 16040943843) (lf 125359358771296) (lf 102815948431523)) (node (lf 139100906021037) (lf 2056371) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 148437157003280) (lf 972894631594852500) (lf 3277079) (lf 148437157003280)) (node (lf 4228128799) (lf 53332690051153) (lf 3408241) (lf 4228128799)) (node (lf 8707709976289488486540) (lf 110016382146554406048989228) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 17114325151) (lf 17114833147) (lf 17114325151) (lf 17114325151))) (node (node (lf 5570224147) (lf 6376087579) (lf 3391797) (lf 5570224147)) (node (lf 270365) (lf 15772442787) (lf 3383707) (lf 270365)) (node (lf 132503030849709) (lf 130307497500845) (lf 132503030849709) (lf 132503030849709)) (node (lf 125358554259588) (lf 1153060609606779068) (lf 125358554259588) (lf 125358554259588))) (node (node (lf 116558232961156) (lf 68725987057693) (lf 3227973) (lf 116558232961156)) (node (lf 15235113123) (lf 1071984270166999238) (lf 139649520484396) (lf 15235113123)) (node (lf 1466519) (lf 13577312605488242360368) (lf 1466519) (lf 1466519)) (node (lf 7315628109) (lf 1153061708313116862) (lf 7315628109) (lf 7315628109)))) (node (node (node (lf 13221798021) (lf 1728659) (lf 3178765) (lf 13221798021)) (node (lf 1286173) (lf 69825498701915) (lf 3342687) (lf 1286173)) (node (lf 1417261) (lf 68727060930667) (lf 126459138850916) (lf 1417261)) (node (lf 1564735) (lf 8523800679) (lf 1564735) (lf 1564735))) (node (node (lf 1187857) (lf 122060287918278) (lf 3195163) (lf 1187857)) (node (lf 4228112407) (lf 12986944728738332016672) (lf 3252619) (lf 4228112407)) (node (lf 3154468903) (lf 132507057873069) (lf 3154468903) (lf 3154468903)) (node (lf 21475344432) (lf 17114816747) (lf 21475344432) (lf 21475344432))) (node (node (lf 1220629) (lf 14832853147) (lf 3522869) (lf 1220629)) (node (lf 794657) (lf 1603338648727339076) (lf 116558702215196) (lf 794657)) (node (lf 417827) (lf 69826572574823) (lf 417827) (lf 417827)) (node (lf 1794253) (lf 69826975096895) (lf 1794253) (lf 1794253))) (node (node (lf 1302679) (lf 105181121531399715726917660) (lf 3195211) (lf 1302679)) (node (lf 1368103) (lf 62129454243941) (lf 1736788) (lf 1368103)) (node (lf 11585104751532957909034) (lf 1007735) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 13758931085) (lf 17249067249) (lf 13758931085) (lf 13758931085))))) (node (node (node (node (lf 141839281831940) (lf 1513271052884082704) (lf 1157564759124345056) (lf 141839281831940)) (node (lf 1261056275651919880) (lf 139103053766813) (lf 3178833) (lf 1261056275651919880)) (node (lf 162734700625958) (lf 16175145191) (lf 2064508) (lf 162734700625958)) (node (lf 7010609527555859234970) (lf 1007699) (lf 7010609527555859234970) (lf 7010609527555859234970))) (node (node (lf 9887797112474236461060) (lf 12544200349672429617172) (lf 3211535) (lf 9887797112474236461060)) (node (lf 103914654638229) (lf 15101321375) (lf 3424613) (lf 103914654638229)) (node (lf 103915460059301) (lf 62129722662989) (lf 139654083887216) (lf 103915460059301)) (node (lf 8523341855) (lf 8523849851) (lf 8523341855) (lf 8523341855))) (node (node (lf 82209907429036952849055752) (lf 6510288981) (lf 3309863) (lf 82209907429036952849055752)) (node (lf 12819095707) (lf 6913040483) (lf 3375485) (lf 12819095707)) (node (lf 1450033) (lf 132507057823949) (lf 1450033) (lf 1450033)) (node (lf 55531042086981) (lf 2072701) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 172037) (lf 53332555817045) (lf 3375425) (lf 172037)) (node (lf 123156108132508) (lf 1062977070778040484) (lf 138548935098396) (lf 123156108132508)) (node (lf 12550824099) (lf 140203773485287) (lf 12550824099) (lf 12550824099)) (node (lf 5436448837) (lf 14093884496544365527102) (lf 5436448837) (lf 5436448837)))) (node (node (node (lf 10872832132) (lf 6107603027) (lf 3252619) (lf 10872832132)) (node (lf 10404224882845128286226) (lf 139103322218701) (lf 3391829) (lf 10404224882845128286226)) (node (lf 32438613270563) (lf 7315742819) (lf 131955623329876) (lf 32438613270563)) (node (lf 9224218816401005428890) (lf 13651140118577370775602) (lf 9224218816401005428890) (lf 9224218816401005428890))) (node (node (lf 95118293082253) (lf 119311307415701) (lf 3457297) (lf 95118293082253)) (node (lf 8117414155484147122316) (lf 1144037465621479582) (lf 3342701) (lf 8117414155484147122316)) (node (lf 6936768500368374268044) (lf 68726792429645) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 17114325179) (lf 8523833403) (lf 17114325179) (lf 17114325179))) (node (node (lf 14027071633) (lf 15101272277) (lf 3522857) (lf 14027071633)) (node (lf 2214846493) (lf 15772459235) (lf 3473789) (lf 2214846493)) (node (lf 401425) (lf 132507057627309) (lf 401425) (lf 401425)) (node (lf 125908377182341) (lf 208915598770268) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 117108525670547) (lf 68725987057749) (lf 3522881) (lf 117108525670547)) (node (lf 11208532131) (lf 128108608643271) (lf 125355869110316) (lf 11208532131)) (node (lf 20669939732) (lf 1144046262788341934) (lf 20669939732) (lf 20669939732)) (node (lf 6241755205) (lf 1153061709118554334) (lf 6241755205) (lf 6241755205)))) (node (node (node (lf 11074084997) (lf 14698586323) (lf 3482023) (lf 11074084997)) (node (lf 120407060603027) (lf 139103053717661) (lf 3359067) (lf 120407060603027)) (node (lf 129204227498147) (lf 16040943787) (lf 126458870415456) (lf 129204227498147)) (node (lf 139100906021021) (lf 1859795) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 1302673) (lf 990909030104334484) (lf 3408153) (lf 1302673)) (node (lf 2080595991) (lf 106389051217826615441096736) (lf 3457393) (lf 2080595991)) (node (lf 8707709974640019669132) (lf 110016824881924623630434348) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1144019321196232862) (lf 16980599019) (lf 1144019321196232862) (lf 1144019321196232862))) (node (node (lf 3422773267) (lf 104576584825608357357961242) (lf 3424565) (lf 3422773267)) (node (lf 2214830097) (lf 1053968771944571042) (lf 3539327) (lf 2214830097)) (node (lf 132503030833297) (lf 139104127393965) (lf 132503030833297) (lf 132503030833297)) (node (lf 2670663) (lf 1139548160517701820) (lf 2670663) (lf 2670663))) (node (node (lf 1237015) (lf 68725718556749) (lf 3293509) (lf 1237015)) (node (lf 8338730055520019054755) (lf 1071984270166999206) (lf 1523770) (lf 8338730055520019054755)) (node (lf 1564839) (lf 13577312604388730732592) (lf 1564839) (lf 1564839)) (node (lf 14027432133) (lf 17249067261) (lf 14027432133) (lf 14027432133)))) (node (node (node (lf 7231862348606289805445) (lf 1744981) (lf 3195149) (lf 7231862348606289805445)) (node (lf 10478164982626875818004) (lf 1576312652513886238) (lf 3408225) (lf 10478164982626875818004)) (node (lf 1351139265060642858) (lf 68726792478821) (lf 131956697071716) (lf 1351139265060642858)) (node (lf 4228341807) (lf 205617131085926) (lf 4228341807) (lf 4228341807))) (node (node (lf 1140957193) (lf 122060287918230) (lf 3277083) (lf 1140957193)) (node (lf 6375858207) (lf 12986944727638820388896) (lf 3342711) (lf 6375858207)) (node (lf 12819243183) (lf 139104127639781) (lf 12819243183) (lf 12819243183)) (node (lf 21475344416) (lf 17114816731) (lf 21475344416) (lf 21475344416))) (node (node (lf 172051) (lf 16846151899) (lf 3359035) (lf 172051)) (node (lf 6509830161) (lf 1603340847750594628) (lf 123155772080156) (lf 6509830161)) (node (lf 417811) (lf 69826438324327) (lf 417811) (lf 417811)) (node (lf 1925325) (lf 69826438225983) (lf 1925325) (lf 1925325))) (node (node (lf 2214764553) (lf 123709890978005) (lf 3244363) (lf 2214764553)) (node (lf 6912598055) (lf 7047274597) (lf 1835104) (lf 6912598055)) (node (lf 11585104751532957909018) (lf 974947) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15906611405) (lf 17249067233) (lf 15906611405) (lf 15906611405))))) (node (node (node (node (lf 1204357) (lf 132506252353741) (lf 3187075) (lf 1204357)) (node (lf 1261056276323008520) (lf 123709890928845) (lf 3211601) (lf 1261056276323008520)) (node (lf 1333122667527847944) (lf 16175145189) (lf 2080894) (lf 1333122667527847944)) (node (lf 9224227824150620029098) (lf 1007667) (lf 9224227824150620029098) (lf 9224227824150620029098))) (node (node (lf 9887797121270329483268) (lf 121510330785989) (lf 3244303) (lf 9887797121270329483268)) (node (lf 103914386137229) (lf 140202833862815) (lf 3457381) (lf 103914386137229)) (node (lf 130303739125925) (lf 62129722662957) (lf 130303739125925) (lf 130303739125925)) (node (lf 11732696719070832476190) (lf 8389615723) (lf 11732696719070832476190) (lf 11732696719070832476190))) (node (node (lf 10805715085) (lf 15101272277) (lf 3408169) (lf 10805715085)) (node (lf 14966579355) (lf 7181475939) (lf 3391869) (lf 14966579355)) (node (lf 401455) (lf 132507057823917) (lf 401455) (lf 401455)) (node (lf 1459212463857246212) (lf 1711436586065690716) (lf 1459212463857246212) (lf 1459212463857246212))) (node (node (lf 696341) (lf 68725987057755) (lf 3408193) (lf 696341)) (node (lf 123156108132496) (lf 1062975421309026468) (lf 1409068) (lf 123156108132496)) (node (lf 12550824083) (lf 140203773485231) (lf 12550824083) (lf 12550824083)) (node (lf 6241787981) (lf 14093884494345342271550) (lf 6241787981) (lf 6241787981)))) (node (node (node (lf 872488965) (lf 5704933395) (lf 3285391) (lf 872488965)) (node (lf 10404368998033204142098) (lf 139103322218653) (lf 3424597) (lf 10404368998033204142098)) (node (lf 58827831877675) (lf 7315742763) (lf 138552693194836) (lf 58827831877675)) (node (lf 9224227823600260169882) (lf 2056419) (lf 9224227823600260169882) (lf 9224227823600260169882))) (node (node (lf 95118293049477) (lf 990910679573217476) (lf 3211543) (lf 95118293049477)) (node (lf 8117414157133615890572) (lf 1843297) (lf 3162479) (lf 8117414157133615890572)) (node (lf 8707709976289488486564) (lf 68726792429613) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 140200551866543) (lf 8255266875) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 7674638256168252833928) (lf 6376104027) (lf 3457325) (lf 7674638256168252833928)) (node (lf 270367) (lf 15369789603) (lf 3539325) (lf 270367)) (node (lf 925745) (lf 139104127590605) (lf 925745) (lf 925745)) (node (lf 125358554316997) (lf 1153060609606910172) (lf 125358554316997) (lf 125358554316997))) (node (node (lf 117108525670533) (lf 53332555767837) (lf 3547567) (lf 117108525670533)) (node (lf 11476967587) (lf 131407277777095) (lf 126455380754476) (lf 11476967587)) (node (lf 20669939732) (lf 1974385) (lf 20669939732) (lf 20669939732)) (node (lf 7315497029) (lf 1153061709118554302) (lf 7315497029) (lf 7315497029)))) (node (node (node (lf 13221601413) (lf 14295916691) (lf 3514795) (lf 13221601413)) (node (lf 120409073885339) (lf 139103053652125) (lf 3277149) (lf 120409073885339)) (node (lf 129205167038635) (lf 9224444023324234498218) (lf 131956428636256) (lf 129205167038635)) (node (lf 139100905906333) (lf 1728691) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 1433745) (lf 990910679573102740) (lf 3424537) (lf 1433745)) (node (lf 4228112411) (lf 12986944728738600517664) (lf 3482023) (lf 4228112411)) (node (lf 8707709976289488437388) (lf 132507057873125) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 4228259873) (lf 16980599003) (lf 4228259873) (lf 4228259873))) (node (node (lf 10134659219) (lf 14967087323) (lf 3473717) (lf 10134659219)) (node (lf 6509830173) (lf 1876069) (lf 94568469331996) (lf 6509830173)) (node (lf 1466419) (lf 8855504637150434525356) (lf 1466419) (lf 1466419)) (node (lf 1884359) (lf 1153060608667254972) (lf 1884359) (lf 1884359))) (node (node (lf 152834129715218) (lf 68725718556701) (lf 3162439) (lf 152834129715218)) (node (lf 125905692565667) (lf 1071984270166769830) (lf 116560715481146) (lf 125905692565667)) (node (lf 1564823) (lf 132507192107241) (lf 1564823) (lf 1564823)) (node (lf 14832738501) (lf 141304359002353) (lf 14832738501) (lf 14832738501)))) (node (node (node (lf 1140924421) (lf 51132995510293) (lf 3244301) (lf 1140924421)) (node (lf 10478164982626875768844) (lf 15101321435) (lf 3490145) (lf 10478164982626875768844)) (node (lf 1351139264859291660) (lf 59930565189677) (lf 139653278580836) (lf 1351139264859291660)) (node (lf 4228341791) (lf 1908953) (lf 4228341791) (lf 4228341791))) (node (node (lf 3288473609) (lf 118761350283414) (lf 3326235) (lf 3288473609)) (node (lf 10805829787) (lf 9445746397716005191888) (lf 3449251) (lf 10805829787)) (node (lf 12819226795) (lf 130307900350637) (lf 12819226795) (lf 12819226795)) (node (lf 175926021586976) (lf 17114816699) (lf 175926021586976) (lf 175926021586976))) (node (node (lf 5704425491) (lf 14967070875) (lf 3244351) (lf 5704425491)) (node (lf 123705863954589) (lf 1603340847951945796) (lf 125354795368476) (lf 123705863954589)) (node (lf 1532083) (lf 13503584177088541573166) (lf 1532083) (lf 1532083)) (node (lf 1925339) (lf 14093884496544902529118) (lf 1925339) (lf 1925339))) (node (node (lf 5972959241) (lf 139103322218715) (lf 3260747) (lf 5972959241)) (node (lf 1324114368627269666) (lf 7584161895) (lf 1867876) (lf 1324114368627269666)) (node (lf 11585104749883086422042) (lf 974931) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832738445) (lf 17249050865) (lf 14832738445) (lf 14832738445))))) (node (node (node (node (lf 1335429) (lf 132505178579089) (lf 3195139) (lf 1335429)) (node (lf 32437673631771) (lf 139103322218709) (lf 3244369) (lf 32437673631771)) (node (lf 162734700625928) (lf 1925227) (lf 123159530176596) (lf 162734700625928)) (node (lf 9224227824150620029082) (lf 811059) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 9887797121271134789636) (lf 117112149942421) (lf 3260687) (lf 9887797121271134789636)) (node (lf 8117414157133615939732) (lf 17114587355) (lf 3359079) (lf 8117414157133615939732)) (node (lf 130303739125901) (lf 68727060930637) (lf 130303739125901) (lf 130303739125901)) (node (lf 12819325103) (lf 8389615707) (lf 12819325103) (lf 12819325103))) (node (node (lf 10805715081) (lf 1777877) (lf 3424553) (lf 10805715081)) (node (lf 1318945) (lf 6778806307) (lf 3416479) (lf 1318945)) (node (lf 401453) (lf 139104396091597) (lf 401453) (lf 401453)) (node (lf 125908377247941) (lf 208915598884972) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 1946329093) (lf 68725718605909) (lf 3440961) (lf 1946329093)) (node (lf 123156108116112) (lf 1892455) (lf 116559775957036) (lf 123156108116112)) (node (lf 20669939732) (lf 1144046262788374758) (lf 20669939732) (lf 20669939732)) (node (lf 7315529805) (lf 141304358887615) (lf 7315529805) (lf 7315529805)))) (node (node (node (lf 4630585349) (lf 1522266157712302098) (lf 3350935) (lf 4630585349)) (node (lf 102815008792731) (lf 139103053717709) (lf 3490133) (lf 102815008792731)) (node (lf 102816082665643) (lf 16040960235) (lf 139652204838996) (lf 102816082665643)) (node (lf 103916399599773) (lf 2056403) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 112711552966797) (lf 990910679573217428) (lf 3227927) (lf 112711552966797)) (node (lf 1302559) (lf 53332690051161) (lf 3285391) (lf 1302559)) (node (lf 8707655931444491223180) (lf 59930162339885) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 17114325167) (lf 8255135803) (lf 17114325167) (lf 17114325167))) (node (node (lf 1812127763) (lf 6241869851) (lf 3375413) (lf 1812127763)) (node (lf 6509830175) (lf 15504007331) (lf 3359103) (lf 6509830175)) (node (lf 7583703057) (lf 139104127590573) (lf 7583703057) (lf 7583703057)) (node (lf 125358017388676) (lf 1153060609606910140) (lf 125358017388676) (lf 125358017388676))) (node (node (lf 85771907383428) (lf 68725987057741) (lf 3178821) (lf 85771907383428)) (node (lf 15235063971) (lf 128108608413863) (lf 131952938975276) (lf 15235063971)) (node (lf 2523156) (lf 13577312605488510992432) (lf 2523156) (lf 2523156)) (node (lf 5167947789) (lf 1153061709118423230) (lf 5167947789) (lf 5167947789)))) (node (node (node (lf 13221666949) (lf 1794259) (lf 3547567) (lf 13221666949)) (node (lf 981871590655615122) (lf 1826911) (lf 3318163) (lf 981871590655615122)) (node (lf 1053944579064422562) (lf 1941613) (lf 138553498501216) (lf 1053944579064422562)) (node (lf 103916332482716) (lf 137454121795762) (lf 103916332482716) (lf 103916332482716))) (node (node (lf 11678236816) (lf 14967054535) (lf 3490073) (lf 11678236816)) (node (lf 6375596059) (lf 12986944728738600452128) (lf 3359091) (lf 6375596059)) (node (lf 4228259887) (lf 139104396091627) (lf 4228259887) (lf 4228259887)) (node (lf 175926021586976) (lf 16980598971) (lf 175926021586976) (lf 175926021586976))) (node (node (lf 7748434236364146507923) (lf 16846135515) (lf 3506485) (lf 7748434236364146507923)) (node (lf 270353) (lf 1603340847951945826) (lf 1277980) (lf 270353)) (node (lf 483379) (lf 1957999) (lf 483379) (lf 483379)) (node (lf 181426532859980) (lf 2089087) (lf 181426532859980) (lf 181426532859980))) (node (node (lf 1237139) (lf 105180088500219139439820828) (lf 3162443) (lf 1237139)) (node (lf 125355399856260) (lf 1908841) (lf 123157785346106) (lf 125355399856260)) (node (lf 104465551376534) (lf 9445818464107209818288) (lf 104465551376534) (lf 104465551376534)) (node (lf 15906480325) (lf 141304359002337) (lf 15906480325) (lf 15906480325)))) (node (node (node (lf 73733) (lf 12544200349672429731860) (lf 3326221) (lf 73733)) (node (lf 121506840682651) (lf 140202833862875) (lf 3514795) (lf 121506840682651)) (node (lf 1351139265060642828) (lf 68726792478765) (lf 131956831289446) (lf 1351139265060642828)) (node (lf 8523341883) (lf 17181769944) (lf 8523341883) (lf 8523341883))) (node (node (lf 5435957257) (lf 122060287819926) (lf 3440925) (lf 5435957257)) (node (lf 12819112095) (lf 9445746397716005191840) (lf 3187075) (lf 12819112095)) (node (lf 12819226791) (lf 139104127639725) (lf 12819226791) (lf 12819226791)) (node (lf 21475229728) (lf 16846250171) (lf 21475229728) (lf 21475229728))) (node (node (lf 237589) (lf 9224371956933029675162) (lf 3277119) (lf 237589)) (node (lf 123705863938193) (lf 130307766132933) (lf 126454307012636) (lf 123705863938193)) (node (lf 1466531) (lf 140203907735787) (lf 1466531) (lf 1466531)) (node (lf 15705260236) (lf 14093884496544902529086) (lf 15705260236) (lf 15705260236))) (node (node (lf 1261025489326342152) (lf 139103053766869) (lf 3293515) (lf 1261025489326342152)) (node (lf 15503515811) (lf 7584161893) (lf 1884262) (lf 15503515811)) (node (lf 105015911211163) (lf 974899) (lf 105015911211163) (lf 105015911211163)) (node (lf 8707854109071898083468) (lf 17249050849) (lf 8707854109071898083468) (lf 8707854109071898083468))))))
set_option maxRecDepth 65536 in
private def p1947873 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37606f80dd006d 0x37e0c7817f0261 0xf1a0bfc4c708a1 0x104422945258752) (w 0x149e14383cc8823 0x75c20484b908f5 0x131c24545298006 0x14ae14781de8917)) (q (w 0x1292235c41708d5 0x14be22a852d896a 0x1026001840b0811 0xc420384c10845) (w 0x134425340038006 0x102e26384c4880f 0x13161e484a788ca 0x45a298c4a70375))) (q (q (w 0x3b609a813101da 0x123a299c15702d5 0x1044264448f882a 0xc141a282e28a6b) (w 0x14de0158036868b 0x103e018840f0851 0xe2a214c02b0269 0x123c22b438b896e)) (q (w 0x11442638432896f 0x14e6108823888a3 0x118a20bc41708b1 0xa4c1e9445989a2) (w 0x14f606881be8a77 0x133a29fc3b7072d 0x1164267454189a2 0x12c2267c3df08b3)))) (q (q (q (w 0x84411e45438816 0x127624f849c8a8b 0x8ba2a3c4a7037d 0x91c1174549850e) (w 0x153614983d08a97 0xe7a2a4c24b0a91 0xa24117454f860a 0x108c26084788aa3)) (q (w 0x25a2a9c03103ae 0xc041cf40c5818a 0x133e26781b88aab 0x15a251c4bd0945) (w 0x5fc2324057842a 0x6dc2acc1670aaf 0x10e626084388ab7 0xd241e7442d885a))) (q (q (w 0x128626384a08abb 0x1152226c4b50899 0x2fc01b44c78826 0x14bc16c455f8276) (w 0x158e25a84ca8ac3 0xf322b2c3a90791 0x7d41e645678762 0x304070456983ee)) (q (w 0x5ba070c2bd0582 0x15b60df856b8aae 0x6fa2b7c2c905c1 0x4f401b45718aae) (w 0x15d61f9839e8ae7 0xf422bbc4b70441 0x2fc2b945798326 0x2f42b9c1870316))))) (q (q (q (q (w 0xa4c108822e8af7 0x15fe088818a8afb 0xfdc2c0c2a107dd 0x16161f983d08b07) (w 0x61220ac4150881 0x11e40eb41a7834e 0x11e618b811e8883 0x61a0d3c10f034d)) (q (w 0x69c01b808f0352 0x161e1c283c8834f 0x5a2246c4bd0919 0xe1416c85898a5e) (w 0xde41f1458b8702 0xcc07343e387ca 0x12f426440e381c6 0xf961d183c681cf))) (q (q (w 0x5a22c6c2c305ad 0x11dc0eb458f82ae 0xe341f64477880a 0xcd416582e0871b) (w 0xa7410b8238866b 0x16460e381de853b 0xe3c11683b3076a 0x165602480368b27)) (q (w 0x69421384af08bd 0x120c100445f8062 0x10160188421080a 0xf1a2cbc06502dd) (w 0x133a2ccc0d90a8e 0xf1a267c38506fe 0x10da2cdc2d70702 0xbc09a4437893e)))) (q (q (q (w 0x75c206847c826b 0xf5223ec495081b 0x194110449f86a6 0x167e124839e8b3b) (w 0x168612180d90101 0x6ca2d1c3b10a09 0x11ec0eb41b3806a 0x111e25e844688f7)) (q (w 0x4ca209c4130891 0x7cc11645a5805e 0xe7a2d3c38f0582 0x114404245a9848e) (w 0x108c018416782ce 0x3640a681be8847 0x10d625e843488a3 0x1122252c5630949))) (q (q (w 0xe2410f4449898e 0xe0c10f44bd82da 0x158e135821e898f 0x59a2d5c4a505ad) (w 0x75a2d6c24300ca 0x9c41e444818902 0x12de25b821e8b5f 0xd8417845b182d6)) (q (w 0x11c625c847085e3 0xf221f0c3a307c1 0xda073c45301ce 0xf7a229c1af0362) (w 0xe8c07345b386ae 0x95c12c818681cf 0x6241c8818284b3 0xd841c682f08307)))))) (q (q (q (q (q (w 0xbc625784268313 0xfb21c6c3a30791 0xfb21c8c3bf061e 0x4540c2442786be) (w 0x16d60ae84af877e 0x574257c18f095d 0x7ec0fe81308b6f 0x95c12a83ee83fb)) (q (w 0x16e626483c884af 0x6122ddc3bf0309 0x2340be45bd8222 0x54c0a8803682fb) (w 0x54e268838a82a3 0x116a1c5c0490abd 0x44c096445b89a2 0xbc61788030825b))) (q (q (w 0x169a2afc2a1057d 0x5740d345a7850a 0x10962128030834f 0x10a018c4210061) (w 0x11fc0eb40438856 0x83e244820e83af 0xe6a129c49304a5 0x1344129439b8976)) (q (w 0x108625a84b284a7 0x112a021c4b50085 0x12fc23a442b88da 0x11b625f84ac8897) (w 0x106a018c4bf0061 0x1304220441b8982 0x10be25c842e8883 0x11ca107c4b9041d)))) (q (q (q (w 0x125c0eb4473892e 0x107e230841e83af 0x69a21ec4610879 0xce40ef41a7831e) (w 0x77a23ac13108c3 0xe54119447f822a 0x124e0b1818a8913 0x5740d583bd0309)) (q (w 0x23c0d48182892f 0x5640ad84088353 0x49c092801a895b 0x5940b1800a8037) (w 0xb2e1658396824f 0x77a259c3c104bd 0x10a225ac1110b76 0x35404d4429831e))) (q (q (w 0xc0c1cf44b984e2 0xb5a25fc3fd0977 0xd4c0ef44c1862e 0x16ee0a381b889a3) (w 0x5a22dfc06502d5 0x170e23285c182fe 0x13bc2e2c34703bd 0x145425f85128b8f)) (q (w 0xe641ac83de8a27 0x11940bf858e8b93 0x67c0a681b90b97 0x6e422c85c88b9b) (w 0x173e1d5819f08b3 0xb8e164830105c5 0x90c030826d043d 0x1e415582388ba3))))) (q (q (q (q (w 0xaae06884da80f3 0xbec16b45d381b2 0x68c21245d58586 0x3642b645d78342) (w 0x8f22ecc065029a 0x155c0dd407980f2 0x17762b885328bb7 0x6e22efc24909f5)) (q (w 0xc1428045e18aae 0x14cc0cf85da8bc7 0x17962c084fa8bb7 0x1ce07c807302ed) (w 0x8c08684770831 0x177207cc11f0236 0x141a23bc05f01a2 0x98c10f45e78492))) (q (q (w 0xb1416b45e98416 0xd641cc83dc858b 0x14cc0cf85e08bd7 0x1942ed45e1829a) (w 0x103424a82788bdb 0x87c0f58220881b 0x88600f810683d7 0x10322f7c19f0b75)) (q (w 0x3540dd440d83d6 0x8406b80848be3 0x17d60ab85be8be7 0x77a2e2c5c50a35) (w 0xf322e2c5c5069a 0x5340dc43418682 0x6ea2fcc19f0bef 0x1cc08245fb81b2)))) (q (q (q (w 0x4160e1833280e7 0xf12163c2c705ad 0x9da199c273064e 0x35c0df427788fa) (w 0x75c25443c58296 0x3fc17941d78662 0x6840dc42f3859e 0x68c0dd4331828a)) (q (w 0x11f61988553019a 0x5f61c4820d02f9 0xe261af83b907d5 0x166223ec3c508f9) (w 0x90c2b144a9828e 0x21c064809a8ac7 0x14f60a6853c8193 0x157e1fd82490abd))) (q (q (w 0xc34046843d0901 0xb5a21ec17902f6 0x14d40b44481865a 0x17fe19083c70bfb) (w 0x132e29684cb078d 0xdba240c481065a 0xfb22a1c3e50a86 0x151c1e5460186ca)) (q (w 0x57c0b0800a8a8f 0xb1618e82c48c07 0x8bc18ec017039d 0x106c2114605845a) (w 0x26c04e80b5004a 0x15de2bb816c8c0f 0x10041cf830303a9 0x59404881868c13))))))) (q (q (q (q (q (q (w 0x16f60b185bc8c17 0x18c0b3800f0aed 0x15de123853882cf 0x16b2253c4a7078d) (w 0x33c0dd45ad81b2 0x18362d18340819f 0xd5c307c3f307d9 0x184e0a9844e8c23)) (q (w 0x4ba30ac3ff0b3d 0x124004811701ee 0x3840378197006a 0x105c2cb41178146) (w 0x18660bf85be8c2f 0x6f230dc5570b7d 0x17c0b741bd81b2 0x5cc11b82f48c3b))) (q (q (w 0x187e1b083ed07d6 0x8a310c2110459 0x17ea011c0310832 0x15042d944198ab2) (w 0x11941c285c08b67 0xc64133847c8b83 0x11f61f283c90666 0xf1a311c54107c1)) (q (w 0x154a312c319074a 0x132a313c1a10346 0x12da265c2dd0b16 0x161c1e485bf0706) (w 0x123425e44b780ca 0x12dc26684c9082e 0xc842c6448d80ca 0x162e02d816a896f)))) (q (q (q (w 0x5a42c6c0630959 0x984117462982de 0x36c0df462b80b2 0x99423d462d8296) (w 0x18be1e483c703e2 0x994318c3a70791 0x18d613385528c67 0xf2231bc4010b3d)) (q (w 0x1102315c16b0c56 0xf9231cc26504de 0x3640df44a5894a 0xe9418f83c68c77) (w 0x152e108854a8c7b 0x18fe14a834707a5 0x1092320c2a10471 0xaec15a80410176))) (q (q (w 0x15840b74041826e 0x8bc11680590382 0x9a613486308177 0xaee1d2831b078d) (w 0x3ca2b0c15b0b15 0x165209ec13d027e 0xa1c302413f817a 0x16c22c5c211048a)) (q (w 0x16ba1a0c34104c2 0x2407b45958746 0xbe416b40f7800a 0xc4c0c642f98586) (w 0xc4618883968627 0x8c411781f5039d 0xa4414081de8b5f 0xef40d583ec8c63))))) (q (q (q (q (w 0x191615d862e8c87 0x191e0c780910155 0x1e40ec82550c09 0xc9417c41d98aee) (w 0x5c02a800a85f3 0x1e2302c22d045e 0x27c04b464984aa 0x4940c3804d03fe)) (q (w 0x6400981230242 0x132a009c029000a 0x9ac24640298642 0xa140ef404d8486) (w 0x4540c5409f84f6 0x48e22481688243 0x4b2092c3fd0ab9 0xcfc268412d81ea))) (q (q (w 0x1126019857a8317 0x4b2246c18b0b8d 0x58c25a412d867a 0x12de17e84b6896b) (w 0x5f21c9c3930c09 0x8442a4417d8706 0x5f6105817c8997 0x13462d1827f0799)) (q (w 0x1182259c0950965 0x18c411744618696 0x5a42c686448a93 0x15ee0bf840b02de) (w 0xf2419582650aa5 0x16361d182bb07ca 0x4d4009c2070025 0x44423f800b0696)))) (q (q (q (w 0x69c3058185012a 0xef4057818f030e 0x13d422f815509b2 0x5bc2c7816900be) (w 0x2a0aac50f0332 0x10a4088847f0026 0x69c3058185012a 0x5741de818f030e)) (q (w 0x154c057819d09ea 0xcac138826509b2 0xaec1e383c9062e 0x139c0aa84110992) (w 0x5140a681470a16 0x119431d83c50286 0x55628781990af6 0xdc08a801303bd))) (q (q (w 0x17c04d4013821e 0x4c005420784e2 0x4d2009c11101ee 0x2540ef80130696) (w 0x63c2db8185030e 0x2d40ae820709b2 0xf2a009c199015e 0x154c19580af84de)) (q (w 0x51c28584e70026 0xf140a18145029a 0x105423384c90c76 0x5a427a84570822) (w 0xe841d483a5074e 0x4e16a80d9070a 0x163426684170c51 0x6840d183c5084a)))))) (q (q (q (q (q (w 0x4c2bd815508ca 0x18c03a807e8027 0x118a07bc001003e 0x1d209ac5fb0c46) (w 0xf3a0aac2f10862 0x2540c34207866e 0xefc24943a58782 0x10a624584bc8797)) (q (w 0x87a213c3b9084d 0x49c2bf421f80ca 0x49e0c780950782 0x5aa033c0670959) (w 0x10c60bf840b0b0e 0x122e28e83f90a35 0xf42249c3fb09e1 0xec40fdc3cf03f6))) (q (q (w 0x3442b644bd87e6 0xa427e44f180be 0xbfc27e40298a02 0x140c01484f58a02) (w 0x7dc0e3813102a2 0xbc047822d0382 0x12d40c183b70522 0x1c093818f0b7a)) (q (w 0x6041cb40298222 0x4c4077838b0152 0x7dc0fa81f90b4a 0x63c0b18007039e) (w 0xf2c0ef40a98222 0x2a411682910142 0x1c093818f0b5e 0x77a050c0290222)))) (q (q (q (w 0x8b41728291067a 0x14da054c2cd01ea 0xcf41e581330186 0x4f405481c703be) (w 0xa405080f5059a 0x1c093818f02c6 0xbfc28f40a18222 0xbf428d40a985f6)) (q (w 0x77a054c0a90a32 0xd2c23a40c386a2 0xcfc0ef413d8262 0x77c1df81a68303) (w 0x1c093802f0056 0x30e19e80c28057 0x28610882470141 0x12dc28e83a30b91))) (q (q (w 0x118c23285410942 0x30c09941c78bee 0xedc2a642e581ea 0xd462608130867b) (w 0x148c1d184c50371 0x1284205859a8717 0x11d617f85f708ca 0xdbc14c83230a51)) (q (w 0x10841f185610442 0x11a42a0817f088e 0x6f4231846508ce 0x13f428284fb05fe) (w 0xc541ab83cf07ce 0xa3414a81df060e 0x1c09382e501d2 0x6140cc814301de))))) (q (q (q (q (w 0x4c41db813302c6 0xf4c0c781110056 0x140c280818f076e 0x3be24b836a81d3) (w 0x49c074818b0a05 0x16cc22740e9800e 0x62e0d481508267 0x63c07484610262)) (q (w 0xac0888007024e 0x4440c7818a81d3 0xe1c25182d68317 0xe841e385ff0992) (w 0xc8423a81990b7a 0x4c40c5850105fe 0x63c088802b01d2 0xe1c25183508317))) (q (q (w 0xe841e385ff0992 0x44423a81990b7a 0xc5c0c781bd85fe 0x44409884fd0a02) (w 0x6f42844323831e 0xb9409e832286a3 0x3a400381270056 0x13f209ec111031e)) (q (w 0x49c01582e50316 0x3fc0798129000e 0x44409e8163059e 0x13242cd40f3831e) (w 0x3fe22a84110a5a 0x4a60e384750a31 0x66417280f3092e 0x63c0158111096a)))) (q (q (q (w 0x3a40038127062e 0x148c26483e4827b 0x147c2ea84970946 0xb9428d831701e6) (w 0x63c015811101d2 0x49c0ef8339027a 0x3cc077413d800e 0x4c418a81510276)) (q (w 0xf2c1df808f027a 0xac0ef84b505a2 0x63c00381270222 0x4a41908518811f) (w 0x12942ea40ef838e 0x146c28f85230277 0x1a425641298252 0x11940bf816902de))) (q (q (w 0xc6c133847b0372 0x3bc28d850b0716 0x4a418b81310286 0x1c09382e5031e) (w 0x23c0f080e90142 0x63c0158111092e 0x5441a5813080d3 0x1c004807081df)) (q (w 0x142c02685148253 0xc5c0de8510827b 0xd420c5c1110262 0x5342a3818b04d6) (w 0x4440988317027a 0x4a405680c701ba 0x4ac0fe80eb0282 0x284003812705ca)))))))) (q (q (q (q (q (q (q (w 0x76c24b836701d2 0x6a407780690332 0x63c088802b011e 0x3ae032850881bb) (w 0xc8416c821d0a15 0xf1c1e4838701d6 0x5fc250840b02d2 0x3ae2b681bf08ca)) (q (w 0x1c407580c70159 0x50c05480070012 0x5bc03d810680e3 0xf2426684170856) (w 0x284038826101d6 0x1c09382e50152 0x1a40cc85bd0742 0x6a407780dd0286))) (q (q (w 0x63c088802b011e 0x2e4040400781d2 0x1e07980068057 0x163a034c5890ba9) (w 0x46a038c5d50a5e 0x51c31d407b828e 0xa340c983d4811f 0x19e033816e8153)) (q (w 0x6fa057c327015d 0x6ea05cc0db029e 0x91c2be40dd833e 0xae4241820281d3) (w 0x17ec0d183d90062 0x115c208849d08ce 0x51406c837f02d2 0xae2075c14b029a)))) (q (q (q (w 0xf64077c2b503ca 0x104424e84670bf6 0x3641bf816908ae 0x152c27c40eb81d6) (w 0xde41bf85fe81e7 0xdfc2e181be8223 0x49e1fe84e08237 0x3ae06c80eb0235)) (q (w 0xa4094c06b0015 0x13e411384e509ae 0xb8c170801901e6 0x66418b826104e2) (w 0x17ec1f2838d09e6 0x51c23384c901ba 0xb240b4811b0822 0x90406c837f0602))) (q (q (w 0xe6427f80eb0486 0xdfc2fe83c88033 0xdfc0b4402986f2 0x1ac036800a81e7) (w 0x13f415d85528257 0xf1419885fb0346 0x3cc20884670992 0x64014826f04ca)) (q (w 0x13f427a80ba8033 0x5741db83970592 0x140c2ed84bf09e6 0x844117805909fe) (w 0x90400c80d906f6 0x92014c39901d6 0x1214217841b01ee 0xadc0f48203090e))))) (q (q (q (q (w 0x10dc20a849d013a 0x115c0a3814d0296 0x68c06c816d0236 0xdfc02f841907b2) (w 0x135c149850281e7 0x64014826101e6 0x66075824309f2 0x156429e402989f6)) (q (w 0x41a075c37f00be 0x1402079c37f0246 0x135a07bc4ff097e 0xa341cc80f701d6) (w 0x16c2014c0290a06 0x924123850700ca 0x98400c837d06fe 0x382014c0290482))) (q (q (w 0x7cc1db806b0366 0x73c0bb83970996 0x155417782eb03a2 0x141ff82a30b3e) (w 0x1dc11e823b02c2 0x1ac26d40058432 0x144c283854b01d6 0x641cc83d7000a)) (q (w 0xedc2f084f6800b 0x2c0af82cf072e 0x8442a58059002e 0x3861cc85130a0e) (w 0x169c03780a307a9 0x162c00b81f70ad2 0xffc2aa84f90996 0x1600c800501c2)))) (q (q (q (w 0xedc06385ed09e5 0x7340f985690582 0x13ec10d83ff0aaa 0x16fa002c019000a) (w 0x141c2ce8491082e 0x141208249048e 0x641be837f0382 0xc5c05484f2800b)) (q (w 0x14b423382d70bf2 0x5b426b84550822 0x3dc27c806501d6 0xffc1cc837b06fe) (w 0x167c2aa82f709fa 0x642ef862107fe 0x13fc00c84fb000a 0x1628180290732))) (q (q (w 0x140420083030b3d 0x1400c811109f6 0x119c264847c8053 0xde41bf85bf0822) (w 0x284272406f800a 0x17e41f284f30652 0x2c20884670992 0x164035806d02d6)) (q (w 0x1bc27c82890a96 0x100428080eb09ae 0xdfc12484fd0aaa 0x6401484fb000a) (w 0x18da002c39909fe 0x9842dc4019860a 0x84405d40298822 0x10b403a406f86f6)))))) (q (q (q (q (q (w 0xb5a054c04f011a 0x3861bd832505fe 0x13ec22b848f0ac5 0xdfc032816d0a06) (w 0x85c25940f786fa 0x1be123806e8247 0x13ea073c0e702d1 0x15c42df41318486)) (q (w 0x8bc2b4831c8283 0x5c117414f845a 0x64c19e4017845a 0x5ae03285a082c3) (w 0x77a0b6c5b503bd 0x72411a417784b2 0x53408d418b80da 0x14120d4c0d90237))) (q (q (w 0xd4c0e741b3800a 0xa4c1e98017045a 0x53428041bd832a 0x3642088467037e) (w 0x6cc1fc837f02d2 0x71e0d983fb09f6 0x1484286814d0281 0x50408d813c8283)) (q (w 0xf3208dc37f01b2 0x6542a6413d85be 0xa4c15541418762 0xdbc18b83cd0a4e) (w 0x6e40cc860f06ae 0x16a417b814d037e 0x119c22a84210762 0xa242af41cd8822)))) (q (q (q (w 0x6fc27180c703a3 0x73428b814d01d6 0x119c0d481c70366 0x92c27d41cd8822) (w 0xdbc0cc861083cb 0x5a20f4c3b10372 0x2720e6c37f039a 0x17c13086070022)) (q (w 0xc5c0f684e1079a 0x13bc16b82d90282 0x461d8837b0a36 0xdd41e684d10a55) (w 0x5061cf83b106be 0x5040a383c50021 0x66409b860f0bc6 0x14b423381bf0376))) (q (q (w 0x115c22a8411082a 0x6cc1d880d9039a 0x71c002839f05ee 0x46123837f02d2) (w 0x6241b0817305e9 0x149c16f8620826f 0x5ce1828515050e 0x145428d84c10a4d)) (q (w 0x5d42a2418986f6 0x12fc0a081d50c1e 0xbdc22a852d0312 0x5a41d8839f02e6) (w 0x6cc0e3800506fe 0x7342818011048e 0x50617d84fe8023 0xdfc0bf840b0c55))))) (q (q (q (q (w 0x6a427d417386f2 0x75410882390542 0x6260e381b30aaa 0x18ec06381d10a21) (w 0x53407584dd037e 0x8440b984650222 0x91c0c480110366 0x3ae0e3839f0bc6)) (q (w 0xdfc0b4802900dd 0xbdc00884fd06f2 0x91c0e380eb073e 0xa6143814e8023) (w 0x87c26b807d0139 0xf341e78261032a 0x70c18b84e5004a 0x7c16c82d701c2))) (q (q (w 0x1054247852d0042 0xec422b845501e6 0x13f428180650b7e 0xdf41bd837f09f2) (w 0x107c1cd401f829a 0x162808005003e 0x140400285ff09f9 0xdfc17383010606)) (q (w 0x440e381b306f2 0x6642c0401f85ee 0x90c03e84fb036e 0xf3418b81e8804b) (w 0xdf401285b104c2 0xec4032814d038e 0x119c22a84210366 0x4427c85bf0822)))) (q (q (q (w 0x5d411f402586fe 0x1be27d82a10b02 0x140c1d880250b5a 0x440d9837f09f2) (w 0x71c0ea839f05ee 0xe7c1828501004b 0xab408d407d838e 0x7c012409d86da)) (q (w 0x13e2012c1c7073e 0x2242a940e18022 0x324183814b028a 0xda4068855b0136) (w 0x6ac0d784e109e6 0x160414683eb0332 0x87c12185150542 0xc5c0e1856704c2))) (q (q (w 0x146c03483b105b2 0xdf41bd851f0a42 0x115c247841500ca 0xdfc2df84550a5a) (w 0xa9c16b85c48113 0xc5c1ba833707d6 0xec417b837b0ace 0x87c121806e8193)) (q (w 0x7541d880c904c2 0x123c29680890a06 0x3842df845708aa 0xdf41bf807d004a) (w 0xe7c00f82f70366 0x5d42c04025838e 0xa8411c823f071e 0x13ea03ec50700df))))))) (q (q (q (q (q (q (w 0xf2406382610abe 0x104423384c9037e 0x53404e807d0b7e 0x7541e1837906fe) (w 0x6ea044c3050a02 0x104406c801308ce 0x14240ea816900fa 0x1bc07b407d86fe)) (q (w 0xf0c044807d03aa 0x440d9801f004a 0x13ea00fc1c7073e 0x1044233814d0c76) (w 0x96124837f0b7e 0x140c28083b10681 0x179a03ec37d06fe 0x7c00880250352))) (q (q (w 0x71c03e81b2804b 0x1f607080650482 0x1f4044c26b0bbd 0xdfc07080650b62) (w 0x7c012824106fa 0xdb417f8004804b 0x4428481c70366 0x187c285407d804a)) (q (w 0x6cc28683b100fa 0xb9c00f839d038e 0x4c0dd407d8022 0x1f4124850701b2) (w 0x14240b4841108ce 0x9400f801106fe 0xdb427a800480fb 0x9400881c70366)))) (q (q (q (w 0x13cc08080f8800b 0x6540c982d709de 0xec42b383d1062e 0xdec28d852109c2) (w 0x8dc1d883ea8023 0x4409b836101ee 0x16b42e885e902ce 0x11342d8826101b2)) (q (w 0x123c0f584550a5a 0x10dc12085f306fa 0x1941bf85bf08ae 0xe740e381b30bbe) (w 0x1f400f8005004a 0x22400f824905ce 0xdf4032837f0b62 0x1603e801f0482))) (q (q (w 0x13f403483170acd 0x71c0d984ff01ee 0xdfc03285b104c2 0x9241be80e10482) (w 0x160028025003e 0x46281855d09c9 0xe5a00fc2490c81 0x5a2012c3bd02ba)) (q (w 0xa440c5407d81fe 0xa3c1a685668113 0x9142c88620813b 0x3860c981868193) (w 0xfaa054c0b30151 0xfba075c3b107ee 0x8440de40f3854e 0x3e6165859081ef))))) (q (q (q (q (w 0x9241fd81d500dd 0x3fe1d8860e80df 0xf3a080c18109d1 0xeec07941118322) (w 0x163c2ab85ee81e7 0x4de0a3856c8237 0x1204196838700f9 0x19e033816880fb)) (q (w 0x1102067c1a3019d 0x3be15a80ef04c6 0x32e06580d30849 0x6fa069c14b0bad) (w 0xa540ef4167828e 0x6060bf842882e7 0xf52088c3b70221 0xd241d983b502e6))) (q (q (w 0x4960ca83fd024a 0x3720b9c6130b1d 0x36c0b340dd8b96 0x9bc13281d70aa6) (w 0xcc41d1838d078e 0x9c421840cf819e 0x6ec06981be81b7 0x11ac03383310196)) (q (w 0x13342ca40cb882e 0x61e28680d38196 0x173a0c4c0cb0999 0x55c0b9418b829a) (w 0x32c266838c82e7 0x18e421141a984ea 0x4461a781108367 0x16c200ac015039d)))) (q (q (q (w 0x4840ef41bd841a 0x153a090c1650122 0x58c29f41c387fa 0x71e0fb835482c7) (w 0x2c0c2808908fd 0xe541c78213042a 0x15da044c0a1031e 0x2862a581d50c92)) (q (w 0x1760ad805d0379 0x10421781bd80ea 0x7361a983d28083 0x5fc2cb41cf852a) (w 0x6ec0f4c46503a3 0x2540b641fd81b2 0xedc0e7815d01c2 0x18fc10381de82db))) (q (q (w 0x384277809507fa 0x3861db815d02da 0x3820b6c26d0379 0x38606c8065026e) (w 0x984136812707a1 0x6fc02085a0824f 0x60423284330936 0x1942ec80e1024e)) (q (w 0x17b427983b70486 0x7f40d1819901b2 0x5b409b84d48083 0x21401e85d7085e) (w 0x119421981bf0b42 0x1040c8819303a2 0x17b427981fd0346 0x13ec032824301b2)))))) (q (q (q (q (q (w 0x7ac12782788083 0x82c106808c81c3 0x51c2b581b6811b 0x10602084f8824f) (w 0x18d20b6c1e90bed 0x13241c683330c4a 0x165c2b6841101ae 0x140a0dec3a300ca)) (q (w 0x11020e8c041009a 0x108c0f8830904ce 0xf141f2838d019a 0x13241ef81bb0662) (w 0x113c208854108ce 0xf720f4c5970746 0x126418481eb8536 0x68c1d1840f0aa6))) (q (q (w 0x7c422785410342 0x13241c6826707ca 0x104423383c50822 0x74428b81e90b2e) (w 0x18a423d41d18082 0xf941c6830903e2 0x15040bf840b07be 0x4d423184650532)) (q (w 0x18ba09ac3a30bf6 0xc640bf840b0c52 0x53431d859908ca 0x104283850d0746) (w 0xac4021420383a2 0x18f4184802707ba 0x102c1c6862f04de 0x119423485990a82)))) (q (q (q (w 0xf140a5802108c6 0x5bc20e85d700c6 0x9e1d180d90c52 0x16c256820f02a5) (w 0x56c0a9404380c6 0x10c040807500a2 0xc2421783dd055e 0x33c2eb82650616)) (q (w 0x132431683e5071a 0x10442a0843708ce 0x4c013844f08ae 0x14341d180d9030e) (w 0x141c28681350346 0x4e02081d10406 0x48a020c3b70af1 0x3401140438506))) (q (q (w 0x14620684c6801b 0x55203ac21b0025 0x35c211404f809e 0x48e0e982e8819f) (w 0x77a09ac14d08b1 0x6f2090c121077e 0x54e0d181a1029a 0x41c1b880210809)) (q (w 0x16fa083c4450962 0x94c20b808b00a6 0x10e41e484c3099a 0x189c21182670416) (w 0x6a41d1856d01ae 0x68c0d0819f00ca 0xf2430b84cc80a7 0xf6c029408b8746))))) (q (q (q (q (w 0x14e045827306b6 0x7aa0adc0650ad9 0x61e0b7844f0a82 0x1941d18075055a) (w 0x56c06b840f0932 0x99c0d181a100a6 0xe8c0c340538116 0x103c1ad849900ca)) (q (w 0x99c029814b0c4e 0x6840d1808b04e6 0x14e0f48075055a 0x68c0b7817f020d) (w 0xbf41ac80650342 0x22e03a82ad029a 0x10d4223807300fd 0x35c1e2802108ce))) (q (q (w 0xdc40f3808a8043 0x165c22a842106de 0x1ce1ac82fd029a 0x1cc0dc84cf0c35) (w 0x5b2039c359029a 0x1fe281850102a6 0x22e181863700e9 0x1fc045805309fd)) (q (w 0xa3402040538a06 0x1fe12485548083 0x127a045c249097d 0xecc1da81df0516) (w 0x41e1e1801109ca 0x54e270818b09bd 0x13c4279804109ad 0x56e1ff814d0bf2)))) (q (q (q (w 0x13920b6c065026d 0x5b400881878322 0xedc02084d701a2 0x56c28083ff0786) (w 0x14c2cb841108ce 0xc34082401180ea 0x504161807105b2 0x103c255808b09fe)) (q (w 0x5b42ad81450296 0x1941e180d1010e 0x56c28084550a5a 0x5e40bd841108ce) (w 0x13cc1d5819f02ae 0x165c227845b0022 0x21e03a805309fa 0x5cc161808b09fd))) (q (q (w 0x35c178843b011a 0x1940938109019a 0x1044233815b0a02 0x67c0ab817902f6) (w 0x165c227845b0756 0x41a045c07509fa 0x135c04584e5032a 0x140400884f3010e)) (q (w 0x165c208846702b6 0x4603a805307fe 0x1fc280807309fd 0x14c1ff80110032) (w 0x62c276401180ea 0x334067401989de 0x1461c1805080a7 0x1ce06880610101))))))))) (q (q (q (q (q (q (q (q (w 0xdbc1b881e70401 0x1fe04b831280eb 0x182200ac1f90029 0x63c09040878492) (w 0x25e0ca81ce8117 0x1352006c03b0019 0x13a01dc1930322 0x7c421e404f8166)) (q (w 0xa44140808a8167 0xe1c2d583e4819f 0xe8c17f85ff0642 0x41e200854e820b) (w 0xe5c12a82cd0725 0x151403c825b02e2 0x12ea090c2110a72 0x624270415b8802))) (q (q (w 0x5c613082890792 0xefc1e085910459 0xe8c0b84173871e 0x17dc2dd81d682e3) (w 0x11ec033841108ce 0x9a41ef81f10612 0x133426983e50792 0x6261d180050196)) (q (w 0x13e20c5c32d0951 0x7620c8c0050022 0x56a0d4c2470422 0x5c094415b8496) (w 0x6f614485510253 0x13b20e7c2c30175 0x1ac161800b000e 0xa242a880bb002e)))) (q (q (q (w 0x17c2b581ba8177 0x9a431341d181a2 0x13c4065814b099a 0x135c04480ba8197) (w 0x6640cf84f30196 0xe8c0a0807d09ca 0x13fc09d831b0656 0x2ee29a858c80fb)) (q (w 0x32e2bd84650bf5 0x414280815b00f9 0x9c1e280ba80fb 0x13ec2bd80d308ca) (w 0x140d181a100fa 0x13fa013c2470746 0x56c1448141039e 0x844123850109ae))) (q (q (w 0x13ea03ec1d1020a 0xe8c013807d0196 0x2b2013c4fd0322 0x4a4117407d80da) (w 0x9e0138502815b 0x105c1e286290bad 0x9342f540bb88d6 0x189c26684d3071a)) (q (w 0x150c19383190176 0xd641d1814d078a 0x11ec03382768177 0xe343128327049a) (w 0x5fc20585eb07ca 0x2ec23184650a82 0x19a05dc21b0746 0x8423285d702fe))))) (q (q (q (q (w 0x137c0a6805f0a7a 0x13fa010c1990176 0xb2c064406785fa 0x5cc05dc211053a) (w 0x84069c2890197 0x7540ae824b055a 0xe8c09a402180ce 0x19c0c484de80cf)) (q (w 0x92c16a802101a6 0x32a010c1d502ba 0x5740ea802102e2 0x5ca010c24b020e) (w 0x8441cb83bf013e 0x92c0ae80210592 0x2ca010c191004e 0x159405b825100b6))) (q (q (w 0x5ec1f0853307ca 0x116c2a0817f0816 0x141d1846308ca 0x4ba033c157033e) (w 0x30c089812d014a 0x152c0de80c901ea 0x6e40a18211053a 0x5c40c4815300ce)) (q (w 0x7542e6811b0032 0x92c083819f05aa 0x34402f85da8033 0xbcc0998532813f) (w 0x8442a581bd00b2 0xc042e684e102e2 0x92c1d181070032 0x13cc04f819f000a)))) (q (q (q (w 0x660c880270042 0x2a010c2470321 0xf0400b8397059a 0x15dc03c805504aa) (w 0x5740ea80a10a8a 0xd0c0ef40558422 0xefc1e085910ade 0xb242aa83970806)) (q (w 0x57410880550602 0x984056407987ae 0x13a41a280f501ce 0x27c03340a189b6) (w 0x6e40a380a080cf 0x55c04f80670bf6 0x15542018211033e 0xf5c09081d50592))) (q (q (w 0x9c010807909e6 0x6628180190322 0x71a010c4f109ad 0xa2013c16305a2) (w 0xbac0ea402987fe 0xe7c0ae81a90a7e 0xedc12382110052 0xf4c01386208053)) (q (w 0xa4c07b8193015a 0x82013c211076e 0xff42808027029a 0x4427c82470052) (w 0x4da010c3d7000a 0x136427380d100be 0x4c1ff80410222 0x2ea008c0050022)))))) (q (q (q (q (q (w 0xb240ea8055050e 0x91c1db815d0a7e 0xf5c00880138422 0x640cf84f30042) (w 0x860e884d68023 0x642020c0d901b9 0xa61ff83d70052 0x540f9811707a9)) (q (w 0x8b40ed85a703ee 0x162c143814f002e 0xa40c882110996 0x5600c83ff0492) (w 0x64412380270041 0x13cc02084fa802f 0x4400c8015002e 0x12fc0ea81a8802f))) (q (q (w 0x5c00a8191048e 0x4f200ac01907ae 0x185414386210b26 0x15f200bc24707fe) (w 0x27c20c84d700b2 0x4c27984fb02ae 0xf5c0c88247002e 0x4600a80110032)) (q (w 0x22a009c55702cd 0x160200ac647005e 0x124c2c0401787f6 0x974062401989d2) (w 0x9e0cc80168043 0x7c1f882ed03a9 0xe3c1fd82a10b3e 0xaa013c199004e)))) (q (q (q (w 0x9c27d40298162 0x13427d4027809a 0xbe00885048057 0x3bc2114027804e) (w 0x136136809a8083 0x77a021c2a70085 0xc3c0ef4055812e 0x95c0fd8067879e)) (q (w 0x159a03cc3ed07a2 0x1772045c347052a 0x9c281409b829a 0x11942568618804f) (w 0x69405c801d08ba 0xa404d801108be 0x77a00ec065010a 0x64c25e83cf0722))) (q (q (w 0xfcc2c185d30086 0x168c2c184fa8053 0x440cc80270087 0x168c014816c8137) (w 0x27e01381990022 0x9b40c0849b0569 0x26c121809f0076 0xfcc03c83ef052e)) (q (w 0x19401385a30052 0x19a014c0110332 0x159a01dc3f3097a 0x78414a800d08f2) (w 0x1740aa40678132 0xf3401b82610072 0x10a01cc30f06ca 0x43402040438022))))) (q (q (q (q (w 0xc5c033811d007a 0x26414a8567001a 0x6740cd8119032e 0xfc0aa400d83c2) (w 0x123201fc05d0566 0x90c00e400d801a 0xa9c00681de803b 0xc3c279829707e6)) (q (w 0x159c00e819901fe 0x5ac01f826107a2 0xa5c02182430b5a 0x9c2d183f307de) (w 0x6740cd80110332 0x115c24e843702ae 0x13cc2fa8455089a 0x22c0ef400d8052))) (q (q (w 0x8c08f401d86be 0x159c0aa83170002 0x78403382950106 0x3c08580028003) (w 0x1742d8822302fa 0xe41e6808304c2 0x19400081df061e 0xbdc03a400182ae)) (q (w 0x145400082410aea 0x10e42418019003a 0xec0298031032a 0x160c15382a90ba6) (w 0x442d183f307de 0x113c22d80ff06ae 0x113422b848f086e 0x3442fa84550842)))) (q (q (q (w 0x340da80d901ae 0xa4279819b033a 0x442828199004e 0xe29883c68003) (w 0x8fc1c78175002d 0x21c12482a1003e 0x3e2fb8500801b 0x13cc1de81ab002d)) (q (w 0x5e232817f0bea 0x5c0068001001d 0x3e281802b001b 0x5e1d683af00a1) (w 0x125404680e10b61 0x5ec08482f10876 0x5e0ab801702f2 0x157c229804b0579))) (q (q (w 0x168c2c182a10492 0xd8c03740198022 0x77c00782a101d6 0x3c00c828b04fa) (w 0x36409384e48033 0x654032800109f6 0x7600885a307a2 0x7e0c981ab00f1)) (q (w 0x13a406680d7002d 0x5ac0408515024a 0x131c105817b0152 0x4c400e82610b62) (w 0x55c03283c30002 0x123c21b844f08b6 0x6427985f508ae 0x3c00885a3003e))))))) (q (q (q (q (q (q (w 0x35c0988016803b 0x1940a481b7019a 0x115c247844f08b6 0x17d420884670bf6) (w 0xa0c08040178002 0x65404b83cf07a2 0x119c2fd801709d2 0x7427985f50822)) (q (w 0x168c1e18001003e 0x5e00c8011001e 0x6400b81fd09b5 0x3e00783f30002) (w 0x13c22b84150099 0x21401e81450b2e 0x184068843300e6 0x5e13680610302))) (q (q (w 0x5c0db818108c9 0x409884fb04da 0x34007806101a2 0x1140534001805e) (w 0x14dc076400d8156 0x133420b858e801f 0x11ec1d3862e802f 0x76123854e8033)) (q (w 0x14d4299401f87f2 0xa440bb40238aca 0x1c0c785b7015a 0x840c6402782ba) (w 0x97a004c00901e2 0x8610982810776 0x13aa014c07700ad 0xb6a015c2bb0c7a)))) (q (q (q (w 0x23c1c084650942 0x18ba018c32d0316 0x91c31040398c7a 0xf623884868077) (w 0x48a01fc3610c85 0x11bc225846d06ba 0x40c0f680fb038a 0xbe416c82c50442)) (q (w 0x1416182fb00d2 0x104c227840702ae 0x42c784550a5a 0x11cc2214005828e) (w 0xb72020c0fd038a 0x10e197811f03de 0xfb2022c3b90c01 0x1612026c3b90622))) (q (q (w 0xe940ef404f8762 0x14e016807c80a3 0x5a431483850071 0xe6232817f0816) (w 0xe5a02bc0cf014d 0x159202ec2cd02be 0x1860ce819b0366 0x65402a833f0a75)) (q (w 0x19618184fe80ab 0xb4a033c2e703a9 0x12ec27f406f85ce 0xfe01f84fe80e7) (w 0x802013c089004d 0xf60f181c5007a 0x360068573014d 0x77a02bc09100ad))))) (q (q (q (q (w 0xa3c13f8229066a 0x1d60e1860d060a 0x13ea01cc03902cd 0x58427940778c82) (w 0x1f61fa802e80f3 0x13ea040c3fb09f5 0xa1c27d408387ee 0x21e14484fa810b)) (q (w 0x13ea044c28509f5 0xa8427d408b840a 0x24614f84fa811b 0x13ea04bc2a509f5) (w 0x9ec27d40998412 0x27e15e84fa8137 0x38a050c2bf09f5 0xab407240a5855a))) (q (q (w 0x284025809e814f 0x22c044809e8153 0xf0404a800c8117 0x2561de81a6801b) (w 0xfba058c15106ed 0x2c2059c1b1012e 0x25e1af8389012e 0x14b416e803d06e5)) (q (w 0x177c11c403d8842 0x2141e640b7811a 0x2e622983ee810b 0x1da05dc2150015) (w 0x53a03bc1e50422 0x30e13f83b50426 0x92032c0650b51 0x20c04e40258422)))) (q (q (q (w 0x1a603484fc813b 0x25a062c1ad0309 0x2a405c40978672 0x326048809b0173) (w 0x9a039c3f900e5 0x43c27240cb8356 0x79404680a0819b 0x3460c784e48143)) (q (w 0x1392069c34f09c9 0x37c27240d78692 0x37e1a984e481bb 0x1392016c02d09c9) (w 0x45427240e1867e 0x3962db84e481c7 0x1392073c5b509c9 0x1c272401b8036))) (q (q (w 0x3e00784e4800f 0xaa067c0cf09c9 0x14c272402b8232 0x3ae25784e480a7) (w 0x139202bc05709c9 0x1542724027804e 0x25604a84e480ab 0x139200ac01509c9)) (q (w 0x7342724097812e 0x2c605884e481db 0x52065c0cb09c9 0x4284400d801a) (w 0x19c1c780b6802b 0x26004806e81df 0x1792037c00109f1 0xfe403380b7071e)))))) (q (q (q (q (q (w 0x1ce2ef8072816f 0xfa4064808b03bd 0xc5c04b80b101de 0x2642ef806f00e2) (w 0x6c40d584f308a6 0x141fc8073016e 0x2dc0d584f307ae 0x1dc00a400580e6)) (q (w 0x19c2ef854f000a 0x36a002c3f900e6 0x109c0ef401580be 0x30c0a78175051e) (w 0xec41088247047a 0x19403383d700ea 0x9a033c06f07f2 0x102400c4027848e))) (q (q (w 0xac0ac858704de 0x16c0bf840b02d2 0x23c09b846500c6 0x9a015c50301b2) (w 0x2401240278356 0xfbc00f802b004e 0x6ac01f815d084e 0x19c00283f9077a)) (q (w 0xf1403081ba8013 0x104423284c9003f 0x1a42c7831b0af6 0xea406c815709fa) (w 0x2427980650a06 0x74033800507f2 0x2a002c06f07f2 0x140174009800e)))) (q (q (q (w 0x3940688050800b 0x10fc208816e803b 0x212012c0b50972 0x35409b402b8106) (w 0x18940578018805f 0x11940bf840b0c52 0x2b200cc14d0c76 0x33c006403f8176)) (q (w 0x1460358056801b 0x129a009c01302d1 0x15e00981bf070a 0x26c04883bb0171) (w 0x1160d7804480b7 0x132423382bb003d 0x39a00fc58f0822 0x33406240618356))) (q (q (w 0x360b2800c80cb 0x19e00880610a09 0x77a034c28f01d9 0x19e0c3806900ce) (w 0x1a600883f30a09 0x664280807d084d 0x53420884670be2 0x141402f84770a66)) (q (w 0x44282802b0022 0x15427984d701c2 0x1a41e6405580ce 0x1540ef80df051e) (w 0xbfc110803c80ab 0xf14209814d08a2 0x115420884670a02 0x35c18b821b0b1e))))) (q (q (q (q (w 0x19e0f280c8807b 0xf6069803d09f9 0xf42798187009d 0x44282805504fe) (w 0xf41f984d0807b 0xec402a80110a0a 0x28201ec00109f2 0x135c06380d9010e)) (q (w 0x53402c84f10ada 0x44282800109f2 0x1b4003803e809f 0x10c400a826109ae) (w 0x4dc2ee846509e6 0x13c04080d90c76 0x44282814d00b2 0x22027c00109f2))) (q (q (w 0x5426b806d00d6 0x4dc2ee846509e6 0x13c0f280d90c76 0x53402c800109f2) (w 0x119401285fa8013 0xf140a2845f002a 0x54232863b0bf6 0x1428040258022)) (q (w 0x135a004c009009f 0x427c8025004e 0x3640088505026e 0x1fc0ef402589e6) (w 0x8540d580b30c86 0x16c0438089072a 0x79404082350462 0x94013c505077a)))) (q (q (q (w 0x24008800109f2 0x9c27c402589e6 0x13cc00480110002 0x102c256862e804f) (w 0x11941c2831f00ab 0x51c047801300ae 0x3ac0ef405b81b2 0xa034c0dd03fe)) (q (w 0x6140cc85fb0b82 0x12c03483170036 0x4fc22480a7008e 0x2ec01680530156) (w 0x19400380d90426 0xef402f84d701a2 0x4428284f30912 0x427c800900b6))) (q (q (w 0x8cc0128063004e 0xe004800109f2 0x26232840b0b0d 0x4428280d100c1) (w 0x13e4140829103be 0x24009401b8002 0xc130801b011e 0x17c26b802701b2)) (q (w 0xea001c4f3004a 0xc00b856504c2 0x19a001c00109f2 0x23404f40098776) (w 0x234054402583e6 0x2cc022803703ca 0x20400084f90772 0x132013c0110a0a)))))))) (q (q (q (q (q (w 0x8c27981ab02ba 0x89404384d700be 0x13e4001802704c2 0x4428280810002) (w 0x77c0fa80248047 0x79404080090046 0x44282800109f2 0x13ca011c5030006)) (q (w 0x6640d585fb0b96 0x9601180110a0a 0x28c09b8007001d 0x15240fb80590256) (w 0x13e410880f303be 0xc00885050002 0xd405280d90a06 0x9401180a70092))) (q (q (w 0x3e00084f9048e 0x8ac00681c90015 0x32c0688007003a 0xca4245400d82ba) (w 0x440a3803100ae 0x36428180030382 0x64245401d8046 0x7c28180230022)) (q (w 0x9400e800d09e6 0x141400084f9001e 0x36428180030022 0x146a007c023014a) (w 0x8a002c0050032 0x97a00cc5030032 0x1740058093054e 0x164410983bb0502)))) (q (q (q (w 0x427c800f0396 0x140c00180110a0a 0x3e2007c023014a 0xee40ee86030422) (w 0x13e40e580110a0a 0x3c28180030002 0x140c0028022801f 0x3400f84f2800b)) (q (w 0x3c0028031004a 0x44282800109f2 0x36428180030382 0x13ca006c023014a) (w 0x1414018801f012a 0x140c00181c10022 0xcc01180a501b2 0x38c0c1400f801a))) (q (q (w 0xe1402a401d81a2 0x4dc009846500c6 0x164418380d9011e 0x8c05280bd0042) (w 0x44282800d0182 0x427c800f000a 0x75a009c5030006 0x18cc2b2852504de)) (q (w 0x4c00e84f3002e 0x142c88019060e 0x30405e8021001e 0x13e4052800d017e) (w 0xc00885050002 0x75a006c5030046 0x149431982d50032 0x140c00b856504de))))) (q (q (q (q (w 0x7c281400f8046 0xa2009c02301b2 0xfc005822b0126 0x84c1dd860300ba) (w 0x72c00783070b22 0x15941308013000a 0x141400084f9002e 0xe28180030022)) (q (w 0x6c02980510015 0xc27980d1000e 0xe006800109f2 0x8c06c80390a05) (w 0x1194228804e800b 0x1400184d7002a 0xba001c5030046 0xc01e84d700be))) (q (q (w 0x13e407480110a0a 0x51c2b680590002 0x442828003007a 0x4e4020400581b2) (w 0x10c2ea82dd058e 0x14b4110810300f6 0xf40a38413089a 0xbdc1d8802b062e)) (q (w 0x427c81e50aea 0x4428280050006 0x163c03c84d6800f 0x13e400384550c3a) (w 0x141400280830002 0x1e27e80030022 0x27419d800903bd 0x140158083000e)))) (w 0x4428280030762 0x109f2 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1947873 : (runProg 5 (evenMask 217) (s1947873,get4 s1947873 0) p1947873).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h18 h30 h36 h58 h64 h91 h92 h100 h107 h122 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u124 (R u92 (R u91 Z1424 91) 92) 124)
  have u96 := (R u124 (R u92 (R u91 Z1427 91) 92) 124)
  have u84 := (R u124 (R u92 (R u91 Z1429 91) 92) 124)
  have u76 := (R u124 (R u92 (R u91 Z1430 91) 92) 124)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3915 u36 36) u100 100)
  have u67 := (R (R Z3916 u36 36) u100 100)
  have u12 := (R (R (R Z3948 u36 36) u76 76) u100 100)
  have u20 := (R (R (R Z3987 u36 36) u84 84) u100 100)
  have u26 := (R (R (R Z4022 u36 36) u90 90) u100 100)
  have u32 := (R (R (R Z4067 u36 36) u96 96) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u39 := (R (R Z4103 u36 36) u100 100)
  have u103 := (R (R Z4104 u36 36) u100 100)
  have good : Claims4 f s1947873 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z2033 u36 36) u39 39),(R u124 Z3307 124),(R u1 Z5 1)⟩,⟨(R (R u12 Z569 12) u28 28),Z2362,Z3670,(R (R u12 Z569 12) u28 28)⟩,⟨(R u20 Z989 20),(R u124 Z2675 124),(R (R Z4110 u36 36) u100 100),(R u20 Z989 20)⟩,⟨Z1489,(R u57 Z2923 57),Z1489,Z1489⟩⟩,⟨⟨(R u20 (R u12 Z158 12) 20),(R Z2141 u58 58),Z3382,(R u20 (R u12 Z158 12) 20)⟩,⟨Z685,(R u107 Z2414 107),Z3776,Z685⟩,⟨Z1103,Z2764,Z4163,Z1103⟩,⟨(R u32 Z1562 32),Z3105,(R u32 Z1562 32),(R u32 Z1562 32)⟩⟩,⟨⟨(R u7 Z344 7),Z2223,Z3456,(R u7 Z344 7)⟩,⟨(R u71 Z740 71),Z2487,Z3868,(R u71 Z740 71)⟩,⟨Z1177,Z2790,Z1177,Z1177⟩,⟨Z1712,(R u121 Z3150 121),Z1712,Z1712⟩⟩,⟨⟨(R u12 Z453 12),Z2329,Z3613,(R u12 Z453 12)⟩,⟨(R (R Z805 u76 76) u96 96),(R Z2588 u122 122),Z3976,(R (R Z805 u76 76) u96 96)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2837,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z1905,(R Z3234 u64 64),Z1905,Z1905⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2057,Z3321,(R u65 Z31 65)⟩,⟨Z609,Z2368,Z3701,Z609⟩,⟨Z1025,(R u37 Z2703 37),Z4134,Z1025⟩,⟨Z1497,(R u57 Z2928 57),Z1497,Z1497⟩⟩,⟨⟨Z285,Z2154,Z3390,Z285⟩,⟨Z702,(R u107 Z2427 107),Z3816,Z702⟩,⟨Z1115,Z2768,Z1115,Z1115⟩,⟨(R u91 Z1591 91),(R u57 Z3112 57),(R u91 Z1591 91),(R u91 Z1591 91)⟩⟩,⟨⟨(R u71 Z368 71),(R u124 (R u107 Z2255 107) 124),Z3512,(R u71 Z368 71)⟩,⟨(R u12 Z759 12),(R u121 Z2516 121),Z3876,(R u12 Z759 12)⟩,⟨(R u32 Z1197 32),Z2794,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1756,(R (R (R Z3181 u30 30) u58 58) u64 64),Z1756,Z1756⟩⟩,⟨⟨(R u26 Z460 26),Z2339,Z3617,(R u26 Z460 26)⟩,⟨Z811,Z2615,Z4010,Z811⟩,⟨(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R Z2855 u103 103),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨(R u37 Z1909 37),Z3257,(R u37 Z1909 37),(R u37 Z1909 37)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u121 (R u107 Z2093 107) 121),Z3333,(R u1 Z42 1)⟩,⟨Z631,Z2373,Z3715,Z631⟩,⟨Z1054,(R u101 Z2738 101),Z4147,Z1054⟩,⟨Z1535,(R u121 Z2941 121),Z1535,Z1535⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z2167 u122 122),Z3427,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u7 Z713 7),Z2437,Z3827,(R u7 Z713 7)⟩,⟨Z1126,Z2776,Z1126,Z1126⟩,⟨(R u91 Z1598 91),(R u121 Z3132 121),(R u91 Z1598 91),(R u91 Z1598 91)⟩⟩,⟨⟨(R u1 Z402 1),(R u37 Z2291 37),Z3564,(R u1 Z402 1)⟩,⟨(R u32 (R u12 Z770 12) 32),(R u121 Z2532 121),Z3881,(R u32 (R u12 Z770 12) 32)⟩,⟨Z1212,Z2798,Z1212,Z1212⟩,⟨(R (R Z1762 u97 97) u100 100),(R Z3207 u122 122),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z2345,Z3635,(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z856 65),(R Z2641 u123 123),Z4016,(R u65 Z856 65)⟩,⟨(R u92 (R u91 Z1370 91) 92),(R Z2884 u64 64),(R u92 (R u91 Z1370 91) 92),(R u92 (R u91 Z1370 91) 92)⟩,⟨(R u37 Z1913 37),(R Z3262 u123 123),(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u121 (R u107 Z2106 107) 121),Z3372,(R u65 Z71 65)⟩,⟨Z652,Z2385,Z3757,Z652⟩,⟨Z1076,Z2755,Z4153,Z1076⟩,⟨Z1553,(R u57 Z3010 57),Z1553,Z1553⟩⟩,⟨⟨Z334,(R (R u107 Z2217 107) u123 123),Z3443,Z334⟩,⟨(R u7 Z722 7),(R Z2460 u64 64),Z3854,(R u7 Z722 7)⟩,⟨(R u7 Z1141 7),Z2783,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R u121 Z3142 121),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64)⟩⟩,⟨⟨Z440,(R u101 Z2311 101),Z3570,Z440⟩,⟨(R u32 (R u12 Z777 12) 32),(R (R Z2565 u18 18) u58 58),Z3971,(R u32 (R u12 Z777 12) 32)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z2811,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u101 Z1891 101),Z3230,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z2353,Z3663,(R u107 (R u91 Z538 91) 107)⟩,⟨Z917,Z2648,(R (R Z4105 u36 36) u100 100),Z917⟩,⟨(R Z1469 u30 30),(R u57 Z2919 57),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u101 Z1938 101),(R u124 Z3295 124),(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z2034 u36 36) u39 39),(R Z3314 u96 96),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R (R u12 Z570 12) u28 28),Z2365,Z3689,(R (R u12 Z570 12) u28 28)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u28 28),(R u124 Z2678 124),(R (R Z4112 u36 36) u100 100),(R (R u20 (R Z992 u18 18) 20) u28 28)⟩,⟨Z1494,(R u57 Z2924 57),Z1494,Z1494⟩⟩,⟨⟨(R Z269 u5 5),(R Z2143 u58 58),Z3384,(R Z269 u5 5)⟩,⟨Z690,(R u107 Z2415 107),Z3778,Z690⟩,⟨Z1107,Z2765,Z4164,Z1107⟩,⟨(R u32 Z1563 32),(R u57 Z3106 57),(R u32 Z1563 32),(R u32 Z1563 32)⟩⟩,⟨⟨Z360,(R u12 Z2236 12),Z3505,Z360⟩,⟨(R u71 Z745 71),(R u57 Z2490 57),Z3873,(R u71 Z745 71)⟩,⟨Z1182,Z2791,Z1182,Z1182⟩,⟨Z1729,Z3158,Z1729,Z1729⟩⟩,⟨⟨(R u26 (R u12 Z454 12) 26),Z2330,Z3614,(R u26 (R u12 Z454 12) 26)⟩,⟨(R (R Z807 u76 76) u96 96),(R Z2589 u122 122),Z3978,(R (R Z807 u76 76) u96 96)⟩,⟨(R u121 Z1279 121),Z2843,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u37 Z1906 37),(R Z3235 u64 64),(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u57 Z2070 57),Z3322,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R Z620 u5 5),Z2369,Z3708,(R Z620 u5 5)⟩,⟨Z1028,(R u37 Z2706 37),Z4136,Z1028⟩,⟨Z1498,(R (R u57 Z2929 57) u58 58),Z1498,Z1498⟩⟩,⟨⟨Z287,Z2158,Z3395,Z287⟩,⟨Z703,(R Z2432 u103 103),Z3817,Z703⟩,⟨Z1123,Z2770,Z1123,Z1123⟩,⟨(R u91 Z1592 91),(R u57 Z3118 57),(R u91 Z1592 91),(R u91 Z1592 91)⟩⟩,⟨⟨(R u71 Z369 71),(R u124 Z2261 124),Z3515,(R u71 Z369 71)⟩,⟨(R u32 Z761 32),(R u121 Z2519 121),Z3877,(R u32 Z761 32)⟩,⟨(R u32 (R u20 Z1199 20) 32),Z2795,(R u32 (R u20 Z1199 20) 32),(R u32 (R u20 Z1199 20) 32)⟩,⟨Z1758,(R (R (R Z3184 u30 30) u58 58) u64 64),Z1758,Z1758⟩⟩,⟨⟨Z473,Z2341,Z3619,Z473⟩,⟨(R u65 Z840 65),Z2623,Z4011,(R u65 Z840 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z2857 u103 103),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u37 Z1910 37),(R Z3258 u123 123),(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z2096 121),Z3335,(R u65 Z64 65)⟩,⟨Z632,Z2374,Z3733,Z632⟩,⟨Z1056,(R u101 Z2742 101),Z4148,Z1056⟩,⟨Z1536,(R u121 Z2942 121),Z1536,Z1536⟩⟩,⟨⟨(R u71 Z320 71),(R Z2168 u122 122),Z3433,(R u71 Z320 71)⟩,⟨(R u7 Z716 7),Z2457,Z3829,(R u7 Z716 7)⟩,⟨Z1127,Z2777,Z1127,Z1127⟩,⟨(R Z1603 u96 96),(R u121 Z3136 121),(R Z1603 u96 96),(R Z1603 u96 96)⟩⟩,⟨⟨(R u1 Z404 1),Z2299,Z3566,(R u1 Z404 1)⟩,⟨(R u32 Z772 32),(R Z2537 u97 97),Z3886,(R u32 Z772 32)⟩,⟨Z1224,Z2799,Z1224,Z1224⟩,⟨(R (R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39) u43 43),(R Z3209 u122 122),(R (R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39) u43 43),(R (R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39) u43 43)⟩⟩,⟨⟨Z493,Z2346,Z3639,Z493⟩,⟨Z859,(R Z2642 u123 123),(R (R Z4053 u36 36) u100 100),Z859⟩,⟨(R u92 (R u91 Z1372 91) 92),(R Z2885 u64 64),(R u92 (R u91 Z1372 91) 92),(R u92 (R u91 Z1372 91) 92)⟩,⟨(R u101 Z1932 101),(R u124 Z3291 124),(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩⟩,⟨⟨⟨Z87,Z2117,Z3373,Z87⟩,⟨(R Z675 u30 30),(R (R Z2404 u39 39) u43 43),Z3759,(R Z675 u30 30)⟩,⟨(R (R Z1098 u18 18) u30 30),Z2758,Z4154,(R (R Z1098 u18 18) u30 30)⟩,⟨(R u32 Z1555 32),(R (R (R Z3024 u27 27) u43 43) u60 60),(R u32 Z1555 32),(R u32 Z1555 32)⟩⟩,⟨⟨(R u7 Z335 7),(R (R u107 Z2219 107) u123 123),Z3446,(R u7 Z335 7)⟩,⟨(R u7 Z725 7),(R Z2461 u64 64),Z3857,(R u7 Z725 7)⟩,⟨(R u71 Z1163 71),Z2784,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R u121 Z3143 121),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64)⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R u101 Z2316 101),Z3589,(R u26 (R u12 Z443 12) 26)⟩,⟨(R u32 Z778 32),(R (R Z2566 u18 18) u58 58),Z3973,(R u32 Z778 32)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z2817,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u101 Z1892 101),Z3231,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨(R u12 Z557 12),Z2356,Z3665,(R u12 Z557 12)⟩,⟨(R u20 Z924 20),(R u20 Z2651 20),(R (R Z4107 u36 36) u100 100),(R u20 Z924 20)⟩,⟨(R Z1470 u30 30),(R u57 Z2920 57),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u101 Z1939 101),(R u124 Z3296 124),(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2051,Z3318,(R u65 Z21 65)⟩,⟨(R (R u12 Z572 12) u28 28),Z2366,Z3690,(R (R u12 Z572 12) u28 28)⟩,⟨(R (R u20 Z995 20) u28 28),(R u124 Z2684 124),(R (R Z4113 u36 36) u100 100),(R (R u20 Z995 20) u28 28)⟩,⟨Z1495,(R u57 Z2925 57),Z1495,Z1495⟩⟩,⟨⟨(R Z270 u5 5),Z2148,Z3385,(R Z270 u5 5)⟩,⟨Z695,Z2418,Z3780,Z695⟩,⟨Z1109,Z2766,Z1109,Z1109⟩,⟨(R Z1579 u27 27),(R u57 Z3110 57),(R Z1579 u27 27),(R Z1579 u27 27)⟩⟩,⟨⟨(R u71 Z362 71),(R u107 Z2250 107),Z3509,(R u71 Z362 71)⟩,⟨(R u71 Z746 71),(R u57 Z2493 57),Z3874,(R u71 Z746 71)⟩,⟨(R u32 (R u20 Z1187 20) 32),Z2792,(R u32 (R u20 Z1187 20) 32),(R u32 (R u20 Z1187 20) 32)⟩,⟨(R (R Z1734 u33 33) u36 36),(R (R Z3179 u58 58) u64 64),(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z2332,Z3615,(R u26 (R u12 Z456 12) 26)⟩,⟨(R (R Z809 u76 76) u96 96),(R Z2592 u122 122),(R (R Z4005 u36 36) u100 100),(R (R Z809 u76 76) u96 96)⟩,⟨(R u121 Z1280 121),Z2847,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u37 Z1907 37),(R Z3236 u64 64),(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u57 Z2074 57),Z3324,(R u1 Z36 1)⟩,⟨(R Z621 u5 5),Z2371,Z3710,(R Z621 u5 5)⟩,⟨Z1032,(R u37 Z2710 37),Z4138,Z1032⟩,⟨Z1499,(R u121 Z2939 121),Z1499,Z1499⟩⟩,⟨⟨Z290,(R Z2164 u122 122),Z3424,Z290⟩,⟨Z704,Z2435,Z3818,Z704⟩,⟨Z1124,Z2771,Z1124,Z1124⟩,⟨Z1594,(R u57 Z3123 57),Z1594,Z1594⟩⟩,⟨⟨Z386,(R u37 Z2278 37),Z3531,Z386⟩,⟨(R u32 (R u12 Z764 12) 32),(R u121 Z2523 121),Z3879,(R u32 (R u12 Z764 12) 32)⟩,⟨(R u32 (R u20 Z1200 20) 32),Z2796,(R u32 (R u20 Z1200 20) 32),(R u32 (R u20 Z1200 20) 32)⟩,⟨(R (R Z1759 u97 97) u100 100),(R Z3205 u122 122),(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩⟩,⟨⟨Z484,Z2342,Z3620,Z484⟩,⟨(R u65 Z843 65),Z2626,Z4012,(R u65 Z843 65)⟩,⟨(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),Z2859,(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58)⟩,⟨(R u37 Z1911 37),(R Z3259 u123 123),(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u121 Z2100 121),Z3337,(R u65 Z68 65)⟩,⟨Z635,Z2375,Z3746,Z635⟩,⟨Z1058,Z2748,Z4149,Z1058⟩,⟨Z1546,(R u121 Z2944 121),Z1546,Z1546⟩⟩,⟨⟨(R u71 Z321 71),(R Z2169 u122 122),Z3434,(R u71 Z321 71)⟩,⟨(R u7 Z719 7),(R Z2458 u64 64),Z3830,(R u7 Z719 7)⟩,⟨Z1128,Z2780,Z1128,Z1128⟩,⟨(R u32 Z1614 32),(R u121 Z3137 121),(R u32 Z1614 32),(R u32 Z1614 32)⟩⟩,⟨⟨(R u65 Z415 65),(R u101 Z2304 101),Z3568,(R u65 Z415 65)⟩,⟨(R u32 Z774 32),Z2541,Z3961,(R u32 Z774 32)⟩,⟨Z1235,Z2802,Z1235,Z1235⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R Z3210 u122 122),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103)⟩⟩,⟨⟨(R (R (R Z519 u3 3) u27 27) u43 43),Z2348,Z3642,(R (R (R Z519 u3 3) u27 27) u43 43)⟩,⟨Z897,(R Z2645 u123 123),Z4056,Z897⟩,⟨(R u92 (R u91 Z1373 91) 92),Z2886,(R u92 (R u91 Z1373 91) 92),(R u92 (R u91 Z1373 91) 92)⟩,⟨(R u101 Z1936 101),Z3292,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z2135,Z3375,(R u12 Z152 12)⟩,⟨(R Z678 u30 30),(R u107 Z2409 107),Z3762,(R Z678 u30 30)⟩,⟨(R (R Z1101 u18 18) u30 30),Z2760,Z4157,(R (R Z1101 u18 18) u30 30)⟩,⟨(R u32 Z1556 32),(R u124 (R u92 Z3098 92) 124),(R u32 Z1556 32),(R u32 Z1556 32)⟩⟩,⟨⟨(R u7 Z340 7),(R (R u107 Z2220 107) u123 123),Z3449,(R u7 Z340 7)⟩,⟨(R u71 Z733 71),Z2482,Z3861,(R u71 Z733 71)⟩,⟨(R u71 Z1169 71),Z2786,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u121 Z3144 121),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩⟩,⟨⟨(R u26 Z450 26),(R u101 Z2317 101),Z3609,(R u26 Z450 26)⟩,⟨Z788,(R (R Z2567 u18 18) u58 58),Z3974,Z788⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z2830 u39 39),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u101 Z1901 101),(R Z3232 u64 64),(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨(R u12 Z564 12),Z2358,Z3666,(R u12 Z564 12)⟩,⟨(R (R Z943 u3 3) u27 27),(R u20 Z2654 20),(R (R Z4108 u36 36) u100 100),(R (R Z943 u3 3) u27 27)⟩,⟨(R Z1472 u30 30),(R u57 Z2921 57),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u101 Z1940 101),(R u124 Z3301 124),(R u101 Z1940 101),(R u101 Z1940 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2053,Z3319,(R u65 Z22 65)⟩,⟨Z602,Z2367,Z3691,Z602⟩,⟨(R (R u20 (R Z996 u18 18) 20) u28 28),Z2700,Z4133,(R (R u20 (R Z996 u18 18) 20) u28 28)⟩,⟨Z1496,(R u57 Z2927 57),Z1496,Z1496⟩⟩,⟨⟨(R Z272 u5 5),Z2152,Z3386,(R Z272 u5 5)⟩,⟨Z701,(R u107 Z2420 107),Z3784,Z701⟩,⟨Z1112,Z2767,Z1112,Z1112⟩,⟨(R u91 Z1590 91),(R u57 Z3111 57),(R u91 Z1590 91),(R u91 Z1590 91)⟩⟩,⟨⟨(R u71 Z365 71),(R u124 (R u107 Z2252 107) 124),Z3510,(R u71 Z365 71)⟩,⟨Z758,(R u57 Z2497 57),Z3875,Z758⟩,⟨(R u32 (R u20 Z1193 20) 32),Z2793,(R u32 (R u20 Z1193 20) 32),(R u32 (R u20 Z1193 20) 32)⟩,⟨Z1755,(R (R (R Z3180 u30 30) u58 58) u64 64),Z1755,Z1755⟩⟩,⟨⟨(R u26 Z457 26),Z2335,Z3616,(R u26 Z457 26)⟩,⟨(R (R Z810 u76 76) u96 96),Z2594,Z4008,(R (R Z810 u76 76) u96 96)⟩,⟨(R (R (R u26 (R Z1309 u18 18) 26) u28 28) u30 30),(R Z2853 u103 103),(R (R (R u26 (R Z1309 u18 18) 26) u28 28) u30 30),(R (R (R u26 (R Z1309 u18 18) 26) u28 28) u30 30)⟩,⟨(R u37 Z1908 37),Z3246,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z2086 u33 33) u43 43),Z3328,(R u1 Z39 1)⟩,⟨Z628,Z2372,Z3713,Z628⟩,⟨Z1051,(R u101 Z2729 101),Z4139,Z1051⟩,⟨Z1534,(R u121 Z2940 121),Z1534,Z1534⟩⟩,⟨⟨Z293,(R Z2166 u122 122),Z3425,Z293⟩,⟨Z705,Z2436,Z3823,Z705⟩,⟨Z1125,Z2772,Z1125,Z1125⟩,⟨(R u91 Z1597 91),(R u57 Z3124 57),(R u91 Z1597 91),(R u91 Z1597 91)⟩⟩,⟨⟨(R u1 Z398 1),(R u37 Z2285 37),Z3563,(R u1 Z398 1)⟩,⟨(R u32 Z768 32),(R u121 Z2529 121),Z3880,(R u32 Z768 32)⟩,⟨(R u32 Z1202 32),Z2797,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R Z1761 u97 97) u100 100),(R Z3206 u122 122),(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z2343,Z3632,(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z847 65),Z2630,Z4013,(R u65 Z847 65)⟩,⟨(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R Z2881 u64 64),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨(R u37 Z1912 37),(R Z3260 u123 123),(R u37 Z1912 37),(R u37 Z1912 37)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u121 (R u107 Z2102 107) 121),Z3339,(R u65 Z70 65)⟩,⟨(R Z647 u69 69),Z2382,Z3756,(R Z647 u69 69)⟩,⟨(R Z1075 u69 69),Z2753,Z4151,(R Z1075 u69 69)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u107 Z2201 107),Z3437,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u7 Z720 7),(R Z2459 u64 64),Z3833,(R u7 Z720 7)⟩,⟨(R u7 Z1137 7),Z2781,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u32 (R (R Z1627 u28 28) u30 30) 32),(R u121 Z3138 121),(R u32 (R (R Z1627 u28 28) u30 30) 32),(R u32 (R (R Z1627 u28 28) u30 30) 32)⟩⟩,⟨⟨Z436,(R u101 Z2310 101),Z3569,Z436⟩,⟨(R u32 (R u12 Z775 12) 32),(R (R Z2563 u18 18) u58 58),(R (R Z3968 u36 36) u100 100),(R u32 (R u12 Z775 12) 32)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2806,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3211,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z2351,Z3661,(R u107 (R u91 Z535 91) 107)⟩,⟨(R (R Z914 u84 84) u90 90),Z2647,Z4058,(R (R Z914 u84 84) u90 90)⟩,⟨(R (R u91 Z1393 91) u123 123),Z2909,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u101 Z1937 101),Z3293,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R Z2140 u58 58),Z3380,(R u20 (R u12 Z155 12) 20)⟩,⟨Z682,Z2411,Z3763,Z682⟩,⟨(R (R Z1102 u18 18) u30 30),Z2762,Z4158,(R (R Z1102 u18 18) u30 30)⟩,⟨(R u32 Z1557 32),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩⟩,⟨⟨(R u7 Z341 7),(R (R u107 Z2221 107) u123 123),Z3454,(R u7 Z341 7)⟩,⟨(R u71 Z739 71),Z2484,Z3866,(R u71 Z739 71)⟩,⟨(R u71 Z1172 71),Z2788,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R u121 Z3149 121),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z2325,Z3610,(R u26 (R u12 Z452 12) 26)⟩,⟨Z799,Z2579,Z3975,Z799⟩,⟨(R u121 (R u91 Z1276 91) 121),Z2834,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z3233 u64 64),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩⟩,⟨⟨(R (R u12 Z567 12) u28 28),Z2361,Z3668,(R (R u12 Z567 12) u28 28)⟩,⟨(R u91 Z958 91),(R u20 Z2660 20),(R (R Z4109 u36 36) u100 100),(R u91 Z958 91)⟩,⟨Z1487,(R u57 Z2922 57),Z1487,Z1487⟩,⟨Z1957,(R u124 Z3302 124),Z1957,Z1957⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1947873 ok1947873)
