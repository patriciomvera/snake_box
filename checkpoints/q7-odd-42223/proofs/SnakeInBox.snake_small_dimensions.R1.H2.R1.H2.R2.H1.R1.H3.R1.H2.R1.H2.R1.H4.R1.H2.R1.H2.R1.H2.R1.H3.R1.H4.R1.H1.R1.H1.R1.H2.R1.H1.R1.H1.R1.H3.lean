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
private def s2313457 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 102265050841116) (lf 155653) (lf 155653)) (lf 7449468971) (lf 68725718556749) (lf 1153060609606910172)) (node (node (lf 5435957257) (lf 13893058618) (lf 5435957257) (lf 5435957257)) (lf 1564735) (lf 15772442787) (lf 3277079)) (node (node (lf 120407194837147) (lf 126458065109076) (lf 120407194837147) (lf 120407194837147)) (lf 876635) (lf 1941613) (lf 3342667)) (node (lf 1335331) (lf 1744981) (lf 9445818464107210014928) (lf 3539325))) (node (node (node (lf 106501) (lf 12482723880) (lf 106501) (lf 106501)) (lf 35737416605737) (lf 139103322218653) (lf 1153061709118554302)) (node (node (lf 3422773267) (lf 15435874368) (lf 3422773267) (lf 3422773267)) (lf 17114325151) (lf 65428391780391) (lf 3277089)) (node (node (lf 103914386137229) (lf 138554572243056) (lf 103914386137229) (lf 103914386137229)) (lf 5436448781) (lf 139104127639781) (lf 3211615)) (node (lf 6778363945) (lf 990910679573217428) (lf 2056403) (lf 1105972))) (node (node (node (lf 1122313) (lf 11543248940) (lf 1122313) (lf 1122313)) (lf 1532083) (lf 17114587355) (lf 3187075)) (node (node (lf 46730922074117) (lf 15436636262) (lf 46730922074117) (lf 46730922074117)) (lf 1613893) (lf 1908841) (lf 3391797)) (node (lf 4228112407) (lf 778319) (lf 62129856929895) (lf 3506533)) (node (lf 3288670247) (lf 48933972287513) (lf 8389615707) (lf 15033491552))) (node (node (node (lf 385055) (lf 1597492) (lf 385055) (lf 385055)) (lf 11585104751532957843482) (lf 8302034753247350751392) (lf 3178761)) (node (node (lf 48930482233365) (lf 14227767375) (lf 48930482233365) (lf 48930482233365)) (lf 1630279) (lf 1925227) (lf 3522881)) (node (lf 35736342732825) (lf 132506252353741) (lf 8855513644349823500462) (lf 3482023)) (node (lf 129205167022243) (lf 14967070931) (lf 9372081034554964132026) (lf 524312)))) (node (node (node (node (lf 1106053) (lf 10469572636) (lf 1106053) (lf 1106053)) (lf 11879702699) (lf 105180088500219139439820828) (lf 1153060608667254972)) (node (node (lf 14026940557) (lf 126456320278586) (lf 14026940557) (lf 14026940557)) (lf 69823350956079) (lf 13134568226422340206660) (lf 3424537)) (node (node (lf 981871590655615122) (lf 125359358771296) (lf 981871590655615122) (lf 981871590655615122)) (lf 1794253) (lf 68727060930661) (lf 3211601)) (node (lf 11476983971) (lf 12544200349672429731860) (lf 1007735) (lf 3473791))) (node (node (node (lf 10000343173) (lf 589864) (lf 10000343173) (lf 10000343173)) (lf 62126769446953) (lf 139103053652125) (lf 17249067261)) (node (node (lf 10403094675) (lf 589891) (lf 10403094675) (lf 10403094675)) (lf 175926223028256) (lf 108203214782563847118798886) (lf 3375401)) (node (lf 8117288054694580748428) (lf 7315628109) (lf 132507057823949) (lf 3342687)) (node (lf 3557138437) (lf 14967054547) (lf 1728691) (lf 1105984))) (node (node (node (lf 22541666230281) (lf 11543371820) (lf 22541666230281) (lf 22541666230281)) (lf 12550824083) (lf 1843297) (lf 3260675)) (node (node (lf 83418980732527781374738436) (lf 16913031292) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 46734143692805) (lf 62129454243913) (lf 3522869)) (node (lf 10805829783) (lf 1827023) (lf 69826572574767) (lf 3539303)) (node (lf 10920940892388331929608) (lf 1843417) (lf 8523833403) (lf 15436144742))) (node (node (node (lf 1433745) (lf 14227767348) (lf 1433745) (lf 1433745)) (lf 138001260044443) (lf 9445746396616225063072) (lf 3326221)) (node (node (lf 10330573011789929414664) (lf 15301640271) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 44535120453641) (lf 7449960491) (lf 3342663)) (node (lf 35736342700049) (lf 1008921229322190992) (lf 62129856716849) (lf 3211639)) (node (lf 1417261) (lf 1810525) (lf 208915598884956) (lf 647192)))) (node (node (node (node (lf 1204359) (lf 123155772080156) (lf 1204359) (lf 1204359)) (lf 12819226795) (lf 139103053766869) (lf 69826975096895)) (node (node (lf 14027071633) (lf 548928) (lf 14027071633) (lf 14027071633)) (lf 11732417495893935505438) (lf 130307766132933) (lf 3195163)) (node (node (lf 10477894764999764770828) (lf 139653010145376) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 1794243) (lf 68726792429645) (lf 3391829)) (node (lf 1017911383730471075) (lf 119311307530437) (lf 1007715) (lf 1105944))) (node (node (node (lf 1105927) (lf 15033172008) (lf 1105927) (lf 1105927)) (lf 132503030849709) (lf 69825498701855) (lf 17249067233)) (node (node (lf 15944596496403) (lf 1695939) (lf 15944596496403) (lf 15944596496403)) (lf 565315) (lf 131407277777095) (lf 3522857)) (node (lf 8117414157133615890572) (lf 14832738501) (lf 132507057627309) (lf 3473761)) (node (lf 1368103) (lf 122060287918278) (lf 17248887001) (lf 589831))) (node (node (node (lf 79791760605864921497911300) (lf 125355869110316) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1466519) (lf 12986944728738600517712) (lf 3326211)) (node (node (lf 116558232961156) (lf 1695816) (lf 116558232961156) (lf 116558232961156)) (lf 125908377247941) (lf 62129454227497) (lf 3277119)) (node (lf 14966579355) (lf 62127843418185) (lf 110620845065368920025317422) (lf 3309933)) (node (lf 10994736874783114616866) (lf 6241869907) (lf 16980599019) (lf 16912539772))) (node (node (node (lf 1695919) (lf 16107044916) (lf 1695919) (lf 1695919)) (lf 9224227824150619963546) (lf 6778806307) (lf 3260687)) (node (node (lf 32437673631771) (lf 16107044943) (lf 32437673631771) (lf 32437673631771)) (lf 99135754527527676485877828) (lf 16846266603) (lf 3457353)) (node (lf 87046200935750735069642768) (lf 5704933395) (lf 111225344864161882050265136) (lf 3187075)) (node (lf 1062946280693907596) (lf 51133398294557) (lf 141304224768237) (lf 15301640216)))) (node (node (node (node (lf 1597603) (lf 138548935098396) (lf 1597603) (lf 1597603)) (lf 1450033) (lf 139103322218709) (lf 14093884496544902398014)) (node (node (lf 1543675923) (lf 1695808) (lf 1543675923) (lf 1543675923)) (lf 17114325179) (lf 129757741859012) (lf 3391773)) (node (node (lf 121506572230805) (lf 139653278580836) (lf 121506572230805) (lf 121506572230805)) (lf 1679437) (lf 110016824868412175078228012) (lf 3539285)) (node (lf 3557138467) (lf 121510599237829) (lf 811059) (lf 1105960))) (node (node (node (lf 581639) (lf 16912449576) (lf 581639) (lf 581639)) (lf 3959857203) (lf 140202833862875) (lf 141304224686305)) (node (node (lf 46732801122323) (lf 15033983072) (lf 46732801122323) (lf 46732801122323)) (lf 1614019) (lf 1071984270166999206) (lf 3457325)) (node (lf 6375612447) (lf 8707854109071898083468) (lf 139104127393965) (lf 3228003)) (node (lf 11745419427) (lf 122059885166742) (lf 17181769944) (lf 1695879))) (node (node (node (lf 112711552868493) (lf 139649520484396) (lf 112711552868493) (lf 112711552868493)) (lf 104465551376534) (lf 12986944728738332016672) (lf 3482023)) (node (node (lf 1237139) (lf 15435874376) (lf 1237139) (lf 1237139)) (lf 1026937276964839618) (lf 15638257893) (lf 3408193)) (node (lf 35736342749213) (lf 62127843385361) (lf 140203907735727) (lf 3375473)) (node (lf 129204361732267) (lf 14967087323) (lf 17114816731) (lf 327704))) (node (node (node (lf 2214731789) (lf 12482797626) (lf 2214731789) (lf 2214731789)) (lf 139100906021037) (lf 15772459235) (lf 3522835)) (node (node (lf 10404368998033204142098) (lf 17046683727) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 99135754527527676485877768) (lf 16040943787) (lf 3195211)) (node (lf 88521290514576) (lf 14295916691) (lf 132507192107241) (lf 3416479)) (node (lf 3288719399) (lf 53332555767837) (lf 139105067049149) (lf 17046683672))))) (node (node (node (node (node (lf 286739) (lf 10469507100) (lf 286739) (lf 286739)) (lf 4228243495) (lf 51132995575837) (lf 1153060609606910140)) (node (node (lf 5436088337) (lf 116560715481146) (lf 5436088337) (lf 5436088337)) (lf 35738356244527) (lf 8634112179769926238370) (lf 3293463)) (node (node (lf 102814874558611) (lf 131955623329876) (lf 102814874558611) (lf 102814874558611)) (lf 12175328519692063703106) (lf 68727060930667) (lf 3457357)) (node (lf 319523) (lf 48933972369477) (lf 9445818464107210014896) (lf 3359103))) (node (node (node (lf 4630618117) (lf 524328) (lf 4630618117) (lf 4630618117)) (lf 62125695672361) (lf 139103053717709) (lf 1153061709118423230)) (node (node (lf 5570256915) (lf 16107044928) (lf 5570256915) (lf 5570256915)) (lf 1144019321196232862) (lf 61029808136231) (lf 3178789)) (node (node (lf 121508719730837) (lf 139654083887216) (lf 121508719730837) (lf 121508719730837)) (lf 6241755205) (lf 130307900350637) (lf 3244383)) (node (lf 3557105669) (lf 972894631594852500) (lf 2056371) (lf 12482723847))) (node (node (node (lf 13745036271621) (lf 11543273516) (lf 13745036271621) (lf 13745036271621)) (lf 1466531) (lf 140202699612319) (lf 3195139)) (node (node (lf 46732801155093) (lf 16107044931) (lf 46732801155093) (lf 46732801155093)) (lf 46734412161093) (lf 62129454243941) (lf 3424565)) (node (lf 6375596055) (lf 909391) (lf 69826572574827) (lf 3539301)) (node (lf 2751782921) (lf 53332287234073) (lf 8389615675) (lf 15301640199))) (node (node (node (lf 9961593105864873607174) (lf 589876) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11585104749883086422042) (lf 9445746397716005191840) (lf 3211529)) (node (node (lf 48930482233353) (lf 14228774996) (lf 48930482233353) (lf 48930482233353)) (lf 12027628456416746422278) (lf 7449976939) (lf 3547567)) (node (lf 53328528777241) (lf 123709085556881) (lf 9372026984762365821102) (lf 3506545)) (node (lf 837765199746654370) (lf 16846151899) (lf 2072701) (lf 548888)))) (node (node (node (node (lf 1204357) (lf 10469629980) (lf 1204357) (lf 1204357)) (lf 11879702695) (lf 105181121531399715726917660) (lf 2089087)) (node (node (lf 10805715081) (lf 131953878499386) (lf 10805715081) (lf 10805715081)) (lf 69823350956063) (lf 130307766132963) (lf 3473689)) (node (node (lf 981886983952621714) (lf 126458870415456) (lf 981886983952621714) (lf 981886983952621714)) (lf 1925325) (lf 62129722662989) (lf 3342673)) (node (lf 12013854883) (lf 12544182333624451366932) (lf 974947) (lf 3506559))) (node (node (node (lf 13221601413) (lf 647208) (lf 13221601413) (lf 13221601413)) (lf 62125695639569) (lf 8265136760400524181660) (lf 141304359002353)) (node (node (lf 12013707411) (lf 1597512) (lf 12013707411) (lf 12013707411)) (lf 1441187619047604256) (lf 108203214755541699262988326) (lf 3408169)) (node (lf 8117414157133615939732) (lf 6241755149) (lf 132507057823917) (lf 3375457)) (node (lf 6778429485) (lf 14967054535) (lf 137454121795762) (lf 1597447))) (node (node (node (lf 40133852274697) (lf 13892943916) (lf 40133852274697) (lf 40133852274697)) (lf 3557187605) (lf 53332690018337) (lf 3285391)) (node (node (lf 117108525670547) (lf 17046683715) (lf 117108525670547) (lf 117108525670547)) (lf 55530236715013) (lf 62129454243881) (lf 3359035)) (node (lf 12819112095) (lf 1958095) (lf 69826438324327) (lf 3359083)) (node (lf 1400875) (lf 15101272277) (lf 8255266875) (lf 16107044871))) (node (node (node (lf 1695889) (lf 15033172020) (lf 1695889) (lf 1695889)) (lf 7010609527555859234970) (lf 1859683) (lf 3162383)) (node (node (lf 10330573015638421454856) (lf 15302516836) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 48933703852101) (lf 7181459499) (lf 3375433)) (node (lf 53328528744465) (lf 1080978823360118928) (lf 62129722499121) (lf 3252619)) (node (lf 11068532859376786292748) (lf 53332555817045) (lf 1711436586065690716) (lf 1695768)))) (node (node (node (node (lf 1335431) (lf 125354795368476) (lf 1335431) (lf 1335431)) (lf 12819226791) (lf 121510733455517) (lf 69826438225983)) (node (node (lf 14027202705) (lf 1597504) (lf 14027202705) (lf 14027202705)) (lf 11732696719070832476190) (lf 1062977070778040516) (lf 3244315)) (node (node (lf 10478164982626875818004) (lf 126459138850916) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1925315) (lf 68726792429613) (lf 3424597)) (node (lf 3020234787) (lf 121510330785989) (lf 1007699) (lf 10469212167))) (node (node (node (lf 73735) (lf 15301640232) (lf 73735) (lf 73735)) (lf 132503030833297) (lf 12913153249393756454942) (lf 141304358904033)) (node (node (lf 29138736029715) (lf 14227767363) (lf 29138736029715) (lf 29138736029715)) (lf 581699) (lf 128108608413863) (lf 3195179)) (node (lf 2214846491) (lf 15906480325) (lf 139104127590605) (lf 3490145)) (node (lf 56628003282983) (lf 122060287918230) (lf 2105577) (lf 1105992))) (node (node (node (lf 9887797112474236461060) (lf 126455380754476) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1564839) (lf 106389051217826615441096736) (lf 3350935)) (node (node (lf 1237015) (lf 14227767368) (lf 1237015) (lf 1237015)) (lf 117111747289221) (lf 57731139051561) (lf 3309887)) (node (lf 14966841503) (lf 62128917192781) (lf 132507192090855) (lf 3342701)) (node (lf 10994736881380184383522) (lf 6241869851) (lf 16980599003) (lf 17046683655))) (node (node (node (lf 927837191354318982) (lf 16912449588) (lf 927837191354318982) (lf 927837191354318982)) (lf 9224218816401005428890) (lf 7181492323) (lf 3293455)) (node (node (lf 50031738724379) (lf 16107823216) (lf 50031738724379) (lf 50031738724379)) (lf 99135164195684672269221896) (lf 15906726059) (lf 3490121)) (node (lf 87046201075363972919820304) (lf 12470404363979179180050) (lf 13577312605488510795824) (lf 3219847)) (node (lf 8707709976289488486540) (lf 68725718605853) (lf 141304224768221) (lf 15435874328)))) (node (node (node (node (lf 873787397950718084) (lf 139648446742556) (lf 873787397950718084) (lf 873787397950718084)) (lf 35737416622121) (lf 123709890928797) (lf 14093884496544365527102)) (node (node (lf 1812111379) (lf 14227767360) (lf 1812111379) (lf 1812111379)) (lf 140200551866543) (lf 129757943210180) (lf 3490077)) (node (node (lf 103914654638229) (lf 131956831289446) (lf 103914654638229) (lf 103914654638229)) (lf 5436448837) (lf 132507057873125) (lf 3359067)) (node (lf 6778429475) (lf 119311307415701) (lf 679987) (lf 11543085063))) (node (node (node (lf 1237127) (lf 17046683688) (lf 1237127) (lf 1237127)) (lf 3557187619) (lf 17114603743) (lf 17248952545)) (node (node (lf 29139004497941) (lf 15301640259) (lf 29139004497941) (lf 29139004497941)) (lf 1630403) (lf 1044962122311188646) (lf 3457327)) (node (lf 2080595991) (lf 1695823) (lf 9298240007368016167116) (lf 3391845)) (node (lf 15503515811) (lf 1777753) (lf 2056315) (lf 14227767303))) (node (node (node (lf 95118293049477) (lf 12482723892) (lf 95118293049477) (lf 95118293049477)) (lf 1531963) (lf 12986944727638820388896) (lf 3514795)) (node (node (lf 1302679) (lf 16107044936) (lf 1302679) (lf 1302679)) (lf 954875284410613892) (lf 16175145191) (lf 3440961)) (node (lf 35736342749209) (lf 62128917192721) (lf 140203773485287) (lf 3408241)) (node (lf 102815948431523) (lf 14832853203) (lf 17114816699) (lf 11543085080))) (node (node (node (lf 3288473613) (lf 13087752250) (lf 3288473613) (lf 3288473613)) (lf 139100906021021) (lf 15369789603) (lf 3178773)) (node (node (lf 10404369013426501148690) (lf 17047347326) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 99135754527527676485861384) (lf 15772442795) (lf 3244363)) (node (lf 123156108132508) (lf 1794259) (lf 141303419363565) (lf 3441021)) (node (lf 4228259887) (lf 68725987057741) (lf 141304224653533) (lf 10469310492))))) (node (node (node (node (node (lf 548883) (lf 10469531676) (lf 548883) (lf 548883)) (lf 7449600047) (lf 68725718556701) (lf 1153060609606779068)) (node (node (lf 5436219409) (lf 123157785346106) (lf 5436219409) (lf 5436219409)) (lf 35738356244511) (lf 1876069) (lf 3375385)) (node (node (lf 120407060603027) (lf 138552693194836) (lf 120407060603027) (lf 120407060603027)) (lf 1695949) (lf 68726792478821) (lf 3490125)) (node (lf 352291) (lf 51132995510293) (lf 9445818464107209818288) (lf 3383707))) (node (node (node (lf 172037) (lf 548904) (lf 172037) (lf 172037)) (lf 62126769446957) (lf 121510330736797) (lf 1153061708313116862)) (node (node (lf 82814444134824463330082835) (lf 16912449600) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1441187619047604256) (lf 65427854647335) (lf 3211559)) (node (node (lf 121508719730829) (lf 139654889193596) (lf 121508719730829) (lf 121508719730829)) (lf 7315497029) (lf 139104127639725) (lf 3277151)) (node (lf 6778429481) (lf 990909030104334484) (lf 1859795) (lf 12483354682))) (node (node (node (lf 22541666164741) (lf 13087637548) (lf 22541666164741) (lf 22541666164741)) (lf 1466515) (lf 17114587295) (lf 3227907)) (node (node (lf 46732801187861) (lf 16107724912) (lf 46732801187861) (lf 46732801187861)) (lf 55530505183301) (lf 57731273498697) (lf 3473717)) (node (lf 6375858207) (lf 1712335) (lf 69826572574823) (lf 3359079)) (node (lf 26940786663433) (lf 15101272277) (lf 8523833451) (lf 15301927012))) (node (node (node (lf 1187975) (lf 647220) (lf 1187975) (lf 1187975)) (lf 105016045559979) (lf 9445746397716005126304) (lf 3178765)) (node (node (lf 10330320810210796666888) (lf 15033172047) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12027736546106338197510) (lf 7315742819) (lf 3178821)) (node (lf 35736342732817) (lf 132505178579089) (lf 9372026984762097385646) (lf 3539313)) (node (lf 1053937981860438178) (lf 14967070875) (lf 1711436586065690716) (lf 1597464)))) (node (node (node (node (lf 1335429) (lf 13892812828) (lf 1335429) (lf 1335429)) (lf 12819243183) (lf 123709890978005) (lf 69826975227999)) (node (node (lf 14026940553) (lf 138550948364346) (lf 14026940553) (lf 14026940553)) (lf 69823216705583) (lf 128108474425541) (lf 3490073)) (node (node (lf 1286173) (lf 131956428636256) (lf 1286173) (lf 1286173)) (lf 1794255) (lf 68727060930637) (lf 3227987)) (node (lf 12013887651) (lf 12544200348022960848916) (lf 974931) (lf 3539327))) (node (node (node (lf 13221666949) (lf 1695784) (lf 13221666949) (lf 13221666949)) (lf 62126769446929) (lf 1826911) (lf 141304359002337)) (node (node (lf 7748434236364146507923) (lf 1695811) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 175926222913568) (lf 108203214782563847118569510) (lf 3424553)) (node (lf 8117414157133615939724) (lf 100344827939109294114897932) (lf 139104396091597) (lf 3408225)) (node (lf 6778429445) (lf 14967054487) (lf 8523800679) (lf 1105987))) (node (node (node (lf 40134926016521) (lf 116559775957036) (lf 40134926016521) (lf 40134926016521)) (lf 169328347856916) (lf 53332689952801) (lf 3293443)) (node (node (lf 117108525670533) (lf 17047249022) (lf 117108525670533) (lf 117108525670533)) (lf 55531042086981) (lf 57731273269289) (lf 3522875)) (node (lf 14966595743) (lf 1712209) (lf 69826438324271) (lf 3391851)) (node (lf 32438747504683) (lf 1794139) (lf 8255135803) (lf 16107233392))) (node (node (node (lf 1302663) (lf 15301640244) (lf 1302663) (lf 1302663)) (lf 9224227824150620029098) (lf 6913040483) (lf 3211535)) (node (node (lf 10330573015638421438472) (lf 15435874383) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 44535120437257) (lf 109412288176133265261609002) (lf 3408201)) (node (lf 53330676293657) (lf 1728595) (lf 13577312605488510992464) (lf 3309943)) (node (lf 846773498580123788) (lf 68725987057755) (lf 1711436586065690716) (lf 14227767320)))) (node (node (node (node (lf 1335443) (lf 126454307012636) (lf 1335443) (lf 1335443)) (lf 16040452263) (lf 139103053766813) (lf 14093884496544902529118)) (node (node (lf 7674638256168252833928) (lf 589888) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819325103) (lf 129757943210210) (lf 3277083)) (node (node (lf 10478164980977407000588) (lf 131956697071716) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1925339) (lf 110016382146554406048989228) (lf 3473749)) (node (lf 3557105699) (lf 121510330785941) (lf 1007667) (lf 10470088732))) (node (node (node (lf 188423) (lf 15435874344) (lf 188423) (lf 188423)) (lf 131953275027600) (lf 12913288357382577569822) (lf 17249050865)) (node (node (lf 46730922074131) (lf 14228676692) (lf 46730922074131) (lf 46730922074131)) (lf 680003) (lf 127008828350631) (lf 3244331)) (node (lf 2214846487) (lf 13758931085) (lf 139104127590573) (lf 3514795)) (node (lf 10846892702916925472774) (lf 118761350283414) (lf 2105561) (lf 1695751))) (node (node (node (lf 9887797121270329483268) (lf 131952938975276) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1564823) (lf 12986944728738600517664) (lf 3416479)) (node (node (lf 1252017190627065862) (lf 15033172040) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 125907840311429) (lf 62129453998121) (lf 3350935)) (node (lf 1318945) (lf 62127843418129) (lf 140203907735787) (lf 3211631)) (node (lf 96218878664867) (lf 6376087579) (lf 16980598971) (lf 17046757502))) (node (node (node (lf 1187857) (lf 17046683700) (lf 1187857) (lf 1187857)) (lf 9224227823600260169882) (lf 106993846205060452603936802) (lf 3326223)) (node (node (lf 50031738707987) (lf 16912449615) (lf 50031738707987) (lf 50031738707987)) (lf 99135754491495030974873608) (lf 16040943843) (lf 3539273)) (node (lf 123705863954589) (lf 1745107) (lf 13577312605488242360368) (lf 3375485)) (node (lf 1062952877763674252) (lf 53332555767885) (lf 141304224768189) (lf 16107044888)))) (node (node (node (node (lf 73733) (lf 11543085096) (lf 73733) (lf 73733)) (lf 62125695688745) (lf 139103322218701) (lf 14093884494345342271550)) (node (node (lf 5570207763) (lf 15033172032) (lf 5570207763) (lf 5570207763)) (lf 140200551866527) (lf 1892455) (lf 3522845)) (node (node (lf 121506840682637) (lf 138553901154406) (lf 121506840682637) (lf 121506840682637)) (lf 6241787981) (lf 139104396091627) (lf 3244381)) (node (lf 3557138473) (lf 121510330671253) (lf 13651140118577370775602) (lf 11543830572))) (node (node (node (lf 1368199) (lf 11543150636) (lf 1368199) (lf 1368199)) (lf 3557187603) (lf 15101321375) (lf 1157564759124345056)) (node (node (lf 46731190542357) (lf 15302418532) (lf 46731190542357) (lf 46731190542357)) (lf 1728707) (lf 1071984270166769830) (lf 3178801)) (node (lf 4228112411) (lf 663631) (lf 8855504637150434525356) (lf 3424613)) (node (lf 15503581351) (lf 53332287332425) (lf 8523849851) (lf 14228185172))) (node (node (node (lf 112711552966797) (lf 524340) (lf 112711552966797) (lf 112711552966797)) (lf 11585104751532957909034) (lf 141302345490653) (lf 3547567)) (node (node (lf 48930482233367) (lf 16912449608) (lf 48930482233367) (lf 48930482233367)) (lf 1026932878448541828) (lf 16175145189) (lf 3473729)) (node (lf 53328528793625) (lf 101553310987325458780586000) (lf 140203773485231) (lf 3441009)) (node (lf 129204227498147) (lf 16846135515) (lf 16846250171) (lf 426008))) (node (node (node (lf 2214731785) (lf 12482838586) (lf 2214731785) (lf 2214731785)) (lf 139100905906333) (lf 15772475619) (lf 3211543)) (node (node (lf 87421711769747) (lf 123159530176596) (lf 87421711769747) (lf 87421711769747)) (lf 745549) (lf 16846250155) (lf 3260747)) (node (lf 123156108132496) (lf 1728659) (lf 132507192107217) (lf 3473789)) (node (lf 7449485359) (lf 53332555702301) (lf 141304224653501) (lf 94568469331996))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13087506460) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 91277957943850287122169894) (lf 68725718491165) (lf 1139548160517701820)) (node (node (lf 10805715085) (lf 125356808634426) (lf 10805715085) (lf 10805715085)) (lf 69823350956091) (lf 7315693637) (lf 3408153)) (node (node (lf 120409073885339) (lf 139652204838996) (lf 120409073885339) (lf 120409073885339)) (lf 1679555) (lf 68726792478765) (lf 3178833)) (node (lf 6644129827) (lf 12544200349672429731908) (lf 9445818463007429755056) (lf 3408255))) (node (node (node (lf 565253) (lf 1597480) (lf 565253) (lf 565253)) (lf 35737416572945) (lf 139103053717661) (lf 1148555359906676926)) (node (node (lf 10134659219) (lf 17046683712) (lf 10134659219) (lf 10134659219)) (lf 175926223028272) (lf 108203214782563847118798918) (lf 3227943)) (node (lf 6936696433977169445004) (lf 5167947789) (lf 139104396091621) (lf 3318163)) (node (lf 6778331141) (lf 990910679573102740) (lf 1859763) (lf 524295))) (node (node (node (lf 40133852209157) (lf 11543314476) (lf 40133852209157) (lf 40133852209157)) (lf 12550824099) (lf 9371954918371161129118) (lf 3252619)) (node (node (lf 46732801122309) (lf 16912449603) (lf 46732801122309) (lf 46732801122309)) (lf 55531042054213) (lf 57731273498665) (lf 3506485)) (node (lf 10805829787) (lf 1695943) (lf 62129856897071) (lf 3408231)) (node (lf 3288670217) (lf 1777877) (lf 8523833435) (lf 15435874311))) (node (node (node (lf 1302673) (lf 1695796) (lf 1302673) (lf 1302673)) (lf 105015911211163) (lf 9445746397715736690848) (lf 3195149)) (node (node (lf 10330573015638421454868) (lf 15034081376) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1035941177349128326) (lf 7315742763) (lf 3342661)) (node (lf 53330676293661) (lf 132506252353681) (lf 1974385) (lf 3359091)) (node (lf 1053944579064422562) (lf 9224371956933029675162) (lf 208915598884972) (lf 589848)))) (node (node (node (node (lf 1597573) (lf 116558702215196) (lf 1597573) (lf 1597573)) (lf 11745452199) (lf 139103322218715) (lf 69826975227967)) (node (node (lf 11879587985) (lf 139650460008506) (lf 11879587985) (lf 11879587985)) (lf 69823216705567) (lf 130307497681093) (lf 3522841)) (node (node (lf 51129237069845) (lf 138553498501216) (lf 51129237069845) (lf 51129237069845)) (lf 1925327) (lf 68727060930605) (lf 3342675)) (node (lf 15235113123) (lf 12544200349672429617172) (lf 974899) (lf 196615))) (node (node (node (lf 882786900221427845) (lf 14227767336) (lf 882786900221427845) (lf 882786900221427845)) (lf 91882494582086001678942224) (lf 69825498701915) (lf 17249067249)) (node (node (lf 1220629) (lf 1597519) (lf 1220629) (lf 1220629)) (lf 1597507) (lf 128108608643271) (lf 3457321)) (node (lf 8117414155484147122316) (lf 14027432133) (lf 139104396091565) (lf 3440993)) (node (lf 10773348923201055637508) (lf 14967005383) (lf 205617131085926) (lf 1597575))) (node (node (node (lf 40134926082057) (lf 123156845821996) (lf 40134926082057) (lf 40134926082057)) (lf 1466535) (lf 53332555735073) (lf 3318163)) (node (node (lf 85771907383428) (lf 647240) (lf 85771907383428) (lf 85771907383428)) (lf 97926681079912863791333380) (lf 62129454227529) (lf 3244351)) (node (lf 12819095707) (lf 53331750395977) (lf 69826438291503) (lf 3195245)) (node (lf 10994520702001000833058) (lf 6376104027) (lf 17114833147) (lf 16912449543))) (node (node (node (lf 1695903) (lf 15435874356) (lf 1695903) (lf 1695903)) (lf 9224227824150620029082) (lf 7181475939) (lf 3244303)) (node (node (lf 1269787) (lf 15436734566) (lf 1269787) (lf 1269787)) (lf 48933703852041) (lf 16040960235) (lf 3424585)) (node (lf 53330676293649) (lf 6107603027) (lf 13577312605488510992432) (lf 3449251)) (node (lf 1062952877965025450) (lf 68725718605909) (lf 208915598770268) (lf 15033171992)))) (node (node (node (node (lf 1597587) (lf 131951865233436) (lf 1597587) (lf 1597587)) (lf 16040583343) (lf 123709890928845) (lf 14093884496544902529086)) (node (node (lf 1204243) (lf 647232) (lf 1204243) (lf 1204243)) (lf 12819325087) (lf 127558718603460) (lf 3326235)) (node (node (lf 10478164982626875768844) (lf 138553766936676) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1053962173398220994) (lf 110016824881924623630434348) (lf 3490133)) (node (lf 6778331171) (lf 117112149942421) (lf 811091) (lf 327687))) (node (node (node (lf 319495) (lf 16107044904) (lf 319495) (lf 319495)) (lf 1466419) (lf 15101321435) (lf 17249050849)) (node (node (lf 29139004465171) (lf 15033172035) (lf 29139004465171) (lf 29139004465171)) (lf 811075) (lf 1071984270166999238) (lf 3309867)) (node (lf 4228128799) (lf 15906611405) (lf 130307497500845) (lf 3539297)) (node (lf 10847144907794593103878) (lf 122060287819926) (lf 1908953) (lf 1105999))) (node (node (node (lf 95118293082253) (lf 138550008840236) (lf 95118293082253) (lf 95118293082253)) (lf 1368215) (lf 12986944728738600452128) (lf 3449251)) (node (node (lf 10671546515) (lf 15301640264) (lf 10671546515) (lf 10671546515)) (lf 125908377182341) (lf 132506789404901) (lf 3375425)) (node (lf 18144022470681) (lf 62128917192777) (lf 140203907735783) (lf 3285391)) (node (lf 102816082665643) (lf 104576584825608357357961242) (lf 17114816747) (lf 10469212184))) (node (node (node (lf 1140957193) (lf 12482773050) (lf 1140957193) (lf 1140957193)) (lf 103916399599773) (lf 15504023779) (lf 3358995)) (node (node (lf 10404224882845128286226) (lf 16913129596) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 99135754527523827993837576) (lf 16846282987) (lf 3162443)) (node (lf 123705863938193) (lf 14698586323) (lf 13577312604388730732592) (lf 3391869)) (node (lf 1062952877965025420) (lf 68725987057749) (lf 139105067180221) (lf 16912449560)))) (node (node (node (node (lf 4630585349) (lf 426024) (lf 4630585349) (lf 4630585349)) (lf 62126769446959) (lf 123709890863261) (lf 1153061709118554334)) (node (node (lf 1812127763) (lf 15301640256) (lf 1812127763) (lf 1812127763)) (lf 17114325167) (lf 61029808365607) (lf 3178785)) (node (node (lf 121508719763613) (lf 139653412798566) (lf 121508719763613) (lf 121508719763613)) (lf 7315529805) (lf 132507057873069) (lf 3277149)) (node (lf 3020234757) (lf 990910679573217476) (lf 2056419) (lf 425991))) (node (node (node (lf 1630343) (lf 102266124582956) (lf 1630343) (lf 1630343)) (lf 3959840803) (lf 140202833862815) (lf 3162371)) (node (node (lf 29138736029701) (lf 15435874371) (lf 29138736029701) (lf 29138736029701)) (lf 1859779) (lf 1071983720075411622) (lf 3375413)) (node (lf 6375596059) (lf 647239) (lf 1957999) (lf 3457381)) (node (lf 1035923583015338118) (lf 53332287332377) (lf 8389615723) (lf 15033171975))) (node (node (node (lf 253969) (lf 548916) (lf 253969) (lf 253969)) (lf 11585104751532957909018) (lf 9445746397716005191888) (lf 3383707)) (node (node (lf 18143619751945) (lf 17046683720) (lf 18143619751945) (lf 18143619751945)) (lf 1026937276495052932) (lf 131957033582820) (lf 3506497)) (node (lf 53330676293663) (lf 101553901283135817486237712) (lf 140203773452463) (lf 3457393)) (node (lf 129205167038635) (lf 14832853147) (lf 16846119099) (lf 12482723864))) (node (node (node (lf 3288473609) (lf 12482895930) (lf 3288473609) (lf 3288473609)) (lf 103916332482716) (lf 15504007331) (lf 3227927)) (node (node (lf 102815008792731) (lf 125358553464916) (lf 102815008792731) (lf 102815008792731)) (lf 876621) (lf 9224444023324234498218) (lf 3293515)) (node (lf 123156108116112) (lf 14698569875) (lf 132507057856721) (lf 3506557)) (node (lf 4228243499) (lf 68725987057693) (lf 139104127525053) (lf 10469408796))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x116a493c225054d 0x6a1fec35307fa 0x5d403943138626 0x1dc435e492982ee) (w 0x1de436046bd8cd6 0x24b62e185e69257 0x180232bc6570d85 0x1dac37d492f8832)) (q (w 0x24c600383030c8a 0x24ce207841d062d 0x9fa49ac7790e21 0x108c18b49378532) (w 0x197437049398822 0x24ee1bd83b88dc3 0x191249ec7610e7d 0x191e00386458c8e))) (q (q (w 0x18c32187730cd9 0x1dbc36d493f800e 0x250e3c287449283 0x1b644a2c7790eed) (w 0x252615485e9128f 0xaa24a5c7790db1 0x5b44a4494d928e 0x253e11c824c9293)) (q (w 0x1dea38bc65b0e2d 0x254e12689518cae 0x12524aac2390bda 0x256626e89578a56) (w 0x1ca4adc3ff08a9 0x194c33a495d80ae 0x19d6374865380c6 0x1982374c05703ed)))) (q (q (q (w 0x18c028866b0ee2 0x16763b3859c8cc3 0x1b1a3b3c4050bd1 0x14042f3495f8e2e) (w 0x258e3bc868692c3 0xdd41d849658d82 0x1b2632e86c892cf 0x1e1436b4969849a)) (q (w 0x25b61bb85aa92d7 0x16aa4b7c4270c0d 0x584156497186ea 0x25d63a284a892e7) (w 0x1e0a4bbc5d50b55 0x59c22a49798f0a 0x25ac3c1497b87f2 0x1d624b5c6170f07))) (q (q (w 0x15bc30a897d92f2 0x26064a2875a92ff 0x1cb24c1c3750769 0x1dde3bb89858ef2) (w 0x1cd4399498788aa 0x11544c4c6df0e67 0x26361e383a29317 0xe824c7c9470559)) (q (w 0xf1c1d049918832 0x265621386049327 0x16e24c8c3cb1321 0x106c1d0499789ba) (w 0x19b43b986f89333 0x1d624cdc0630606 0x544084499d8f0a 0x26864bc872a933f))))) (q (q (q (q (w 0xa9a4d1c4d90b71 0x18c448349a592d6 0x1e9400d49a791fa 0x1dbc39e487b90f6) (w 0x26a61bc80ac8e7b 0x26ae3de88e300e5 0x6a4d6c5a5073d 0x252c34c48b5916a)) (q (w 0x1ace3b986b29297 0x180a4d7c92b0db1 0x261438849b18a6a 0x1dcc348498588b6) (w 0x45a4d9c67d0d23 0x193c34149b587fe 0x1a0e1bb83a08c9f 0x1cea4dbc52f0c05))) (q (q (w 0x1d8435c473b8ef2 0x1a7632e869c8d73 0x17a24dcc7610ef9 0x170c2f449bb8b26) (w 0x16f428985e6937b 0x27062ed8274937f 0x18024e1c5570c41 0x248c4e2c5cf0a6a)) (q (w 0x173c30049c79242 0xccc19886009393 0x11a40a681789397 0xfa430049cd88be) (w 0x1de434c49cf8a02 0x274629a84948d33 0xab24e9c4770925 0x84403949d5935e)))) (q (q (q (w 0x276631485b893af 0xc5a3a2c99d0e89 0x276e2e8899d8ba6 0x275a4eec27b0c09) (w 0x275e13782730296 0xdd41d049df828e 0x76c13949e1884e 0x279621d862293c7)) (q (w 0xa7403949e78c5a 0x18a4302429b8536 0x196e32d869a853b 0xc0a34dc29504d9) (w 0x15142b649e98df2 0xdbc1f7838c93d7 0x1a6e0eb869a93db 0x27be07f829704dd))) (q (q (w 0x17a24f8c69b00e6 0x18e44db49f38b2a 0x1c4e3b7871293eb 0x165430c49f78ef6) (w 0x172412e49f98b1e 0x18742c4861a93f7 0x9342cd838a8c37 0x111a30ec0c30782)) (q (w 0x5fa4fec15107ca 0x26720bdc17b00ce 0x1824302851d0a5a 0x26763b7877a82ff) (w 0x15da4ffc5bd0bcd 0x190a500c22d06b6 0x1bdc1814a038ee6 0x173c4e146418c82)))))) (q (q (q (q (q (w 0x270e2cf86208def 0x146c502c4790925 0x28261bb839e940f 0x282e21b837b0761) (w 0x28362aa851d0b01 0x19ea507c2d1073d 0x1c064863f0ee2 0x19c43ab86d08193)) (q (w 0x1b4603182930cf7 0x179a508c3df0211 0x276a509c16d131e 0x5fe0bf86030662) (w 0x26962ca858f1349 0xbe250ac947054d 0x7d250bc4d506ae 0x1a2250cc27903be))) (q (q (w 0x24cc3004a1b9282 0x1a32499c59f08f2 0x1740fb468d8e6a 0xc0c32586fc943b) (w 0x126237ec71f0c97 0x14e43044a1f85a2 0x288e061838a9443 0x14e448c81ab10b1)) (q (w 0x5540964a258a66 0x86413182ad01de 0x1740fa81f70396 0x28944ed4a2784fa) (w 0x28962e788cd11f6 0x1fe2514c0c30ff1 0x13c0764a2b82c2 0x1fe4517c3c1145b)))) (q (q (q (w 0x1b64513881b1456 0x197c32a86cb0d0e 0x28a412686bf0d82 0x20ec0ce8859114e) (w 0x167c24c833111be 0x233447d89db0b76 0x21d42ea888f0472 0xf242dc46558b9e)) (q (w 0x1b06160838e8cbf 0xe3a513c1631459 0x20ea514c3bd058e 0x1954515c919034a) (w 0x28a232ac5cf10ea 0x5b40734a2d87f2 0x289432a4a31877e 0x122232ac5cf10ea))) (q (q (w 0x258c3884a2588da 0xa8e03482a292c7 0xc0a519c1610551 0xd5c22d46fb8df6) (w 0x28de4a086ee946b 0xd5c0b682fb0556 0x25064a086ac9473 0x289a51dc6371221)) (q (w 0x135c24a4a3d817a 0x1ab63b786ac947f 0x18c38387710cd5 0x196632c86ae9483) (w 0xe7a357c05d03e9 0x290e2d08469065e 0x16e2522c16d1221 0x69443a4a47878e))))) (q (q (q (q (w 0x292e49586ec9493 0x1684526c3c7073d 0x195448385d11272 0x24e62e788cd11f6) (w 0x24e41688a491231 0x241c46688fb13b6 0x18a49cc5cf0caa 0x24e441d466d8cda)) (q (w 0x197434749398b9e 0x1a263b786888cbb 0x289a347c5090bcd 0xf0c51a49db8786) (w 0x1cfe4dc873e944f 0x15da35ec6bd00c5 0x293e2f389b99302 0xe22528c1b10391))) (q (q (w 0x166c1c449f793ee 0x13c1ab82fa94a7 0x28961638a2494ab 0x1c4417b87790dd9) (w 0x295e2c983888e23 0x116a52cc3f70711 0x14043034a5b8e5e 0x3b44b2824c94bb)) (q (w 0x298650d82ac94bf 0x30c52f4a6381d6 0x25940724a65877e 0xdd41d14965849a) (w 0x1c06380830294cf 0x17a2534c0bb14bd 0x257c1c44a6b87fe 0x1aa2537c24d14db)))) (q (q (q (w 0xf241d94a719286 0x29d623f85aa94e7 0x1a53bc557096d 0x186231fc7710c7e) (w 0x10b41d94a798b7a 0x17a253ec0d314f7 0x29da361c6c3133a 0x1b0c126499d88ee)) (q (w 0x163c2c68a6e8d87 0x2a0623b84b694ff 0xe1a541c3570aed 0x1ca542c5e90b26) (w 0x20ca543c29f0542 0xec2544c1ab033a 0x185a1edc3db07b2 0x1e144ba4a8b8a7e))) (q (q (w 0xf741ef826e92eb 0x2a360d2885087bf 0x9ae13885a304d5 0x9c62ab89c314ed) (w 0x18a338c7570ce1 0x16f42f4467b8cf6 0x2a3e29f85749387 0x1882548c0c50d85)) (q (w 0x1dc434f4a938ab6 0x188234fc0630cd6 0x126a54ac5dd09de 0x2a661608a978a56) (w 0x1fc254dc1a51229 0x2a7e3ec8a9d834a 0x9b2550c5550c41 0x904551c5dd03be))))))) (q (q (q (q (q (q (w 0x90413b8aa2954b 0x27de4fb85e8954f 0x2aa601d803d04b1 0x188a529ca530499) (w 0xec2555c3dd07b2 0x1dcc3aa4aad885a 0x154618185510df2 0x191600386450d25)) (q (w 0x7740c846f981f2 0x2abe2ee826c8eab 0x24fa558c1db04d9 0x3e41314ab38172) (w 0x8cc1188072956b 0x16763c2859c956f 0x227c55cc1a51045 0x2af623d81909577))) (q (q (w 0x1b32365c7850d95 0x10b431346cd8dc6 0x2b060ee81ee957f 0x1a561c0d30769) (w 0x19ec14846438c86 0x18542b781450456 0xa4630b856f043a 0x8f411d81a30c8d)) (q (w 0x2b162ed86268cf7 0x19f2548c4051521 0x18a501c0071406 0x138c30a46718ce2) (w 0x2b2621d8462958f 0x12a2565ca570bd1 0x27f2566c54508da 0xaec17349fd8692)))) (q (q (q (w 0x120e15f848285cf 0x158a2b2c34b0ac9 0xae416f45638696 0xb7615c82dc85bf) (w 0x111a16cc2b905b1 0xd2c2b044478692 0xf601e81be8ac3 0xdaa0dfc34506d1)) (q (w 0xae416d4369868a 0xdae14c8ac485b7 0xd7206ac03501a9 0xe4171435d867a) (w 0xb9601c82e485c7 0x10ca028c03300a1 0xd0421a44338682 0xb3e15882ce886b))) (q (q (w 0x11d21afc33d06bd 0xad41b94475856e 0x6d601b81b486e7 0x1a6a0dbc037036d) (w 0x18ac506469b8482 0x28662928a18941b 0x290a499c2bf1265 0xcc3304a43882e)) (q (w 0x277e03789de8cc3 0x28f20bfc2b902fd 0xd0c2a84a3d877a 0x27c612089f08aa3) (w 0x1a328c651000d 0x193400346498c92 0x19363378062800f 0x18a335c66b00c5))))) (q (q (q (q (w 0x19dc05240638ce6 0x29633c80a48cdf 0xc0a103c6bb040d 0x1c1419643038dfe) (w 0xcb6381832c8ce7 0xdca33bc70f06e5 0x1c6c1eb43738e1a 0x11d639c847487af)) (q (w 0x13b233cc74d09d9 0x1da42d744ed8e96 0x16be3b685ae8d77 0xf5a337c7850cdd) (w 0x1e1427643d78f0a 0x1bc63b086f089db 0x81a37fc7610ebd 0x1d8419642078ec2))) (q (q (w 0x1bce39a86f2865b 0x19e2339c7350ce5 0x1dbc37746798ef2 0x1ac637186b08ddf) (w 0x19aa052c6e30149 0x1dcc333466b8ee2 0x1b8e3b9874e8ccf 0x27a2321c7730c85)) (q (w 0x1dac33f47038ee6 0x1a9e3b586a68cff 0x11d21b9c76b06e5 0x1d5c32444758ed6) (w 0x1e39380068c93 0xc0a031c72700c5 0x1b5433443038e4e 0x1a5e36a86968cd3)))) (q (q (q (w 0x6a328c6d50ca1 0xae400d42bf857e 0xc1e183801a8573 0x6a15ec2bd0035) (w 0xaec00d42af855e 0xc46188801a8577 0x6a36ac7ab0035 0x22c400d4705915e)) (q (w 0x1c3e455801a8e1b 0x6a38dc8450035 0x233400d4727904e 0x1ce645e801a8e6b) (w 0x6a3a5c8070035 0x218400d474d9182 0x1d5e449801a8e9f 0x6a3afc7e50035))) (q (q (w 0x22e400d47619192 0x6e462801a8ed3 0xc5a00bc017062d 0x6418b400f801e) (w 0xc5e3d783168033 0xb92171c2b305c5 0xcfc17142e58566 0xb9619f82e485c7)) (q (w 0xb9a386c7b90e19 0x1eb415742e7868e 0xaee01f82ba855f 0x1c12018c0310da9) (w 0x1ee418b46d58f6e 0x1c163d9870e862f 0x1c9a387c79d0e35 0x1f5439a471b8f32)))))) (q (q (q (q (q (w 0x1cd63e287388e4f 0x1d3239cc7950e95 0x1ef445a474b8f92 0x1d3e3d0874e8e9b) (w 0x1d7a3abc7a90ead 0x1f443b0475f8f22 0x1da63e087688ec3 0x277a00dc7cd0035)) (q (w 0x9dc4f8476b80da 0x77c00b87568edb 0x77c007889903b6 0x14440d7476f9132) (w 0x18fc32386a30df6 0x76c3868072835f 0xae41d246a383ae 0x1dc600b874c8e1b))) (q (q (w 0x1dce3fd81a51025 0xe8a3bcc5a90749 0x91c13947858b42 0x20cc28488368f2b) (w 0xa642ed826c8f3b 0xa5c13547ab8482 0x8f432347ad81fe 0x91c18847af8476)) (q (w 0xa644e047b78492 0x11e42d547bd8482 0x1f362ef83e68f8b 0x1f961248aa3002d) (w 0x201e0ed8aaf0031 0x14ee16b853b03ed 0xabe15786d5127d 0x1b562ad847d09fd)))) (q (q (q (w 0x266a374c2770dd1 0x24fa413c21f0a06 0x211645b88e50f7e 0x24fa430c5a10741) (w 0x44a449c82b104a 0x12da455c3ff02ce 0x136c2dc48af8ab6 0x3b245ac6351163)) (q (w 0x19d417248b99436 0x1a2452d42e5867e 0x58c4ed88bd86ae 0x225444e88a307f2) (w 0x230605e86370c6a 0x188a462c6371139 0x233614088c9885a 0x14e43b8c0190ee1))) (q (q (w 0x181430485d10ba6 0x13c1e18a16927f 0x6400b87389383 0x27a60278a1693bf) (w 0x27c600c801710f5 0x18242e885d30a72 0x5c3af4a5b8c0a 0x22f451e4aa38032)) (q (w 0x22f60b183f9077e 0x116a562c221054d 0xd5c51782fb070a 0xe161df804f09aa) (w 0x2b3e00b80190e1d 0x248a568c16d0709 0xd342bf85770876 0x1304280846908c6))))) (q (q (q (q (w 0x1bbc39983848aff 0x174c29c800e870b 0x2b4e30286090ba2 0x2b5600386b703a1) (w 0x296a56bc3531335 0x28dc17d4a5b95a6 0x2b6e2cf861e95b3 0x13c11484d51471)) (q (w 0x2b76061824c9473 0x296a56fc19d0fb5 0xfd422d4a5b9102 0x6400b874e95c3) (w 0x5c007875695c7 0x3c3a74ae58032 0x174c573c019002e 0x1824302851d0a5a))) (q (q (w 0x18a44534ae990ce 0x292e52582fa95d7 0x1cd2576c3710711 0x3c5674aef802e) (w 0x212c42a852d159f 0x24fe569893e95e3 0x242a579c57f0b71 0x3b257ac90d116a)) (q (w 0x266a57bc04902d6 0x27c257cc42f0862 0x1bbc3ae49f1801e 0x16b42a2861695f7) (w 0xb0417082f095fb 0x140429f8493096e 0x1bc437f85770aea 0xd3c57c4aff88ee)))) (q (q (q (w 0x2c0e1a684649603 0x274623b84d913a1 0x25e457e87f3153e 0x8a41538adf0dae) (w 0x1fe43fa85c9050e 0x2c1631486350fc2 0x5bc0ca81a31565 0xab44a78283050a)) (q (w 0x2bfc36e86c5054e 0x1fbc3f384d506ae 0x268c26c83bb0792 0x8a43f4878f0fc6) (w 0xa9c3c18afc9567 0x2c1e2e482870f07 0x2b7a584c53f0add 0x2c1c32a86010a6a))) (q (q (w 0x2ace1148ab30fe6 0x2a7a584c5011611 0x1252559cb051566 0x2c363008b0b8b3e) (w 0x2a7c587c52709ba 0x1f845828ab30fea 0x158a559c7df0fba 0x85625b84bb042a)) (q (w 0x18dc155816d10d5 0x1bbc3448ad0960b 0x2b4636f87330db6 0x18a4582828710e9) (w 0x2c465688862960b 0x8a431b886b160a 0x2c4e2e48afc960b 0x2c5623b84d90929)))))))) (q (q (q (q (q (q (q (w 0x2252582cb051565 0xfe41c44b17809e 0x1d8a58cc3bf017a 0x111c1d84b1b8e66) (w 0x2c1442e4b1d81b6 0x1d8c32e8384960b 0xd5c2ba87650eba 0x21c4582885a870b)) (q (w 0x2b4415547638c6a 0x2b8a582c22902da 0x17443048ad30a72 0x2b8e43386050ba6) (w 0x204258fc3c908d1 0x2c8e0b68b2182c2 0x21ac43a865513c9 0xa9c0b68281050e))) (q (q (w 0xb1c17d4b25855a 0x11a44d1834d10da 0x1354582886b0792 0x21bc431804f0782) (w 0x2c9e1148287160e 0x21ac579c3c915e5 0x2c9c32a86011622 0x1b6c36e86ef0dfe)) (q (w 0x1582588c229164a 0x34c0744b2589de 0x2b9e4338ae6964f 0x2aca594c5330a42) (w 0x1d8c42e885b1622 0x1a1c49a8a289623 0x2cae39d86ec9453 0x28f2596c5271619)))) (q (q (q (w 0x28a605e83f91452 0x1ffc13e81a11079 0x218c596886d1452 0x2ba42dc83c910d6) (w 0x21ac1b08b1e965b 0x17442e98a2915ce 0x14bc13e86010ffe 0x218c43681a1107a)) (q (w 0x21c45748b2d09ba 0x1d8e55987631622 0xa9c15682871489 0x29164a7892b0db2) (w 0x2c2e29a8b0b0c0d 0x2c46144828b0c99 0x20fa58fc43101a9 0x24d43604b2d833a))) (q (q (w 0x200436c83f90936 0x2c2c29a827d055a 0x2cb41df81a5110e 0x1b06061822902da) (w 0x21f444485450709 0x221a597c4c109b2 0x1b045978b31834a 0x186a360c16d0452)) (q (w 0x223a597c6d712f2 0x8a452288850d82 0x1b0631486370186 0x16b42ba844d0c29) (w 0x1afc4bc84cb0a8a 0x2bfa226c6c50dfe 0x228444a84d506ae 0x231412686c5089a))))) (q (q (q (q (w 0x113611c8aeb0b92 0x2c2c13e88c11005 0x2992575c8c5077e 0xefc061844d162e) (w 0x227a226c239118a 0x16cc2268b0b834a 0x21045758b0a889b 0xed2575c44d0446)) (q (w 0x16842e98b17963a 0xb9c401827d0c0e 0x18dc26c85351182 0x23141df87a90c52) (w 0x21045758b0b0b62 0x1b0443b844d0446 0x16c64d782a8889b 0x1b06143894f02da))) (q (q (w 0x248c44588a3121a 0x18dc3148635089a 0x27544a7444d8186 0x231629a8b0c9183) (w 0x213a575c8c1165a 0x16e41e48b0d833a 0xa1c32a86010a6a 0x253c49586d9054e)) (q (w 0x296a58ec2290186 0x20045968b3384fa 0x2bac0b68161163a 0x2c76114844d0186) (w 0x242259ac8c11661 0x16e41e48b37834a 0x30c58e8b3502da 0x15fa58ec229089a)))) (q (q (q (w 0x14fc3108a450792 0x195430085010ade 0x1b641538281050e 0x253c362892b0dfe) (w 0x15fe26082290186 0x20040b08a61145d 0x15fc43e8b2d1666 0x3a22bfc2290186)) (q (w 0x2c72522c0350066 0x248a2bfc44d0afe 0x1804293890d13ca 0xa9c14082870caa) (w 0x30c4a7892b0db2 0x298432f888494c3 0x29860618aeb02da 0x174c249832f159d))) (q (q (w 0x161c300859f0ba2 0x231442a884b0a4e 0x231653082190442 0x298613e852f102d) (w 0x2c32546c19d1519 0x18143008a6115e6 0x1b6415382870caa 0x253c362892b0dfe)) (q (w 0x5b40b08b310186 0x113446280c3166a 0x5c00c801a95d7 0x181447985d315a6) (w 0x298429785250a72 0x277e00789de94c3 0x205c406858706c2 0x9f42e885d31646)))))) (q (q (q (q (q (w 0x58453086090c02 0x180429788da95e7 0x28bc15482870caa 0x1b1c495868d0db2) (w 0x2c3659880c3129e 0x86454688c515e6 0x231622688c515d6 0xa9a575c161102d)) (q (w 0x2bac52f4af3935e 0x8e402783c104fa 0x14d444588db0c12 0x1dca575c0c309ba) (w 0x584530860904fa 0x253c14385b094c3 0x2bac5308b0c8b63 0x13740ce885494c3))) (q (q (w 0x15fc4628a61151a 0xf2444e457f889a 0x1b1c38b838f07f2 0x8e416083bb15ba) (w 0x21dc40184930b72 0x1824300827d0b3e 0x231658580c30a6a 0x3a406983c90769)) (q (w 0x2b7444e86c70d1a 0x8e402783c1117a 0x21dc401889505ce 0x180413e85a10f52) (w 0x30c26c85350c12 0x298622688c51616 0x962572c89915c9 0x2c360d88aeb81a6)))) (q (q (q (w 0x298458ec19d1081 0x228a530cab30afe 0x2314599cb0b09ba 0x11342bf8a61163a) (w 0x23fa226cab30ec6 0x694426857f93a2 0x8a45838901033a 0x18d444d89071206)) (q (w 0x58446047638c52 0x9f440788c58176 0x188249fc8e3127e 0x2ace1408a618a7e) (w 0x24fc59ac19d1099 0x28ca49fc8690452 0x3c3b84b39850e 0x2cee0d288fe8ee3))) (q (q (w 0x1fb449f8903161e 0x1d8c44d888310d2 0x1136226888310d2 0x1d8e2e885210c0d) (w 0x25fa49fc97d0add 0x18624bfc4cb0a8a 0xfac1c44b0f851e 0x16b430a4b3d86de)) (q (w 0x1a9c0db4b3f8a8a 0x253c1438af29683 0x22344528af38452 0x1fdc48288730186) (w 0x8a40b688c09687 0x18c4452890f168b 0x30c4468b43124a 0x2d0e3fb890510e6))))) (q (q (q (q (w 0x34c12c85a313c9 0x13540e480e90362 0x249446e804f0782 0x243c1538281050e) (w 0x5b434686590db2 0x230436386c51256 0x2d0c4528229129e 0x1fdc48288730186)) (q (w 0xf244874b43911a 0x5b456882ac968f 0x1b044874ad18452 0x2d26317863b124a) (w 0x245c48784dd0cbd 0x237451781a502da 0x253c363868d1692 0x21cc49080c3114a))) (q (q (w 0x24143fb888d1686 0xf24418444d889a 0x20c4360883a9687 0x23325a4c6370c52) (w 0xaa422c883b0caa 0x1ccc0b683570b62 0x253c49586d90d8e 0xa1c58948cd8186)) (q (w 0xe2c16187029627 0x29fc2a183d30cda 0x56c0b4821f0b1a 0xa9c30c861b04be) (w 0x8e42e482870b62 0x1c5c35f89790d96 0x253c49586d90d8e 0x20ea5a5c3c10186)))) (q (q (q (w 0x118c2168b4b0876 0xf0446688310792 0x20943cb882b1052 0x233606188231692) (w 0x3c00c80170e35 0x147429684411697 0x195414086010c46 0x5b42d882a91076)) (q (w 0x253c49586d9105a 0x2d0c3ec882f0186 0x20bc3ec80c31692 0x10b41438618969b) (w 0x140430083b11272 0x12241b6858d0b26 0x20cc163846d1446 0x20d417384c109ba))) (q (q (w 0xf045a688b50b72 0x2d2446688371052 0x1b144bc8717127a 0x208c4a786bf0d8e) (w 0x20bc3ec87990186 0x16c2466c821103e 0x14fc25c4b498186 0x2d2e4168b4a969b)) (q (w 0x113622688cd1071 0x172414685490c2d 0x17242188b0e919b 0xad415b859c961f) (w 0xd0c1a08614969f 0x5ce34f817296a3 0x4e609b81390c31 0xe241c58323059d))))))) (q (q (q (q (q (q (w 0x19b4372864306e2 0x280c06a4b538cd6 0xe225aac3711407 0x39a5abc36f079e) (w 0x181a5acc15b0286 0x216448c8b5b8a6a 0x86c14182a696bb 0x56c14282a896bf)) (q (w 0xad4158838a96c3 0xfc45ab83d696c7 0x102a5b2c36f01e6 0xe2a5b3c64b0e3e) (w 0x11625b4c3890646 0x16aa5b5c33d0682 0x24525b6c2bd057e 0xc6c1c74b6f8a6a))) (q (q (w 0xd0c2ba431b863a 0xcc0754b71867a 0xfac22a4b73806a 0x2dd61438ac487d7) (w 0xe245b3cb6916cd 0x59c1544b5796ae 0x17442e98aa296ef 0x5a40764aa38fd6)) (q (w 0x191c5884b798092 0x2dee11d823d0346 0x21025bec7af0df5 0x2b725bfc2230452) (w 0x174c5734b818472 0x149c4284b838ba2 0x14bc5b74b8590aa 0x21c4293886c96df)))) (q (q (q (w 0x640078aee970f 0x2e2648a88eb0a5a 0x6400780170035 0x149c2998b8b91e6) (w 0x14bc29c8b8a971b 0x2e265c68b889717 0x2a8a5c6c5270c01 0x174c2e887eb001e)) (q (w 0x1dc647187709547 0xa9a5c7c34d08c1 0x2e4e1438b918452 0x18625cac16d0551) (w 0x5c3b04b97885a 0x2e6647b8019001e 0x722520ca4106b9 0x6dc0e44b0d961a))) (q (q (w 0x2e760c181c89737 0x172c2e68b690e01 0x11ec24c4b9f8b26 0x2e8e58680ea9743) (w 0x2d2a5d2c1690c99 0x2e9e3b185d30a66 0x266a5d4c5351039 0x2eae47488bb0f86)) (q (w 0x21243cd88431335 0x29145b1899a975b 0x2ec601382ce975f 0x2ece15a82b1070d) (w 0x2ed6200850d0bc9 0xab2204c6fd0811 0x2ede11386fd82d2 0x2ee63e988cb1335))))) (q (q (q (q (w 0x1d422a6c54d0c2d 0x2eee28a87518606 0x19b45dec1950c85 0x2f062168460977f) (w 0x12e25e1c04f059d 0xa9a5e2c47f0376 0xaa25e3c21b0512 0x2f1c4cd815b0516)) (q (w 0x1bec23886469793 0x15542eb861e88e3 0x2f3623784889797 0xa14154813304bd) (w 0x4d40a18454979f 0x2f265db8bc8826b 0x2f463bd8713070d 0x2f4e2e182291425))) (q (q (w 0x5b4114898f0bd1 0xfdc4a44bd58b86 0x2f5e1df8a589293 0x44a5eac3f717a9) (w 0x25ca078c0f102ae 0x1bc438a41578452 0x217c3888a2292e7 0xf0415982b50562)) (q (w 0x18c41e48ac88e23 0xfbc5e885e897b3 0x5845174bd186de 0x1a5c3804bdb817a) (w 0x97412f84e701f2 0x2f761d586248d2f 0x258e1c5896301d1 0x2f7e5c089511379)))) (q (q (q (w 0xe3c59e82c31335 0x14245e94be1877a 0x179c4c0856c97a7 0x26742ab8bdc97c7) (w 0x220c568887c97bb 0x2f9e344872e97cb 0x15d430a834d1781 0x223a5e0c7650f1a)) (q (w 0x22125f4c5bd17b2 0x26042b74beb97b2 0x2f025f7c9ff17db 0x2fc62d685450792) (w 0xa9c5f9cb7b15b9 0x2fc437086c9176e 0x21e43d18beb111e 0x2fa4442822910fe))) (q (q (w 0x69444384d91112 0x220c5f2888510b6 0x15743104be58982 0x263e4c785ee8abb) (w 0x259a5f4c5a50745 0x2fa424b4beb8876 0x90c12282b897e3 0x1e14198886097eb)) (q (w 0x105c1b084688f0b 0x2fe601682dc97ef 0x23725fdc39f0742 0x19d41714bfd945e) (w 0x39c53e845485c7 0xb8a33ac68d0e66 0xb8e25484a70366 0x20e448b81a510e5)))))) (q (q (q (q (q (w 0x199c3364bff89ba 0x44c08b813d00aa 0x300624e84de8ccf 0x22925dfc1a3177d) (w 0x2ffc49086df02ae 0x1a345ed88a49807 0x55a601c8dd1806 0x30165ed86890db6)) (q (w 0x301e49589350c39 0x129c07682e90ae9 0x1b744a186890dfe 0x20e2174c6d70db6) (w 0x136c1734c039806 0x792604c63b0b72 0x40c13741e58312 0x91c5584c0b8492))) (q (q (w 0x303660587611563 0x1a1c49a80271445 0x303e05f801d01da 0x22e20f2c20f03c9) (w 0x22e605f82ad003a 0x2e02608c3c712cd 0x1b72609c2a9135e 0x5b45324c158dfe)) (q (w 0x257e4af824c94cb 0x15ca60bc15f0551 0x2e322f5c5eb1302 0x14cc4f84c199272) (w 0x1cc260dc8810a42 0xf0c51c4c1d8de2 0x180c2078c1a9473 0x10743044c1f8c0a)))) (q (q (q (w 0x174c2e88c1b13e2 0xa9260fc881183e 0x18a43104c218db6 0x124a612c53f1847) (w 0x180c0bf8c278b3e 0x173c2d5417f8a4e 0x306c50f89f09853 0x30ae44085d30ba2)) (q (w 0x14fc2a28bc51111 0xaac3098458985b 0x1bfc36d872f0aea 0x1354076868b0d12) (w 0x5b4114804f06ae 0x30c660a856e985f 0x126a619c42d1821 0x187442d4c3585ae))) (q (q (w 0x24ac49a84990582 0x216a61bcbdb0d0e 0x30dc400827d165a 0x18dc60f88811266) (w 0x2cb63ef887710fa 0x24cc20c8c2b0c01 0x208260fc6371102 0x2cb660f8883165a)) (q (w 0x197a60fc59d0d7d 0x6944104c2b8c6e 0x30e64438c3790b6 0x79c0f84b2d965a) (w 0x1a4047801503cf 0x46c4e680cf04fe 0x30f637082ac9877 0x282a61fc1a510b5))))) (q (q (q (q (w 0x30e460d84d905ce 0x2cb659687a50b6e 0x2b7260dc92b15b9 0x2cb432f4c39935e) (w 0x1d142534b2d8c6e 0x31060b682aa8e8b 0x285a621cc3d0ec9 0x13c2ba81c90946)) (q (w 0x21f444483570786 0x128c4444c4589b2 0x15d457f81c9142e 0x21f450bc357009e) (w 0x221c62285b90776 0x1b7435686ef187e 0x5b411482ad0db6 0x310c43b8b2d110a))) (q (q (w 0x8a4596888502da 0x24d41c44c3f90ee 0x30fe61f87de988f 0x30fe61f84d510f9) (w 0x93241fca5b107d 0x31415689af935e 0x13542ba4a5b82ce 0x26241554c4986ae)) (q (w 0x10b414084591897 0x15d2626c61f0c42 0x30fc41047458e8a 0x313e05d89da987f) (w 0x221c16085270935 0x28bc34381a5180e 0x16e41e388830186 0x1f7c0b68c3f1116)))) (q (q (q (w 0x314643b8b2d110a 0x3144598c4dd1661 0x208442d8c3f1116 0xd6c56b4c3f90fa) (w 0x31461e1887c95af 0x16aa629c7a505cd 0x34c1db4c5588fa 0xb9416282f098af)) (q (w 0x171c4cd4c5995f2 0x316e1ba839e8b8f 0x3176144821f0555 0x2c522e3c5c50b8d) (w 0x262422c4c5f8a42 0x30f661e873698c3 0x2ec44189e11001 0xf0c61780af0186))) (q (q (w 0x2214410885b0fbe 0x222c43e85b5111e 0x21dc61f86290c6a 0x26bc5ca4b2d965a) (w 0x2a2e4bc8a8a987f 0x962631c35708b1 0x21f2632c2430376 0xa2c1e7899b06b2)) (q (w 0x2bf42ba86150512 0x222426585ad0a8a 0x140c2848887162a 0x27fc2f485010652) (w 0x1e8c43c887f0b7a 0x21dc1148b2d111a 0x1b644a286d712f2 0xafa633c6dd0dfe))))))))) (q (q (q (q (q (q (q (q (w 0x220c1d08c350196 0xfa41ff83f71002 0x30d623d85a50f4a 0x208411484c11889) (w 0x1bfc36d86ef0d5a 0x2c441544c458dba 0x31a605980e10c8e 0x193458881390551)) (q (w 0x31a4126858f0f5e 0x2edc5e381a3032a 0x1e044bc86e10d92 0x2945e041398eea) (w 0xf441e987af0c8e 0x2c440aa80dd01c2 0xa9c1568bb71792 0x8a463385030996))) (q (q (w 0x16b431d888b0a8a 0x2c5461a8889110a 0xeec0d18195092a 0x14040d288870b66) (w 0x179c2f4832907d2 0x208442d87df0272 0x16f443f88790f46 0x296596888d10ee)) (q (w 0x223c3188c511109 0x2d02052c7df014a 0x37658881c9173a 0x1142070c4c31599) (w 0xe7a566c5e50eee 0x135450b4bc187d2 0x27cc56e4a178dfe 0x1bbc50b887c986b)))) (q (q (q (w 0xab436d86dd0d5a 0x2940b688210452 0x30dc44385b30fbe 0x18c4633888e98a3) (w 0x319e62888851042 0x2fbc634c5010929 0x21ec26a8c2d08f6 0x266406680cb10fa)) (q (w 0x2f2243dc22906ea 0x17a45da850307de 0x31ae2de8c2d93fe 0x1b24636c67b0499) (w 0x220c0618c6b0f02 0x55c588880110f6 0x8a463382a7176e 0xf24447885b1042))) (q (q (w 0x221c62888850c62 0x21e443f85b3186e 0x1f7c596888d0f46 0x14242678a4e90f7) (w 0x21ee43d8876986f 0x16aa623cc470e59 0xc24185847f0bc2 0x25ce4b982fa98a3)) (q (w 0x1c4c33a836d14b1 0x30c2f4877b0efe 0x19d43bf4c6787ee 0x2edc580845498df) (w 0x1bbc39982f3178e 0x1dfc17084e10dc2 0x2c5c4f887810ef6 0xcc420982c10bd2))))) (q (q (q (q (w 0xe841d1880107d2 0x21e443f80af0176 0xdd402788810f46 0x223c2de8c671106) (w 0x2dea179c88502da 0x1a2436d8b95176e 0x13c1798a5f01da 0x21fc2da882110b6)) (q (w 0x223c05287a310f2 0x5b4596888d0c5e 0x21dc3ef863b110a 0x29643e887b1116) (w 0x17a2179c16312b5 0x286c07547778eee 0x25e453c487b8552 0x261e4c385e892b7))) (q (q (w 0x2c062a485431335 0x266c5bdc5bf0bcd 0x2dea633c21f104e 0x151c2ba4b7b8a06) (w 0xa2c4cd45478996 0x314c5564c718512 0x22342de85450c2a 0x25e444485ad165a)) (q (w 0x2d541f48388955b 0x3a40aa815b17ca 0xe043d18879145e 0x13c1e08b2d111a) (w 0x80c0ad86d096ab 0x7245db82ad054e 0x196436d8c6b18a7 0x1a1c3458689128a)))) (q (q (q (w 0xfa461a4c6b8452 0x1c4c5f286c90ef6 0x28bc5aa81550e32 0x13c0ca81a318d6) (w 0x221c26e888b10fa 0x21e443f84c1034a 0x21dc41083810f46 0x1f7c0618b2d111a)) (q (w 0x22125aac0a50b72 0x29b25f2c3f70792 0x27cc2f48add0b26 0x1c4c5294a6d8186) (w 0x29b43c0877b0d92 0x22345f28a6d8186 0x1f7c5aa83bb165a 0x26e64dc85ee96ab))) (q (q (w 0x1bfc44385090aed 0x223415686dd188a 0x2cb60b684c1165a 0x6945968a17110d) (w 0x1ab436e83c306ae 0x5b415686db0dde 0x20843ef887d0452 0x1ac46294a1790ee)) (q (w 0x2cc1264b2d8dc2 0x19343218be58f5e 0x291c4414c358cda 0xe82622c0a516aa) (w 0x3112629c0af07d2 0x31164458b319662 0x69417384d9110d 0x285c442843b1822)))))) (q (q (q (q (q (w 0xf1c2dc88210f4a 0x31145aa8883014a 0xa2c61a47a59042 0x2f1c1538bb70346) (w 0x1aa435f86d7173a 0x221c4d18375155a 0xf2c26a804f034a 0x285c114888510fa)) (q (w 0x21e443f8b311116 0x2d5444187df0f46 0x21dc3d2888f014a 0x88c4dc40a59042) (w 0x296052885a8447 0x1aa6113816f0559 0x179c19483ed0df5 0x17042f447a38bd2))) (q (q (w 0xbc243cc3ed0f4b 0x24fa43ec4891656 0x191a43fcafd0a8a 0xbea058c0e50162) (w 0x190a441c57715f6 0x197a443c0b50182 0x65c498488b8c76 0x268422a493f8a0a)) (q (w 0xfdc22a49a18c32 0x17a250bc16d077e 0x3aa556c24d18a6 0x14344134afb97ce) (w 0x138c2044827845a 0x29e430b83cf0652 0x26ec5eb4b2b8bd2 0x26ee4a2893507ee)))) (q (q (q (w 0x10d243fc4c310fd 0x18c42dc4b318e4a 0x2f5e0b682ac96ab 0x141e2df85070bcd) (w 0x19824c9c3751325 0x4041f34c4586ae 0x20403e84588203 0x267626b899c98a7)) (q (w 0x31ae2a9847d0971 0x31ce214852d0c0d 0x191a63ac4d713a5 0x2dc1264c778336) (w 0x6b43d7864318f3 0x18ac37b4c7b8336 0x7f40fc84a88def 0x31f621d83b083f3))) (q (q (w 0x115404281450c99 0x1e9263fc1fb08b6 0x1e9637d83f387e6 0x1222237c46f08e1) (w 0x32061c584718b2e 0x320e2df85050bcd 0x321600b800f019d 0x84e10882130321)) (q (w 0x321e2ea85df1731 0x322602783c301d9 0xdd41e2841917f5 0x32361f48a6e9917) (w 0x20344ef4c8f971a 0x277e2de8a6a901b 0x1fb2648c3ff130d 0x20c2649c0c50176))))) (q (q (q (q (w 0x90c15d4c95966e 0x32665ed8862992f 0x195c38b877b1595 0xfdc2f44acb8d8e) (w 0x10e42ec86229937 0x2fc02380ec993b 0x32860b68c88993f 0x15a656b856909d9)) (q (w 0x328e15a82b10719 0x187a652c5451201 0x1152653c34b0692 0x15643104c47988e) (w 0x32ae31d88a29953 0x32b6453862f1145 0x32be45186351149 0x32c612182450ead))) (q (q (w 0x32ce42b862910b1 0x32d648286351205 0x32de49086291245 0x32e648786351219) (w 0x21fa65dc50917dd 0x311a43fc5bd0a12 0x185a623c16707f2 0x153e2d682890a9e)) (q (w 0xfdc2b789810bc9 0x143c4ff49818a12 0x32fe2808492997b 0x16aa660c4f904e9) (w 0xcc416e44f589ea 0x17ba661c3a30742 0xfa4244873f8e7e 0x33161d183a10582)))) (q (q (q (w 0x331e2128413001d 0x2a1649a89451509 0x1cfe1fb873f1449 0x187a664c3e917b1) (w 0x29de53b85570756 0x1882665c27d1081 0x1e8a666c5db0532 0xf1c3f64ccf9906)) (q (w 0x9dc081812e99a3 0xdf406c83b899a7 0x261405e8a2c99ab 0x2fea4c2c16307f2) (w 0x304458b830907b2 0x25ce4b9838699af 0xe8401680a7057d 0x13bc58a4cd9873e))) (q (q (w 0x12de23b84b7042a 0x316266dc1631921 0x116c2a1854902d6 0x1bbc37f87330ada) (w 0x1dec3be877f0862 0x16f428485e5159a 0x2b3626783570786 0x31662e885210c05)) (q (w 0x2e9e3048ba70c09 0x182266ec3d9162d 0xda266fc27d0a4a 0xda61cf8461065e) (w 0xefc230c3f714d9 0x15a62b5856899c3 0x23ec00c80170e4d 0x103420b801899c7))))))) (q (q (q (q (q (q (w 0x9ce0ef827299cb 0xf24dbc635136d 0x3c6714ce78312 0x5bc3264ce391f6) (w 0x33a615382ad0506 0x4ac02d81030e4d 0xb9a675c2770262 0x177464342e7807e)) (q (w 0x27c644089f0990f 0x22ba567c84b159d 0x175c36a48af88fa 0x2dbe5b78b848dab) (w 0x31d25c2c5251715 0x32ac44e4b8b8a4e 0x19e033876a98eb 0xb923b5cb8515e1))) (q (q (w 0x11dc51f42e58072 0x28962628a24947f 0x2f42560c5231581 0xfc6044af18b82) (w 0x151e10e8546970b 0x224a403c247100d 0x23e45dc48938f2e 0x2f4613b8c0c9773)) (q (w 0x26125eec4d717b9 0x169466c49858782 0x2be61a08af89813 0x2d92018c031055d) (w 0x16b44bf42af8b9a 0x2b5e19e8ad692ff 0x1cfa580c3431601 0xac29d473f898a)))) (q (q (q (w 0x2d965b58c7e8a77 0x2d5a1c2c4d50709 0x328c5f04b578682 0x15a619e856897c3) (w 0xba25a9cb6316a5 0x8b463342e98992 0xa465a88290981b 0x30ba4c8c3751321)) (q (w 0xb4c29d4c2f8786 0x2d5e5b18b568a77 0x319e49c84110c01 0x124a63fcbe90925) (w 0x41c3e64ca38b4a 0x147c2a984fe8f9b 0x41c0974cd983be 0x2ffe5ff85b899db))) (q (q (w 0x245a677c5590b05 0x331c6614cf1834a 0x150c5ab4cc78742 0x14dc1b1833896af) (w 0x1a7e34f817099e7 0x33d6294851b1731 0x33de0d181950c8d 0x17ba67cc3ed1335)) (q (w 0x3540724cfb87f6 0x9d40c78c0899fb 0x27f42ef896d07b2 0x260c6088b170076) (w 0x1b5a67fc24106ea 0x3524adcb9512b6 0x340e3388d018d02 0x2aba682c51d0c05))))) (q (q (q (q (w 0x41c13744f389e6 0x146c24a4aaf8bbe 0x1e562ee87949a0f 0x2a82684c51f03dd) (w 0x167c3114aa18bae 0x5ac02480ea9a17 0x186410286149a1b 0x3446083812c9a1f)) (q (w 0x1eba0f0c1e10f29 0x3546864d138352 0x345e17383b89a2b 0x126c2c3832f037d) (w 0x2bc4c94d1989ba 0x108432a86049a37 0x6de35281b69a3b 0xe22352c0b515d9))) (q (q (w 0x1edc4f14aed8186 0x278e13b81070bbe 0x9f429a85d30c0d 0x25144f9824c9a3f) (w 0x14d413f49f39256 0x2452690c6050c02 0x2272691c9190c5e 0x179a692c8a70c62)) (q (w 0x18c442c4d278b12 0x180c19b86049a53 0x34b631485cf1a57 0x34be48a84d311b5) (w 0x34bc26884d511ad 0x34c619986ae9a5f 0x9dc4038425073e 0x76c009800d13c6)))) (q (q (q (w 0x3469882dc9a67 0x62698c1db04ee 0xe7c21281190f2a 0x278c13b8cc31a62) (w 0x34c60ed8013001a 0x126421285230031 0x257269ac47b073e 0x148c3ca81f5029e)) (q (w 0x84c69a82d10032 0x91c6998d3108f6 0x4c00689e304ee 0x14dc00c414f83b6) (w 0x14e429280188427 0x642ee876c92bb 0x344f1805d00ae 0x148c1094d318026))) (q (q (w 0x34bc26788328427 0xf1c0a74d338ace 0x32843fc4d3586ea 0x243269bc8df1076) (w 0x30da69cc8310452 0x14dc50f4d3b86ae 0x21c4114881e943f 0x24642de8afc9a7b)) (q (w 0x2e4436b8979034a 0x350610981f49a7f 0x20dc41d887f1069 0x109419c4d439066) (w 0x351e54d88709a8b 0x2d045884d49906e 0x76c69881f49683 0x2aec42e4d4b84ee)))))) (q (q (q (q (q (w 0x353e6a08cf09a9b 0x20e22b2c7ab0ac9 0x9dc69888731a9e 0x278c6a5895d03b6) (w 0x1afa6a5c013001a 0x3440984a8b9516 0x11fc0dd81909a9f 0x2e420ddc24703b6)) (q (w 0x8d24b5c5bd12d6 0x82e0f681910416 0x244c6a8c1a510dd 0x21b443f88749aa7) (w 0x1eac43fcd531a7e 0xa046a082290376 0x9dc69881db100e 0x352c009800d13c6))) (q (q (w 0x8643d58d429a7f 0x6ec14081db03da 0x201c6a08d4b1a7e 0x147c13b8d3103b6) (w 0x4c00689e30032 0x20dc6a08d469a7f 0x34fc13b8d3103b6 0x344f180190a3e)) (q (w 0x69442e4d3f8026 0x35046abc89f1aab 0x4c00689e31a7e 0x208c13b8d3103b6) (w 0x6ec2b24d3f9a7e 0x7cc27f8ab7041a 0x1e542ee80ff1a7e 0x34c400c88070902)))) (q (q (q (w 0x4c00689e303b6 0x2adc6a140ff84ee 0x21fc6ab420d8432 0x35240f68219041a) (w 0x344f18d4104ee 0x1eb43d58d4b0026 0x83613b8d3103b6 0x13fe55b853103e5)) (q (w 0x21c43fa8ce11219 0x34c40f645659206 0x1fc23cac27703b6 0x353a3d5c8ff0186) (w 0x7d41058337011e 0x2ac42cf8247002a 0x1e5469a820d0502 0x34c43d680ff09fe))) (q (q (w 0x4c0ed8277001a 0x82e0a080e681ff 0x16e207fc1bb01fd 0x1084302420d8796) (w 0x16941dc47958c6e 0x201e0d288668f5b 0x251c4ff487f905a 0xd1c1a58a8093c7)) (q (w 0x34c660888e29503 0x212c69fc19d10cd 0x23cc43f88eb0a56 0x25142f3487f905a) (w 0x350e67b87a29a83 0x7bc0fb805b0d45 0x108413d860883df 0xee62d083b88d47))))) (q (q (q (q (w 0xd243f58ce11a61 0x23dc31d88e7068e 0xd2c26e85810c6a 0x219c43f88f3068a) (w 0x21fc40388ea90ff 0x1364540487f905a 0x2a060d288ea91e7 0x15d2698c8ef11e6)) (q (w 0x2041568d4f982a 0xf3c2f44d5780fa 0x1d6c4bc89450c2a 0x238a6acc5bd0eb2) (w 0xbb41778c1115e2 0xd1c1a4842f06ba 0xfa423288e685df 0xab42f48155089e))) (q (q (w 0x1e343c386e1128a 0x35642ba82ef167e 0x355c4cd86530e16 0x1ed419d83450692) (w 0xa2c14485ad115a 0x2fbc281850d0b7a 0x5c2177c87f0a8a 0xfcc22781a3186a)) (q (w 0x25141568b9d0bd2 0x1e1c37086c90d62 0x21fc11488ad0f1a 0x1ed419d86710d42) (w 0x47c08e81f682e3 0xf24233845f02f2 0x5c430a842f11ce 0x1bc1a283491336)))) (q (q (q (w 0x8d445687b50676 0x16b4035856700e2 0x14042de828b0512 0x143c42585030a1a) (w 0x132c177854517de 0x47643f82291a62 0x21fc08e835911a1 0x1b845e487ea823b)) (q (w 0x4742ba87651ab2 0xcec5f7850d0a06 0x132c11488ad0f6a 0x34c42d6887f0a8a) (w 0x212c13c89b0823b 0x47e0d288eb033a 0x9e430185351501 0xc14643811e82e3))) (q (q (w 0xa1c052811d11ee 0x2946438170823b 0x25ac47b8305160e 0x15140ce884b0b5a) (w 0x34c408e887f0452 0x14341e98930823b 0x2dec0c281a30136 0x97412685e70bd2)) (q (w 0x1b2c495894504be 0x47e5c886d70db2 0x16ec2e7823911ee 0xdac65382811102) (w 0xd2c08e88fb0c4a 0x22b43da833b0692 0x2cc67b411d90fe 0x47444c41718f46)))))))) (q (q (q (q (q (q (q (w 0x3044215411d90ce 0x34fc42582790c0e 0x15bc05285010baa 0xd242658545160e) (w 0x1bfc31488fb068e 0x21fc11482ad0dba 0x203431b88e702ce 0x2264182830d061e)) (q (w 0xbbe4338d31023a 0x203436d81570fd5 0x21fc182830d061e 0x25143d787a4868b) (w 0x55c05d86d9049a 0x2fbc281850d0fd6 0x22b43da833b0a8a 0xc3c40682ef11ee))) (q (q (w 0x132c1148305061a 0x201c47588f311de 0x195c43381a310fe 0x33dc37d4345868a) (w 0x27cc1f980b70697 0x1b64281850d128a 0xffc0b382ad131e 0xd1447d863111ce)) (q (w 0x22b43da833b0452 0xbbc47b811d10fe 0xc14186830f101a 0x318a05bc89910ce) (w 0xbbe0b68229187a 0x18c447b8ce111cd 0x30bc46843058c52 0xc1447d80c310fe)))) (q (q (q (w 0x3044471811d10ce 0x22643f583470692 0x212c13b81ee861b 0x2fbc05285010a1e) (w 0x23bc2658545160e 0x8a40d288eb11e6 0x18dc47b8899046a 0xc1447d830d11ce)) (q (w 0x304466a88e30fd6 0x1c4037806b0692 0x21fc2b387b9068e 0x1ae05b8867023a) (w 0x33dc3d780b90499 0x1c618e899a80df 0x2de28684070bdd 0x33ea08ec50d0bdd))) (q (q (w 0x1ac41641ef8a1a 0xc1610f8c3480d7 0xc36112850f17dd 0xc3e0b7822d0559) (w 0x2c4218ec22d0df9 0x353c155433b8d4e 0xd1e1638a22868b 0x288c1a4c2c1092d)) (q (w 0x113e14382a886d7 0x119e0d181951869 0x1a865db8bc70516 0x1e9636486e1172a) (w 0x181a28cc5190add 0x24123dac5d516de 0x108c40647b99326 0x27823f5c4270822))))) (q (q (q (q (w 0x201445988c7078e 0x20b62ea8606900f 0x212e4268b5b11fd 0x1154433c6110555) (w 0x195c39986db10ff 0x18d440b48818d8e 0x10c434a80f89133 0x2dcc22a83d50c92)) (q (w 0x1b2c344873304be 0x1b5c36d86df100e 0xa1c22780af0166 0x5b42c4858f0b62) (w 0x81c17f81d2915b 0x13c0e181c706be 0x35468680eb186a 0x10c438386b70d02))) (q (q (w 0x1c32486110c1a 0x2dac22d84550c7e 0x24ac344873316e6 0x1b6436d86dd0dbe) (w 0x70e0ca81a3033a 0x19745b98a0301d5 0x18440e384550e6e 0x70c5ca82ad0516)) (q (w 0x5b405780b3100e 0x70e0d18195115a 0x297c12681c71101 0x5b42c781c303a7) (w 0x18444a641c387d2 0x81e2c489870bd2 0x234c38084e10fd5 0xd5c1a9842f11ba)))) (q (q (q (w 0x2dac22d84550ca2 0x1a24399880716e6 0x1b6c36f80af0166 0x81c2c782ad049a) (w 0x8a40b683e91102 0x81c0ca81a30386 0x74a0e1c16d07d2 0x74e0b6858f0176)) (q (w 0x3b422a81c710cd 0x1c4c370865d0e5e 0x70c0618aed0e32 0x5b42c683e903a6) (w 0x1b84397887e8387 0x163457687190e26 0x30e45eb41d382da 0x71c53242ff8b1e))) (q (q (w 0x28fa17fc58f05fe 0x163c52f460d8a56 0x1e943c0480782da 0x27fc42488430f36) (w 0x67451f85010a56 0x2bc4c987aa8f4b 0x21fe4c9890090cf 0x21fc3d289931205)) (q (w 0x201c05785ad10ce 0x70c17f8229038e 0x2dbc3dc4881834a 0x219c43f8881162a) (w 0x8a40e38807015e 0x70c0ce81a50b5a 0x14ac490480785fe 0x30ba440cb6f10ae)))))) (q (q (q (q (q (w 0x22b63dc88dd015e 0x174c4b6803f17e9 0x2134567821505ae 0x159c45685350a42) (w 0x2c5424b83331102 0x69430584d908ee 0x30bc46b48ad833a 0x219c1e388b51a92)) (q (w 0x694456891711fe 0x1ed2456c2ff0386 0x23640528c2f04f2 0x214c43f80af0b62) (w 0x5b42d688ad123a 0xbfc0e1819d034a 0x219c58a887e8f6b 0x1b64495824d015e))) (q (q (w 0x1ed450982ad0a02 0x6940e182ff100e 0x5b42d685890b1e 0x268c3d2863c8387) (w 0x70c1dd84490c16 0xf0c2d688d90bc6 0x69443342ff8386 0x33fa3d2c58f049a)) (q (w 0x264c06580cd0576 0x201e0d288d68f6b 0xbfe0e183c305fe 0x17542d58477100d) (w 0x23742d880a50482 0xdd41d080af11b2 0xeec1e182ff02da 0x392433c5ad0386)))) (q (q (q (w 0xcf40e38667006a 0x115c1568bb70642 0x196c39986db022e 0x68c36386570d1a) (w 0x18441268289033a 0x5b42c780bb187e 0x202421388dc8643 0xf0c43383e90642)) (q (w 0xefc46982ff0386 0x23540e1c1c30786 0x2ec4d7815685ff 0xf0453743218b1e) (w 0x109c47e80c310cf 0x2bd417f83211022 0x16b42c6858f121e 0x352217fc3e90386))) (q (q (w 0x268c456c7730642 0xf0453f48d1916a 0x234646889010186 0x238e46c88b511b5) (w 0x234447183211011 0x106421085ad0c6e 0x2ffc49048d187d2 0x239e31d8bfe91c7)) (q (w 0x2414061886711b9 0x248419088190836 0x163c17f88d111ce 0x29ba17fc3e90b1a) (w 0xf241e388fd0186 0xfa40e1858d0b1e 0x273217fc2ff0776 0xcbc2ea80cb0546))))) (q (q (q (q (w 0xb7412c85ab1322 0x268c25984af05be 0x2c31b843d0cbe 0x3641da83b3048a) (w 0x32c40842a386fa 0x2bd447e89930642 0x70c2d6860b0546 0x175457988848967)) (q (w 0x1da4121847f0b56 0xdd44c980af005a 0x219e2d68af511fa 0x290c067811b0c11) (w 0x322c01683331396 0x268c59d88d19322 0x70c25988670c6e 0x5545a480a48967))) (q (q (w 0xcbc4e584690baa 0xe0431b89a305b2 0x1bc417082f685b3 0x136462f8715042a) (w 0x13544848a2308ee 0x235402781a50782 0x12cc16c8af50b1a 0xb040e185ad0c16)) (q (w 0x1b2456e42d9916a 0x219e51184b38e32 0xeec1e483c711fa 0x16342c782c105b2) (w 0x136424b42d98386 0x23ae0d2890908ee 0x14e457748ef8792 0x1e5430485d312ba)))) (q (q (q (w 0x2a3413e8cdf15a6 0x69448a83211026 0x23bc45a86371346 0x23ac03582d90386) (w 0x21fa16cc1c305b2 0x18223cac0af0186 0x2054429827d0a6a 0x137448d8321033a)) (q (w 0x18dc32f81a51226 0x70c2d682d91216 0x14fc61842d985fe 0x29426a84b91726) (w 0x29cc3e688dd04ae 0x14dc5cc843706f6 0x136458a85010a46 0x67448b885708ee))) (q (q (w 0x239c4908229034a 0x2bc06187b891d7 0xc8447588188f73 0x24745a388e71242) (w 0x16b417f82d9121e 0x136c32f42d98386 0x30b2475c63b05ff 0x2b7432b86db0ef6)) (q (w 0x23be16c85890b1e 0x2942878d35108d 0x1b6c3bd8b9313fe 0x33412687050cae) (w 0x106c4c980af0196 0xc8440488ef11a6 0x22a44d1863b11b6 0xf2446b88cf0f62))))))) (q (q (q (q (q (q (w 0x69446a82d90b1e 0x16b446c806b0386 0x23de26e888a91e7 0x69447789131236) (w 0x22fc3e3890b1202 0x23ee0e185ad11da 0xe2c4ff82c1197d 0x1b1c32b87170ef6)) (q (w 0x163c0618add0782 0x1bbc17b49318b1a 0xb044ff877b0272 0x135458a84970a02) (w 0x23843dd88b31206 0x18ec25b82e11262 0x16244d1847709b2 0x23cc02782d90c16))) (q (q (w 0x23ac48a495d91f6 0x1f0c45d88ff11de 0xf244ae88fb11d2 0x11dc26c893091d7) (w 0x23ae0d288ea91df 0x23f40d288ef1211 0xb640e188fb11d6 0x140458a48eb91e6)) (q (w 0x1dec47dc9ff11df 0x674306884e92bb 0x70c1e385b90c7a 0x182c16c85e311d6) (w 0x2e424d7c1c3166e 0x23a43e1822901ba 0x1b1432c81a5122a 0x2edc4e183e90f4a)))) (q (q (q (w 0x16b436d877b178e 0x23cc697804f05b2 0x1e9420d88ac81bb 0x37647580dd0cae) (w 0x1ff458a85231019 0x1b24126819d0176 0x105c20685e90f02 0x16242c783e90836)) (q (w 0x22b668d824c8f4b 0x195c4ae49cd8b1e 0x3743d289cd12bb 0x26bc1e585b90c76) (w 0x2cda3d2c8eb05b2 0x1e9426c84db01ba 0x16b46a940dd8386 0x26be0b08a688f4b))) (q (q (w 0x106c2f488150272 0xb642c4858f07d2 0x23b447588f3009e 0x37448587c7117e) (w 0x145209cc5ad0386 0xca45c98b750ea6 0x27fc4e180a50ca6 0x16ac27085dd178e)) (q (w 0x11ec00c86db0ef6 0x195c0b4815b17ea 0x259401682d10572 0x1e5443f8c5b049a) (w 0x3643d284850272 0x282c4c180d30076 0x242c17383c906ea 0xe0406e88ed0f8e))))) (q (q (q (q (w 0x163c479804f11d6 0x1ac16c81c30b5a 0x3e44d980d481bb 0xfdc53f4139813e) (w 0x268c63a83bf0387 0x22d445281a5113e 0x70a16cc0c31146 0xb0443341c38186)) (q (w 0x70c4528b8b0a2b 0xf2444e81a5113e 0x226c45182d90776 0x16b42c6858f1142) (w 0xdec3e641c381ba 0x1d4e2c7824c85b3 0x1b1c379834905ed 0xf0426a82e10ea6))) (q (q (w 0x136444a84b7009e 0x226c061856708ee 0x16b430588a11616 0x12ea0e1c1c301ba) (w 0x21821a4c98304ae 0x3a42d580af0be6 0x273225dc0d304a2 0xecc216845107d2)) (q (w 0x1b2432e872f0976 0xf0c4f486f50dde 0x182c44e863d06ae 0xd2417089a306ea) (w 0x228423b84d9078e 0x225402781c30b5a 0x2c5225dc0dd1146 0x2fd457285ab09e2)))) (q (q (q (w 0x264c1cf802d05a2 0xfc1ba843708ba 0x268c23b84d90692 0x5544b24753878e) (w 0x163c4c98369015e 0xdd453980d3078e 0x105c2068ae486d3 0x13dc2b1806906d2)) (q (w 0x95c12884b90b56 0x182c25d875314e6 0x70c26c837508ee 0x225402785ad1142) (w 0x15ec58a436981ba 0x11dc12b84b90977 0x13de1e389a309b2 0x178457284250f69))) (q (q (w 0x146c58a4563878e 0x200c0a98c650ac6 0x10b41f18cdb088e 0x182c2c484f70766) (w 0x159c65788b506ea 0x2e1444e83c31346 0x228423b84d90692 0x70c1e383690b5a)) (q (w 0x124a0a9c0dd112a 0x1d5c25c82d70af6 0x16ac1218245049e 0xdd423b836902a6) (w 0x70c1e389a309b2 0x2c2c06e85ad1142 0xa8c46840dd81ba 0x11f42ee8cd882a7)))))) (q (q (q (q (q (w 0x20845fa89768387 0x5b41a485b1007e 0x20cc411883108ee 0x2bc30585b90c7a) (w 0x264c1ba839f005a 0x136441942a381ba 0xa8e06e82a306d3 0x16c441082791059)) (q (w 0x208c418881d02da 0x2bc30585b90c7a 0x2082223c0dd1326 0x1b2441c85d5129e) (w 0xbc443e86f50f3a 0x20c42d583c306ae 0x162c0d58447095e 0xccc26782c1015e))) (q (q (w 0x2c5c01f8bf505c2 0xa8c24282dd0612 0xb430588290ace 0x3744c98375073e) (w 0xa8e2d680dd106a 0x20cc41c895d0499 0x163c1b485b90c6e 0xa8c06e8993015e)) (q (w 0x9344a889fe85e3 0x54a223c8390a12 0x54e1ba839f0c6e 0x54c223c58f088d) (w 0x264c05782f1090a 0x20d4151860b01ba 0x2c520a9c5ad01ba 0x16e431e88330bf6)))) (q (q (q (w 0x1b1c12642a386d2 0x2ec0b182f18cea 0x2b3441c84270ff6 0x20943cb88310786) (w 0x3742d6858f1056 0x159c15183e906ea 0x182c06e882902a6 0x1fec05d86c28547)) (q (w 0xa8c20c841b1072 0xfa406e85890b1e 0x16b406e883502a6 0x1dec283881c82a7) (w 0xa2c32b814f1336 0x1c6c410804b0512 0x16c452f8c3f049a 0x1fec057802d0196))) (q (q (w 0xfec1f68993073e 0xf0c10383e907fe 0x20c441c882302da 0x20dc26d888b116a) (w 0x163c41588250f2e 0x374414815306ea 0x3742d6883500d6 0x14cc28a8ca2829f)) (q (w 0x16342c78c5f1696 0x29742444153905e 0x1c543fd893d04f6 0x34cc1a382c7130a) (w 0xefc2c6858b1066 0xa8e41483570baa 0x11dc2d5837b02a5 0x208412085d50546))))) (w 0x208c31e816d0b62 0x30c2b3860b0b72 0x20c40a7882f077e 0x15381ba))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14942159955973048942596),(7,1053962173398220933),(11,1053962173398220947),(12,1053962173398220963),(13,1080952980809744496),(24,3286111874179291240596150509764612),(30,126455515504802),(40,9740205152083120300036),(49,14942214005766452543494),(51,9224218816401005355167),(53,207),(55,983017481616946023962196885508),(56,17614157431096965618529854730591666182),(82,1523770),(88,540414922989025975471548744363363857907716),(91,1711436585461456925),(100,1703885825068828578298268649308164),(106,152834129715218),(110,572022577175011353),(112,108203546859990918712041510),(120,85837127659277656353087508),(127,927844339186688157),(128,75566055071195379098968221),(142,1711436585461579853),(143,1393962651480148996154906571809232578257690630),(154,12986944727638819987479),(156,405340461017030679),(167,7969952776390130966553),(169,38552297669044640339572966746321494041),(171,11806425149668885504025),(184,4237311749177155977445416408010090299068162054),(185,1947304459941199242945950717706246),(189,15033704604),(191,77380587593332633129042108),(215,1393944955634238029669111417719567076481351684),(218,1324083581899038754),(219,1765467132109578274),(221,127006143783075),(223,123159329734800),(225,1085496718316232877),(233,21103908280016550193353095285194489881),(240,1058449279075770522),(242,128654404575399),(243,584378427566128470182600130700),(247,1711436585461620813),(252,108203214755541699262816303),(259,314474553301111536276256333856),(261,84628054283725385901482004),(262,140753059455189),(265,8744788135113588580515),(266,76775645036654204836135110),(273,309519165960714326864380141609),(309,855787295844155546),(312,77380661380308928101400766),(313,75566534542408513138040986),(328,34897455101275552323147618288940118525485949198342),(333,9408767324131020636294),(334,1148557009979408572),(337,344403642784462733475085621305147937587225),(343,1022641234502095135462077472788),(348,887298196832829572),(349,109412279795844),(350,950348591616016516),(351,1022406185653944452),(359,11953940561512800755716),(364,999920078253678749),(365,116561924366468),(366,125358017388676),(367,125358554259588),(369,3991994022093162792976290963155454355017170950),(370,459406197741830160),(371,1884359),(372,3579430236418928457734845906412319920512770068),(375,279803768798005839645829832729),(376,35893415432397671581272404594857811988),(377,106390084249006641569308697),(383,140753663484129),(385,14942340130748496445506),(386,28135166616902664084414316646513818551424854835204),(387,923326993851793540),(390,38388006967750141697073197),(391,1441214009675620369),(392,986377388634980484),(393,1058434982672908420),(395,128657491853447),(397,12544182333624384331796),(398,1441214007527809041),(400,35969712390458991895093273),(406,128452353245149422426816524),(413,89162965020890133151481862),(418,279807698175818435469571915808),(419,841829755338013664344149499929),(420,8560329705974465732806),(421,2150158270771006118239078453493766),(430,12396644407632368042000),(431,12396716465226405969936),(436,128108607602728),(437,6896593738639137858211957556289561),(441,1787978535727161362),(450,2292184661340868942502969141887001),(476,138003609075862),(491,124826092304153396034289690),(493,121510733480134),(495,8154447273364238590130),(501,106389051217826065685323808),(505,208915598630941),(510,106389641527145573267013661),(516,2150173130585465956269840052797468),(537,1576312652513886238),(538,1576329145188302878),(547,623960167585438474855115980820),(550,990908478737612924),(551,1441221704109482016),(560,4612122915975459151897),(563,51176860029092451087154848689996038150),(567,2048768509300306193827614299308036),(568,13134568226422340083780),(570,14647192232167689969698),(577,1053968771944571042),(601,1535774205734699033),(603,9372026980913873985734),(605,1157557611426275557),(630,124826092376219787239112746),(633,8744815141316982169778),(634,1126031314254446770),(639,4888570807740623159082210622013574),(643,208915598762029),(652,500956126496728230441361391447662582431788),(669,5111761502069097577110358390579333),(675,13577312601638340780073),(678,115457101795695841316945967),(679,14093884496543895527471),(680,277332120402588647808542720046),(686,9445881521098995515567),(688,1080995317913796782),(690,1080987070099333232),(692,37726371512884956802973384372658518878577282498566),(703,9335092949370798899284),(718,15237560108916392214578),(727,222109805502566),(728,4685765761137155244052),(739,2576170576490284032236265043787782),(757,309521886228302930911781584944),(774,132506655170733),(781,1720444884026638398),(782,102770058244438989998563353),(799,14351864145614343290884),(800,14352044320389790793794),(801,14499438098204019703812),(802,10441154401987918348292),(803,14647012050793696116740),(804,14794586003383372529668),(805,14794766178158820032578),(806,14610172612439680614406),(807,3318039),(808,15089733908562725355524),(809,15089787958356128956422),(810,139105066270805),(811,3449141),(812,3481897),(813,3514653),(814,3547417),(815,17181769953),(816,193140408490553001469529890820),(819,25942680003083386629978382538154258800297690316804),(820,3350797),(821,14351918195407746891782),(822,14462598659850004201478),(823,124824616366432827151122451),(824,14794640053176776130566),(825,129661279064764051601522700),(827,1837518131628236818),(828,126035018195834416413818922),(829,14647012061241271459846),(831,3252503),(833,990912329042010260),(836,3449113),(838,3514649),(839,1711436586065731685),(840,3219739),(843,28683330126454147512456834814838538996538088325138),(844,3416349),(845,1126003273486426285),(846,3547421),(847,1947304454500553425822304321011718),(848,435612607512698110753791341375549239140358),(849,9445872506202488266909),(850,12544200349672429264915),(851,3252519),(852,1441205211434917905),(854,3449129),(855,8707786544080223551645),(856,3547433),(857,3219755),(860,3481901),(861,215512735735910),(862,11252865191024542220294),(864,38386973733881190879010836),(868,3547445),(869,3383611),(870,3547451),(872,311984466277949301900057903110),(874,1148547663124029610),(880,3547457),(881,3219821),(884,8707705472689861009553),(887,3449161),(888,3481929),(889,3514697),(891,1148557009375518910),(892,1825580282690812405835944039596036),(893,14610298737421724516418),(894,1441187618107891729),(895,3481969),(896,15053020595190753755202),(897,14499618272979467206722),(898,89070240825416),(902,544758000333823975430472908932),(903,774708206148550700),(904,3837305613436584140808),(905,3449173),(907,3514709),(909,89070240825384),(915,1144003375592931454),(921,3514721),(922,1026909785281298532),(924,729668911339962396),(925,3416421),(926,3449189),(927,37782916823603376439337033),(930,2393604140929073032062179803185200),(933,1035916984536039526),(934,954852191243370580),(935,89070240825396),(936,13466600604851732316226),(938,8670987626027421057187),(939,89070240825408),(943,89070240825368),(944,1134996176338190460),(945,1139539913710731452),(947,1711436586065502237),(948,1008895386771816544),(949,9335119983066211024940),(950,75565464626740940365758598),(951,8043699253277296517184),(952,1053962173800874068),(953,125354794983452),(955,194072191909980),(956,990909029164671124),(961,38387896287281848531796016),(962,1130522268021661844),(974,1080989263283986472),(977,980563363679120083354257047618),(981,1026937269984337941),(982,124809469542550),(983,14647012061241271173124),(986,5152286702964014169661390554677405),(987,986391134744920196),(988,9298149873240913420309),(990,140200283291802),(994,1126029114828538034),(1010,539804124335263322627856769171),(1013,1139539363417989148),(1027,125349157838889),(1030,1053962173263609884),(1043,20771479616322655426023469252228661254),(1046,1139540462862303419),(1055,77380587498732848811556908),(1058,554626153516774707917492453380),(1061,626473225859650592336385835052),(1072,1130524467246309524),(1084,208915598680155),(1085,26598766387492194846162952),(1087,1035948870507216980),(1088,8744788083430233243692),(1089,2292179711696442697310855957446664),(1091,118780098020886115820675078),(1093,16175136993),(1097,13904122818233013486354436),(1100,1157564202925031452),(1109,85838345315541998721253396),(1110,1387229645803790386),(1111,1148547113166889158),(1112,140753663484120),(1114,139104396042456),(1116,26598766346968594762637317),(1118,34155733455309677091069977),(1120,2398342471100536193044),(1122,2398342471100536168473),(1124,1153061709118160991),(1126,14093884494345543311407),(1137,1153060057568477296),(1139,1135039612349775996),(1143,15504023661),(1147,16175112417),(1149,1711494867362766973),(1171,1441214007528112173),(1172,8301962670360853979270),(1173,3416373),(1174,208915598770235),(1175,9445872513899808170197),(1176,38552257109149082310724130916564115481),(1177,77380587570812985590685902),(1178,3416405),(1179,1148522921024913564),(1180,16980598910),(1181,122060489146518),(1182,3481957),(1183,170159296240658023963203384199824009117700),(1184,2629929),(1185,3383655),(1186,3416445),(1187,3121473),(1188,37783433305407044301864985),(1189,2629917),(1190,209461327675424),(1191,169328750534676),(1192,3121461),(1193,209460522270740),(1194,37783433354950488090910740),(1195,1085495068914892973),(1196,132506520928429),(1197,314474553264218049226805329945),(1199,187470289715220),(1200,208923115102330),(1201,217903139613466025860607934472),(1202,16020111928430140967780360),(1203,122060287942854),(1204,238047824592916),(1205,314474553264290115616936280105),(1206,1126024166355148978),(1207,9335178530960543547549),(1208,137454121820338),(1209,2109598406346506581414622848909320),(1210,124825944802264998271008806),(1211,1139534964633067698),(1212,3383679),(1213,106389051217824416216391709),(1214,3137905),(1215,314473646385435442063478226985),(1216,2535603291982257592019865177858096),(1217,118761551610006),(1219,37783433305411993916342304),(1220,2892097),(1221,11843246596168608317472),(1222,117112082825364),(1223,4612172457769041264672),(1224,139103322153108),(1225,14765695124),(1226,9445872513898264363165),(1227,140753663467736),(1228,8302007727800892760212),(1229,2150158270771006118235229424582662),(1230,1148550411634647238),(1231,1004422574141300882),(1232,2576168112700238546999185020272672),(1233,140752992379096),(1234,4685968426419525935152),(1235,1157541660923265108),(1236,7859114700806403817619),(1237,954858789118541908),(1238,1022438076189417668),(1239,26598766346969694072938504),(1240,9445872513899338105005),(1242,85838345315523856779345932),(1243,1139548160852983981),(1244,37783101313563760603562032),(1245,15385147560759205765140),(1246,208915598639163),(1247,1711437685778587693),(1248,99136086609449551411879961),(1249,208915733127260),(1250,9445881522747860549805),(1251,633897844112891251292042657904),(1252,1153061709319864540),(1253,1153060609606656197),(1255,1153060609605869661),(1256,139103724937389),(1257,1062977070912282820),(1258,169878908960800),(1259,5071112489035516588560464538108038),(1260,140204712984792),(1261,84628386370159656615223316),(1262,9445872513898734117021),(1263,1711437685778554909),(1264,1139529467276009620),(1265,176480140107884),(1266,1153061709118447806),(1267,1148557009979449534),(1269,111225861386506744800010320),(1270,12544348970109400285204),(1271,9224218816401005338781),(1272,1053962173263855674),(1273,1878069770264682516),(1274,9335178533710127923373),(1275,37783433282890696774795284),(1276,1720444882952634419),(1277,11585127269531094761514),(1278,139653010940059),(1279,208915733127276),(1280,111225344855152483302383633),(1281,19948530537359028045004804),(1282,1062978720246833348),(1283,1085496718383685828),(1284,990912329042010308),(1285,123709756735686),(1286,9408979020804519690448),(1287,8449599696438547857613),(1288,995382389537726610),(1289,37783433354953237272592409),(1290,209461327675440),(1291,106390084249006641368277017),(1292,1139539910891774092),(1293,2629913),(1294,8707786544080424902813),(1295,1031448573777649837),(1296,9445872497405053075629),(1297,102761941677051505598177305),(1298,13134568225872584286281),(1299,106389641527147772021833753),(1300,30528955996465789566951449),(1301,139653278580789),(1302,102762421346442267177754644),(1303,84627943648301887787311124),(1304,84628386424216046014742548),(1305,1441187619047448601),(1306,106389641527147773028802592),(1307,2695489),(1308,279803768023152512159233417241),(1309,1157564759190519904),(1310,84628386424220445135052825),(1311,132506990731493),(1312,1947311891813782304172406491709446),(1313,77380513734289947086135456),(1314,1261056275853246471),(1315,17181769941),(1316,139646433271849),(1317,93393356884358187906007048),(1318,120960574963908),(1319,37783433377477285340905520),(1320,10921224649951651635208),(1321,102770058275972434868215828),(1322,6652910155882276769684387766018073),(1323,12544339963460102823956),(1324,102763306790159455309414420),(1325,29319587364910404303454237),(1327,26598323611591230288461832),(1328,1153061709118161007),(1329,26598766324441800062976008),(1330,29319587364910404303265800),(1331,118761551593620),(1333,1711436586065600541),(1334,4612100397977322299417),(1335,27808540860944495759736852),(1336,2941225),(1338,1126026914529951907),(1339,633902378359572665282064040153),(1340,14093884498194169839678),(1341,118761349890143),(1342,118761349439511),(1345,111225344855152483302449200),(1346,15385147558010628513860),(1347,1148531167496110214),(1348,15301255213),(1349,11401164267690621059134),(1350,125355868725289),(1351,13577880060690558484528),(1352,4612235504314728464413),(1353,9445881521098995851454),(1354,9445881513952169935035),(1355,1085495068914647213),(1356,1085495068914458693),(1357,1080989262411112489),(1358,125347882672152),(1359,15301255192),(1360,1153061708514549950),(1361,139105066909720),(1362,1058450378654703789),(1363,1058450378587480221),(1364,12752142471),(1365,1153061707172241598),(1366,7708078285741688073339318464585778),(1367,8080529691580627828893),(1368,9224227824150619988131),(1369,1153061709117513791),(1370,52177918776150750376049100243536674834),(1371,8892258482369632387206),(1372,6778519605),(1373,15301345333),(1374,1031422182612582563),(1375,1148555359906414687),(1376,8671001142324062691491),(1377,118761350283287),(1378,1441187619047579689),(1379,115457101795695841451532382),(1380,9445881507354093748384),(1381,11400650838089365364756),(1383,1053962173263740972),(1384,34155733455309678701781017),(1386,2150098839976533167854894152990724),(1387,2292174757820739162940200003551238),(1388,97020134343202075430125576),(1389,1153061708313157854),(1390,1387155418031472665),(1391,94561557094424),(1392,106389051190801168849281056),(1393,9445872497403912101940),(1394,128657491853376),(1395,128657491853364),(1396,9445872508950931800116),(1397,104465551376407),(1398,102762089264516544363667481),(1400,562999987106652228),(1403,84628386437713650757304337),(1404,2576128492272046993798200480104454),(1405,13023797650400015990792),(1406,14093884496544566927422),(1407,70619943367099216258004313766825107504),(1408,2576145827663652890332513010057222),(1409,9445746397716004733009),(1410,279803768465896887926399508505),(1411,4685981958109330366512),(1412,13577880128860883583024),(1413,125348620967977),(1414,732917933800886108618957709320),(1415,14093884494344469569567),(1416,119688341966159519812812806),(1417,14093884491596093202491),(1418,15839584485),(1419,9371954915622247874758),(1420,12544222866021097381913),(1421,3023201),(1422,94562295390249),(1423,10256961715467876229138),(1424,8264843959344669401113),(1425,1008892082800304153),(1426,1080995318115123374),(1427,10330856773201271357448),(1428,1139541013222342708),(1429,34897588905747242048526904359027362016118834708508),(1430,589389996957562768216649905692018531696646),(1431,1445725306757038142),(1432,1801509126556827678),(1433,1049400290123882537),(1434,954857684640112681),(1435,1026943866785669161),(1436,11806488200064876650521),(1437,1026937268910596137),(1438,12544222869320035377172),(1439,14093884496544566927454),(1440,21103563432003405450316180622955118598),(1441,14563409960),(1442,279803767727964067984755073044),(1443,138553028739168),(1444,38386531012023421849829401),(1445,128657491853352),(1446,1044962122310926447),(1447,1860053724232704050),(1448,1720444884832141391),(1449,31058024950335131328817159705780938463465598664708),(1450,140203303641304),(1451,3791299567797927892603626615720621902578024468),(1452,84628312650750550461325332),(1453,9335178527112722612397),(1454,628950013739426737079402135596),(1455,1441187618846269481),(1456,1441187618846138393),(1457,1531272257522393108),(1458,8032705742153564118512365650313222),(1459,31058292583779672107377354354880662830898529665044),(1460,12544182333624451440660),(1461,1585320401054588960),(1462,9224173766658688598148),(1463,1139541005369638956),(1464,1657386792259280944),(1465,1261056276323049479),(1467,1441205211435089949),(1468,84628054292737532555853841),(1469,208915598811243),(1470,2150158270771006118239079124484100),(1471,94565583691817),(1472,1387155418434150425),(1473,139105066909748),(1474,132506252411079),(1475,1139541005369638964),(1476,9335119983066211024996),(1477,1139543212379906244),(1478,9445872513900143747292),(1479,8302034753247350358097),(1480,1441214007528112169),(1481,11806488226453558616105),(1482,1441205211435089945),(1483,14094316844858177667134),(1484,1135035763589218428),(1485,6004321182859828911059495989559304),(1486,10920940892388331905032),(1487,8276064954694311554513083642109972),(1488,129757741613219),(1489,402940849268342175579308297506820880277512),(1490,980472087565787576298069237766),(1491,9445872502353862033448),(1492,1139541013220917288),(1493,564532698138107373520033136656),(1494,425883413369146834369548369936),(1495,31060032041904160473561125012703293039438213578768),(1496,1459221259950293061),(1497,1531274456747122755),(1498,14020088513050473832525),(1499,1441187617638129681),(1500,628911625031406149845175746576),(1501,2271899778577775274351287710793772),(1502,118779396986068367522709508),(1503,1582191373189980358276868733009926),(1504,972894631594852445),(1505,802215371406632653983806726148),(1506,130857454854307),(1507,1441221704109383721),(1509,1153061708514549982),(1510,13134568228071808999492),(1511,96725650673923516201844767),(1512,623997344674162589130818617468),(1513,309519165702428369790238531609),(1514,309519165554800374005033672729),(1515,1441205211434975257),(1516,140202833838240),(1517,84627943648315082530856985),(1518,77380661380308378211524798),(1519,4612100396326310027289),(1520,3791270979592536053018604915250385118984011782),(1521,37783433377478385121165392),(1522,983017480915911186971438923780),(1523,2892057),(1524,1022435876964696212),(1525,1148541614534860998),(1526,14056927951404959334448),(1527,38388006967750141965828144),(1528,8560320693277451387028),(1529,3434487638140741447127488542951841531345108998),(1530,108313908920452),(1531,77380144799408472895103136),(1532,125358017388693),(1533,8412706208291128754380),(1534,693322588901624034371947405332),(1535,1153060059246952572),(1536,131957033566311),(1537,9298208420038216753177),(1538,34155290679404314486874137),(1539,15384967403578830790681),(1540,68614657803417266240544902),(1541,9224227824150619857043),(1542,517249969199395741771411336494911381028870),(1543,26599504347338681117515781),(1544,14899912902),(1545,25692072022796068251238425),(1546,3023169),(1547,1441205211435089951),(1548,9445872508951536042110),(1549,1878047777414856729),(1550,2892105),(1551,11400637341584805478450),(1552,1891547581784653856),(1553,1148557009979556030),(1554,1148557009979162735),(1555,1130533264413204676),(1556,1148557008368713906),(1557,16980443361),(1559,314470925711887851907893633044),(1560,11843318662559813140528),(1561,14295810143),(1562,419240837358325359305714266051415610802180),(1563,37783433377473435439538224),(1564,1445702213187289113),(1565,23386658003769557742834476870315857476640434126980),(1566,194068164771872),(1567,29318849481636657039089684),(1568,11806353092076257017881),(1569,202864257794080),(1570,18777313034763353031792102672521306116),(1571,240188780625134525141582323732),(1572,111225344864155832655675433),(1573,1589806406750830624),(1574,42540468498608193416901851415195287584),(1575,84628386370166254490329113),(1576,628949710806950531974747799715),(1577,12986944728738331500553),(1578,1126029114962755762),(1579,122060287819799),(1580,1153060608600219836),(1581,120960776315076),(1582,11806488226453558517792),(1584,11843246596168339816480),(1585,106389641527148872540430368),(1587,9445872506202085826686),(1588,127558718603373),(1589,1085496718383702182),(1590,119997251088368065889599494),(1591,7728132912560442328300536864120852),(1592,21103644591356310488466182758950109190),(1593,9335178533708785746077),(1594,141294761148480),(1595,119989614136321548591611908),(1596,1387137825643929619),(1597,983043179518018324841208455174),(1598,1148541614534836422),(1599,71335183677956398759051412),(1600,7221379650771543236786418746949652),(1601,208915598762085),(1602,8634058124478226071701),(1603,138002401026172),(1604,84628386370159656816549908),(1605,1139536065151541452),(1606,66796398543516286644011028),(1607,348491185633606841777079522933271207231508),(1608,37783433305411993647448093),(1609,116551789551637),(1610,125359358738485),(1611,109413420646532),(1612,84627943612279138686312473),(1613,1711436586065600597),(1614,1153061707440677054),(1615,84628054328772927114387461),(1616,84628386370172851560062996),(1617,1062977070777917636),(1618,8486457106853968863316),(1620,9445881521099398168751),(1621,141302344581184),(1622,141295700803648),(1623,141295566585920),(1624,12013568064),(1625,1157519670690938924),(1626,1157541660789178452),(1627,1157557054086283376),(1628,1157548257858945120),(1629,38388006967750141697368112),(1630,1711437685778685997),(1632,75566682328031935172329626),(1633,8412688192243149996164),(1634,4381527900319562712592897033412706),(1635,579424855127228824541451231380),(1636,140202833346653),(1637,1139514620110176300),(1638,140754603065531),(1639,980563363679120080605477978178),(1640,14563311640),(1641,66497819940297229112336524),(1643,76775202269751642232078534),(1644,75566756115030772616224941),(1646,76775054691298201908691142),(1648,563003285439946777),(1649,1144042962843959422),(1650,8634089657922559262883),(1651,126455515537575),(1652,8032626513990533241755717719015430),(1653,5152276789468475225108085965226110),(1654,66499000599488434212601996),(1655,77380661380311127191584943),(1656,1135032458744864809),(1657,567044548187548226914440323212),(1658,9298244510967307911292),(1659,14647012061240600182790),(1660,170158797699037393845380075860786378047494),(1662,693330443525002913122621734920),(1664,219904339009554),(1665,23575750718060684598444038),(1666,9445872513900143796412),(1667,1085496718383685858),(1668,8892389092806341533866),(1669,1153061707574919358),(1671,14093884496544902397999),(1672,66499000599488434414002316),(1673,14647012061241271492614),(1674,5679763013004008327413883715338257),(1675,126458737082518),(1676,77380144848955216359719056),(1677,14765694997),(1678,77380587521250845002809429),(1679,9335083946572678275229),(1680,77380587633863379903791260),(1681,1157550457016418404),(1682,141295700672576),(1683,208915598860396),(1684,1157548810836099116),(1685,1153060609606656188),(1686,140204712763580),(1687,131956697014313),(1690,7859240819739455676573),(1691,10331320664858443653140),(1692,1080987062314213425),(1693,37783433377473436580388912),(1694,131945757835313),(1696,229256563998828),(1697,517249969381977048028004932618419225903110),(1698,71334482607099957166186636),(1699,131956697071657),(1700,16107995248),(1701,7600900826617349382268),(1702,1867840),(1704,126450683125801),(1705,126459138850857),(1706,6778519593),(1708,13614269152277721628763)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2313457,get4 s2313457 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2313457 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa8c41186c11041 0x24f4244879d1072 0xda41a382c70e2a 0x54c260882909b2) (w 0x30c2b3858d0b16 0x20c40a7882f077e 0x8b4622415381ba 0x303c076845b026a)) (q (w 0x5b462e8a3103a6 0x197437080c301ba 0x2bb4389872f0e32 0x208c09ac3bf0b1a) (w 0x20bc418815307d2 0x54e06e814f1056 0x74e41984b3068d 0x16342c786371346))) (q (q (w 0x24c2259c8290782 0x20e41b4883308ee 0x20bc0618829088e 0x20bc25980dd029e) (w 0x54e06e8153029e 0x111e2c683c115d9 0x20c445a8ce11071 0x2352259c837105e)) (q (w 0x14561df84f78782 0x54c06e814f0965 0x268c1e081d28967 0x20dc417863b1052) (w 0x3740a7858d0b1e 0x16b441a84b302a6 0x275456e414f81ba 0x2d6a259c22502a7)))) (q (q (q (w 0xa8c3fd85d504f6 0xfa41fc8821103a 0x5b409a8b490966 0x208c06e882b0b1e) (w 0x3740a783c7105e 0x175464781d2826b 0x208c0b68b491042 0x30c09a88370c6a)) (q (w 0x20c41e3882f1052 0xeec06e858d0b1e 0xfdc4fb4135829e 0x20e41e3882f0186) (w 0x3742c685891062 0xf2409a814f0776 0x272c5fc40dd829e 0xe8209ac39f0742))) (q (q (w 0x318a0a7c39f005a 0x27da0e9c0e714fa 0xa8e06183f7077e 0x11a22b1c0c31461) (w 0x3c5b6457b86ce 0x17860358aa50fca 0x5c007831716d9 0x126a1efc06b07be)) (q (w 0xb4c1d3467585aa 0x14dc33a46c1819a 0x1d4e4fe83b28d87 0x26c43cac1a51231) (w 0x1f364d187948f4b 0x24ac2138add120d 0x69436c827d16ba 0x8a419082ad1036))))) (q (q (q (q (w 0x18d4488892302da 0x7a406e858f0c6e 0x2ec06e8d369043 0xfa4223890690cf) (w 0x14d4690892f11be 0x2f6c46f487d81ba 0x244443e879491a3 0x1b1c346871710ce)) (q (w 0x9f440d80bb049a 0x163c41087a504f2 0x1e9606e88a71076 0x33644b682d119c5) (w 0x1e5423b852b18fe 0xf0c52f8907015e 0x244431e816d19c2 0x37449288a70b1e))) (q (q (w 0x23bc2f34821809e 0x135459689190f02 0x18ec4918229034a 0x90446f804f1042) (w 0x23e43e9858904b6 0x1e9449288a71076 0x20862d985b501ba 0x18f40d2860d1231)) (q (w 0x2d7c61a460d81ba 0x1b843648867979e 0x1dd43c083590d96 0x2c542808d27149e) (w 0x237c26a81a3032a 0x248c11481a51232 0x2084052860d0c76 0x232c3e985890b1e)))) (q (q (q (w 0x2494453883b11f2 0x24a2306c0dd0f4a 0x1ac039482180d6 0x1db6035876c80e7) (w 0x24ca43ec06b13ad 0x1ac55b48eb80d6 0xa6e035829a91e7 0x62494c06b150d)) (q (w 0x1ac3f2401980d6 0x5e03580168fcb 0x5fa007c06b001d 0x1ac642417f80d6) (w 0x24ce0358d349263 0x33924aec06b1a95 0x1ac109498580d6 0x26ce0358cc68427))) (q (q (w 0x3fa27fc06b09fd 0xf6468d406b80d6 0xf0c4b38b1714be 0xdd446f82e7009e) (w 0x24440b68ce1120e 0x16d449288a70b1e 0x40c5b640ff81ba 0x126c675812d005a)) (q (w 0x179c2f4850107d2 0x237c0278b2d0f02 0x1db4035805702ee 0x1f4c2c4825b0482) (w 0x132c11487d511f2 0x273606e81a51232 0x94416887c519c5 0x106c1ba898318b6)))))) (q (q (q (q (q (w 0x2dec5d749d59416 0x1c5c36d877b16be 0x10040b4815b0d1a 0xfbc46086c70cae) (w 0x30c56e8bdf0782 0x237c17389d5120e 0x24644e680a513ab 0x18ec4918229034a)) (q (w 0x229c47c858f01fe 0x247c2d985b5124a 0x275448c49cd81ba 0x18ec4918229034a) (w 0x273413b80a501fe 0x20ec47c858f0c1a 0x3743d28925114e 0x29ac48840ff8b6a))) (q (q (w 0x248c32b863b0ef6 0x206c05d8321049a 0x20ec2c4858f01fe 0x3743d28925114e) (w 0x1e541e389a281ff 0x3744888ce1120e 0x259c21682ee8c1b 0x237c17389230786)) (q (w 0x16e40d2891909ba 0x3384483860d078e 0x1f32306c0dd1222 0x1e523e6c0dd0792) (w 0x53c5fa85ab091a 0x1f5420d837518b6 0x6cc5d749cd8792 0x2ed40ad83ef0392)))) (q (q (q (w 0x111c5db822916f6 0x248c02783c1145e 0x23e42c484dd11be 0x30c26080dd114e) (w 0x196436387170d1a 0x195c3bd86db0d8a 0x241c3ca858f15ba 0x247c32f89cd13ab)) (q (w 0x374453860d0f9a 0x27362c48a6a8c1b 0x37445383211245 0x275c26e879493af) (w 0x1dec4e689110cbe 0x206c05d824d0cae 0x1e9449280ff0c1a 0x3fe06e883b0b1e))) (q (q (w 0x20ec3ca859f12ad 0x37449c863d01ba 0x1dec4b084948c1b 0x2bc12687a58cae) (w 0x167c2c4858f1332 0x1e9456e49578b42 0x206c48c8957120e 0x183431d89d7034a)) (q (w 0x16d42d98939124a 0x37441d85890b1e 0x298a306c0ff0b3e 0x8a402783c31586) (w 0x1374173892311be 0x168452385b709b2 0x2444670890702da 0x1e5406e8939124a))))) (q (q (q (q (w 0x13f40c847a581ba 0x1c9c16880190323 0x95c20d814f073e 0x282c1da881b01b2) (w 0x167c26e82e713ae 0x197c1e485a10b46 0x275406e879501ba 0x1e943e6891f0cbe)) (q (w 0x3fc3068939124a 0x3fe06e883b114e 0x53c1cf853905b9 0x183613e84270c0e) (w 0x1e9642c819d1075 0xaf207fc0dd01fe 0xb4416b8aa90032 0xe9c2d4837706f2))) (q (q (w 0x236c64480af0742 0xfec1f68bbb09c2 0x230c2f385e907d2 0x8a41408cb711e2) (w 0x1dec15682a90442 0x1b1c32b868d0db6 0x1f36242816d0b12 0x298c177814301a9)) (q (w 0x8a402783c30d02 0x231c49088dd0c92 0x1e8a324c16d0f9e 0x2f5c28186d9128a) (w 0x33dc340c2291426 0x233c3d888a911b6 0x169455649578b12 0x140436c8495128a)))) (q (q (q (w 0x163c2c48a1317ae 0x16be24e85ae92c3 0xec41f4842d130d 0x16bc17383751326) (w 0x8a446187cb000e 0x19244ab83c312c2 0x2bc05f80b3032a 0x16242c787cd049a)) (q (w 0x16cc2da862901ba 0x16be0b680ff0c5e 0xab411481a51a45 0x5b406e86570db6) (w 0x22ec32386808f9b 0x6546a488e90f86 0x93405f80b3034a 0x33c43e685890b1e))) (q (q (w 0x3fc31786290b5e 0x11ec00b87688b5f 0x125416882d708f2 0x143420483cd0936) (w 0x179c2f48b7b0a02 0xe042c486570ef6 0x31a2340c8e5116e 0x162455685e70b4a)) (q (w 0x2edc43347cd8b1e 0x1e0436586e1165a 0x13c26a87cd0eea 0x93405f819511aa) (w 0x69419089090d02 0x2394487890d1a72 0x163c2d787bf116e 0x16d431480dd0b12))))))) (q (q (q (q (q (q (w 0x3fc318862f0b66 0x5141e18c628b5f 0x14341f68c0d1052 0xab415485e70bd2) (w 0x195c39986db0ef6 0x209441585890d8e 0x2ad2340c16d0f2e 0x19b436881850d22)) (q (w 0x116c0a283cf186a 0xaa41e1835718c6 0x1b2c37087331052 0x87c3ba87810efe) (w 0x2fc05d80b3045a 0x1a0412689610f9a 0x16d406e85890b1e 0x1e5c412882b0b66))) (q (q (w 0x18a441c862f106e 0x18c42d7883102da 0x10941d3468181fe 0x1c6c083853b001e) (w 0x2a9c13b8c0b04de 0x29412085db00d6 0x1dcc0cd8c35179e 0xa0405780bf0176)) (q (w 0x1b8436482a9049a 0x1dd43c0881d0d96 0x8641168225043e 0x20cc3ce8a131a4e) (w 0x20dc41c816d0d02 0x20ac41287971062 0x18a42c4858f0b5e 0x3fc318862f0b6a)))) (q (q (q (w 0x125416089ac8a77 0xf0c1ab84d505f6 0x14041f48895009e 0x1bcc3bd85e70bd2) (w 0x16cc2da86c70cae 0x32b40d2889f1a4a 0x18a4452858901ba 0xb045f845af81fe)) (q (w 0xf0c1ab84d505f6 0x1dec3778895009e 0x16bc12687cd015e 0x349445281a5113e) (w 0x163c29d8823195a 0x16d407f862901ba 0x8a40a9453b8b66 0x9320a9c921120a))) (q (q (w 0x1b64495894502e2 0x22cc5098bd70a06 0x338411488e10f76 0x163c0b681530aca) (w 0x19d400741538b12 0x302c1378b6d020e 0x1ac55382771552 0x2d7c05282410bb6)) (q (w 0x143c1f7899b109e 0x2ed414081370a02 0xab42f385e916f6 0x1b6c3bd8bb71722) (w 0x2b7454886571022 0x23f4487890d1a72 0x54c3df88b711ca 0x20ba0b8c5890b1e))))) (q (q (q (q (w 0x20c42d7c83919c2 0xa8c44d417182e2 0x16342c48d25114a 0x54c2d742a381ba) (w 0x5c60b88c9502a7 0x16cc314853b0546 0xa8e07f86310c5e 0x2b5a29dc3e91325)) (q (w 0x2ec08980f309c2 0x1fec22b8b4b050a 0x10b41f48423014a 0x1804633827904fa) (w 0x173c29a89b10c46 0x20e44128797103a 0x89410f828102da 0x1b6c15682a90452))) (q (q (w 0x1b1c32b865b0e66 0x65432440f382da 0xa8c52345af9072 0x196e24886008c93) (w 0xe4c24c4681874e 0xb5c39c47cd8b4a 0x1f1424c8243048a 0x1fac29087cd08f2)) (q (w 0x1a062e78681084e 0x3fc32485b70b5e 0x2fc05d80b30546 0x163c079824d015e) (w 0x159c15180ff01ba 0x173c4648c6281e7 0xeec2d7c8391052 0x1ce61f484568c93)))) (q (q (q (w 0x1fae280856b0c02 0x1fac2b683571051 0x308c311853f085a 0x16e426088390b9e) (w 0xaa411482810c92 0x1ccc37f86db055a 0x3fc36386c50cae 0x2072324c16d0546)) (q (w 0x26523f5ca89151a 0x20e2433c5cf04fa 0x1fac43388c999e2 0x192412680bb0ee6) (w 0xa8c07f858f01e6 0x8945d4892e81e7 0x19262b38d390452 0x180449784271641))) (q (q (w 0x308c29f856f0a02 0x192415682a70502 0x1bfc2e78a470982 0x192632b86db0d8a) (w 0x5544b0c41b17b1 0x8a419082ad1032 0x3fc3248839121e 0x195c36d80f30546)) (q (w 0x26b61e58c948c93 0x327429285391695 0x894140892f103a 0xab41548d390452) (w 0x2c8a4e6c5cf0ace 0x2756300892f084e 0xa9c2b782811849 0x219c3fd49d78b9e)))))) (q (q (q (q (q (w 0x275c1148225103a 0x27340b089d50a02 0x16e426088c90b9e 0x1bfc36d8649135a) (w 0xa8c07f86c50cae 0x16dc340464981e6 0x219c3b948c9948e 0x232646489ad8fd6)) (q (w 0x243c40c841b0f71 0x93405780bb1192 0xa8c07f858f0c92 0xfa44e340f381e6) (w 0x8841e1885508aa 0x5b426e883711b6 0xc5c15e8cc28c93 0x5c498800f0032))) (q (q (w 0x18046338423084e 0x16e42e785550af2 0x10b43248d490f73 0xaa41408c230c46) (w 0x195c39986db055a 0x173c0b680f30d8e 0xa8c06e85b901fe 0x2ec34089ac8c93)) (q (w 0x16e4324824d015e 0xf1c15180ff0b1e 0x155c12984bc8c93 0xf1c5ff427184e2) (w 0x124462d46819242 0x13744868419125e 0x24be12a89829193 0x22d43dc82e71846)))) (q (q (q (w 0x173c2dc88c91a92 0xf1c07f82a301ba 0x3cc15186810c92 0x5b463082a881e7) (w 0x1a061cc849a8c93 0x1ee626984c711b1 0x1ee441484c51069 0xb041e18a54898b)) (q (w 0x2cc3e683a712ae 0x1bbc1268aad015e 0x1b6436d892b128a 0x163c5098bd70a02) (w 0x1ee611485670b12 0x1b6c2ba8ab3054d 0x1f3636286570dfe 0x24ac464c9451559))) (q (q (w 0x266a498c5890b1e 0x19bc18f850301ea 0x15d42b786bf0166 0x1b442508c35108a) (w 0x2edc0e4815b0406 0x68c0ca82ad054e 0x239446a890b009e 0x8a43dc87bf116e)) (q (w 0x3d606e858d0b1e 0x20c41e1816d18c5 0x1cb43ad80f51052 0x10ec49886d90d56) (w 0x260c1d880d3085a 0x3fc4d182e706ea 0xa8c2dc84c101e6 0x1e04057896881eb))))) (q (q (q (q (w 0xda43ce8d27198a 0xda6260858b0b1e 0x2f5c0aa89611211 0x8a41908813055a) (w 0x24c436c8369034a 0x3cc2b380ff06ea 0x137c07a82a30b72 0x159c15185b901ea)) (q (w 0x24c434340f5878e 0x24340b683c301d6 0x260c1d880d30876 0xb9c46d804f06ea) (w 0x3fc26e89a3106e 0xa8c2dc80f501e6 0x3d426d8d488943 0x3d625082a30b72))) (q (q (w 0x24241e1816d01d5 0x1a1c0d288d7009e 0xec449880d30876 0x3cc07f83751306) (w 0x14ea250c2e70942 0x39c22a866f815e 0x1cb4418816d0786 0x34c216843b0d0e)) (q (w 0xdd44c183b11262 0x3d417384a11052 0xbda079c0f301fe 0x1ba40f340f5894a) (w 0x3ce1e380f283cf 0x1fac3b98867122d 0x297c05d84a1834a 0x1ee602783c30b1e)))) (q (q (q (w 0x12863dc81630941 0x173c3dcc4190269 0x235c25089171212 0x16e426c80ff034a) (w 0xbc2250c3750546 0x20c405d81630786 0x109c20c83e90ff6 0x20e441485cf026a)) (q (w 0x136407f858f0942 0xbc61ba82a30b72 0xdd41788b0b06d1 0x16e426d84d901e6) (w 0x108c57242f18546 0x11e423d8c0906d3 0xec12888a51852 0xdd41d884411306))) (q (q (w 0x3a433784508943 0xf0c49886870e5a 0xdd4079889d06ae 0x34c216843b0942) (w 0x22544c183b1009e 0x3cc1ba80ff05ce 0x16e42b382f109be 0xa8c2dc8b330546)) (q (w 0xf1c079882301e6 0x204c13e860481e7 0x297c537816107d2 0x245c3d588ff0b9e) (w 0x16342c781a50fd6 0xbc41e088fe85e3 0xbc6403804f034a 0xa9c5bd82031755)))))))) (q (q (q (q (q (q (q (w 0xfbc0b4815b0392 0x196436d877b0802 0x1b1432b8a6f14be 0x235c12683c1009e) (w 0xbc40d287ab11fe 0x136426d8a9b0452 0xa8c07f858d0b1e 0x2792250c4c101e6)) (q (w 0x38c46a82a50502 0x14044eb47ab877e 0x1eac53783e90c02 0x30c11482a30b1a) (w 0x1b1437f80ff0b9e 0x234c56e86570db6 0xeda3d5c58f01e6 0x10ec4f2884584aa))) (q (q (w 0x29944abc8d51263 0x234c46e85cf0f56 0x130407980ff0b1e 0x1eae15182e70b72) (w 0x26c24b0c58f135d 0x203c2e7896984fa 0x213a4d6c905109a 0x5545ec890f138a)) (q (w 0x2b445378a5f07d2 0x163c4b089ad0186 0x3cc15180ff0b1a 0x173c49849af809e) (w 0xf041e1890511fa 0x3fc3d5819d135e 0x1eae15182e701e6 0x29940aa8bd91219)))) (q (q (q (w 0x29bc0278a5f07d2 0x240c46d80c30782 0x16342c784dd0f56 0xa8c2dc80f301fe) (w 0x159c22481528f57 0x1eac2b384de82a7 0x137e15185b90942 0x1faa498c0f31675)) (q (w 0x255a4e2c9c90a5e 0xfa45768447077e 0x2ffc17385cf138a 0x2b7436387171a92) (w 0x163c3d584df1262 0x16e425080ff0b1a 0x9544f244df8546 0x10ec1d883b70b42))) (q (q (w 0x7224abc8fd0f57 0x190410186e51786 0x288c5b18baf004e 0x2352101c0c30b1a) (w 0xfbc10183c117b2 0x2ed409b815507d2 0xa9c15685e916f6 0x1b6c3bd8b71176e)) (q (w 0x1a3438b86590dfe 0x2b7436386c50cae 0x163c114815312ae 0xb9c24285e30b12) (w 0xedc3468b2682a7 0x10ec02783c10d8e 0x240c46d80c315ba 0x137417381530aca))))) (q (q (q (q (w 0x2cda0a9c4c10b1e 0x2cec67082e70f56 0x3fc25084df02a6 0x54e15185b901e6) (w 0x338415482810b5d 0xf043d5883102da 0x268c41b82e71052 0x1b6c363873309ba)) (q (w 0x80e2c78add0cae 0xd1e41483c1068d 0x1c5c10184a19066 0x54c4178add0d8e) (w 0x3cc07f858d0b1e 0x27720a9c2a30b72 0x113440188a50bb6 0x5540b183e907ee))) (q (q (w 0x1eac5178447113a 0x3fc4d182e7112a 0x1c5c34680c30546 0x3cc44d8add0d8e) (w 0x54c4118b0b0b1e 0x80e0ce89ac82a7 0x155c25c43218642 0x13c4b08202888f)) (q (w 0x3cc15180ff11a6 0xf240b842038776 0x178c2db856702e3 0x3fc0a9889b0406) (w 0x94c5ee420381e6 0x80c48185570972 0x16dc07982a301fe 0x323a101c47702a6)))) (q (q (q (w 0x237446d84df8b9e 0xdaa2d7c58d0b1e 0x163c56e86c70e2e 0x11dc2db858d0776) (w 0x2d0a101c1530406 0x14d440e822517ae 0x349c41c436b9046 0x20c21b5c50106d6)) (q (w 0x2e2c1e4883914b2 0xb04249836b106e 0x1c5c36d877b1446 0x30c56e86c70cae) (w 0x163c23b8203105e 0x16dc1dd80f30b1a 0x6744d7420382a6 0x195c36d8bd711aa))) (q (q (w 0xf24114858f15ba 0x3cc15180ff0642 0x2dfc0e443218776 0x27040278535094a) (w 0x225437986591392 0x1b1c36283e9113a 0x2b74537865f0996 0x226c45288a10186)) (q (w 0x3fc2c6858f0642 0x16dc1dd80f30546 0x3cc0b880fe8643 0xc842f185670b6e) (w 0x22720b8c1530406 0x30c537865f07ee 0x163c19081711136 0xeec07982a30b1a)))))) (q (q (q (q (q (w 0x5c610181530b6e 0x2a5c0e482c101e9 0x2f5c36d86ad0dde 0x79a07ac4cd009e) (w 0x125423d8d190112 0x160c2c385550ab2 0x213429580f50432 0x13c4b0880f033a)) (q (w 0x240c32f88fd11a6 0x3cc15180ff1202 0x243207ac5b70776 0x16bc6508b4709be) (w 0x16dc15180ff0cbe 0x1a342c680c30776 0x163c07a8add0d8e 0xc8654b884e83cf))) (q (q (w 0xfdc1e48565033a 0x1c5c51182c103ce 0x30c56e8a6f0d8e 0x3cc2c6858f01ea) (w 0x229207ac5b70776 0x227438b8c1914b2 0x29bc32f86c707d2 0x226c45180c315ba)) (q (w 0x16342c7817101ea 0xeec07982a301ba 0x3d610181530b6e 0x20740b8c22517ad) (w 0x2e9c60c827d106e 0x338458c88390ff6 0xfa441887170db6 0x29bc32f86c70cae)))) (q (q (q (w 0x208c41780c315ba 0x3742c6858f01ea 0x16dc1dd80f30546 0x3d649880dd82a6) (w 0x3cc15182f101fd 0x94c25c40ff81ba 0x79e30f86250b3e 0x3fc1fb83c91929)) (q (w 0x30c2c78a6f01ba 0x3d40a983bb0b1a 0xd1a07ac0dd1616 0x20cc56e86c70e2e) (w 0x16342c780f5105e 0x24ea06ec0dd01e6 0x18a448240f38882 0x18c448740f5920e))) (q (q (w 0x28ec49240ff8c52 0xb5c5fa40ff81fe 0x80e0a080ea82a7 0x1dc2151c2810c45) (w 0x108440d42f1882a 0x24e44ca43479222 0x12962c4868e86d7 0x111426fc55900e5)) (q (w 0x16be49486230c42 0x24c601d803f0769 0x2e3249dc3c918f9 0x9042d549578c56) (w 0x18cc49049618bb6 0x46c06749958c5a 0x53c3028463014e 0xf1420c89910766))))) (q (q (q (q (w 0x26be2e7843b06ea 0x16342c78c8d1831 0x26be31689ae938b 0x126a360c4250d81) (w 0x27224e3c2d10a6e 0x1d2a4e6c4230a66 0x5c00c89d5801e 0x5c00c82b893af)) (q (w 0xb4616b82d1062e 0x1da24f4cb7b1a85 0x28ee00b800f0032 0x316a52cc2c113a5) (w 0x259a52ec3c505a2 0x261400780170576 0x325a15dc417078a 0x9ec1374985848a))) (q (q (w 0x524043817c94d3 0x28d2535c12b025e 0x9623bbc5890eee 0x28ea539c2990482) (w 0x175c3e24a7f8846 0x1262543c2d11503 0x4ec09c4aa98a42 0x12fa559c25f0273)) (q (w 0xaea25fc55b08fa 0x56c61a42bb881a 0x173c316861e956b 0x2b0e2208622956f) (w 0x53c16b85fb13a5 0x2b4e16889d2959b 0x16ac2e885d30be2 0x11dc1a48acd130a)))) (q (q (q (w 0x16cc2da8a9f06ea 0x3743fc85ad0fe6 0x2c4405c8cf68693 0x1b145c8830f049a) (w 0x2bfa566c58f0dba 0x1f9c26a8357077a 0x1f843fa82290fde 0x2bbe16387e695db)) (q (w 0x1fb45668aed153d 0x16cc31a87f50692 0x1e3c3f187e90fb2 0x16b43f987e10fde) (w 0x2b7a1a4c0dd0ff2 0x2a7c51f80dd0a56 0x1f641a4863d15e7 0x3743fc85ad0fe6))) (q (q (w 0x18361ba860c8693 0x2bd63fc85ad0fe5 0x1fd43f68aed1599 0x1e3c3f787f90fc2) (w 0x3743ec87e90fc6 0xd244d183c709b2 0x37454f80dd15ea 0x2b362938a3e8693)) (q (w 0x1f6457a8af30691 0x136454f434981ba 0xd2406e8af51856 0x183c3708b9095db) (w 0x14044ff8bef0f02 0x69426a87f1162a 0x37431d87f50452 0x2bcc4d18a9e95e7))))))) (q (q (q (q (q (q (w 0x2bd43fb83c90fce 0x3743ec87f90fc2 0x16c21a4caed0692 0xef41c34aed82ce) (w 0x2a7a579c58d058e 0x8a46244af581ba 0x2c665f685e69617 0x29661c3850114b1)) (q (w 0x17a4102813719f1 0x2c2c5c8830f055a 0x195c37f86db0ef6 0x81611485890d8a) (w 0x93401280b91779 0x13543e64b218b1e 0x1fd23e6c22906ae 0x1fb459087cd14ee))) (q (q (w 0x1e3c3f787e7078e 0x173c2dc87d90fc6 0x29de23b80dd0c52 0x1354593c8ef149d) (w 0x1fd411487e706ae 0x2cb606e87ef0b12 0x26742dc83ab03cd 0x1fda0f3c62f0aae)) (q (w 0x79c06e87d9165a 0x182c24e86bb14ee 0x2bd20f3caf50692 0x3743f081e709b2) (w 0x1aee3e282d083cf 0x260c63383a304a2 0x9f43eb8c9306ea 0x2bc3ed85351362)))) (q (q (q (w 0x1fd43e6824d033a 0x182c2c785b909ba 0x37431487e70b9e 0x1f5c4b487da8f9b) (w 0x8a452d899d833a 0x26c62e780dd0b1e 0x1f640bf827d15bd 0x324c3eb84dd01ba)) (q (w 0x1fb44d887f5138a 0x1fbc3e683bb078e 0x18a430580dd0fb2 0x1f3606e8a9f05ce) (w 0x110416b8bf5150d 0xdd460889310746 0x151e2a3866c9363 0x1df40af816f0dfe))) (q (q (w 0xef459085e90eee 0x2bc4d887ed07ee 0x14342818205049a 0xb9c3f38357149e) (w 0x1f8c3f485890b1e 0x1fcc26582290f1e 0x2c842a3420581ba 0x1e043be86c90dfe)) (q (w 0x1ddc2f4815f02de 0x1fb43f383f706ae 0x162410283bb078e 0x1fcc3c787e30fd2) (w 0x2a643ed420581ba 0x1dec389819d070e 0xf1c3f683f70bd2 0x18bc26e85b90776))))) (q (q (q (q (w 0x1fbc3fb82050fea 0x3742c685890fb2 0x79c3f08af50f9a 0x2bd206ec34901ba) (w 0x79e1e486311346 0xf2431882e70f55 0xd2406e81e7040b 0x79e2ec82d081bb)) (q (w 0x160a1a4c07d0391 0x308a2a3c5810126 0x162464d47778b9e 0x213c2928a3a8f57) (w 0x26c613c86028f9b 0x1cd24e2c41305a1 0x1cd600780170032 0x296e31786311219))) (q (q (w 0x179253bc2d70ead 0x16243be871514b2 0x5c3af4a598b1a 0x2a6622082d8950f) (w 0x2b7e49285ad1239 0x126257ac34d05f5 0x176c6054b2185ae 0x2a4e2eb8a92965b)) (q (w 0x27da599c5d91585 0x25a442c4b43815e 0xc5c2f04b5d9036 0x175c2ec80188bc3) (w 0x226044812896eb 0x2a1e0078019150d 0xe125c5c0c5188d 0x21c469e8b050c1e)))) (q (q (q (w 0xe160b680dd103e 0x2b9a5d3c5d118a9 0x2b25d4c413084a 0x9141be80d90ea6) (w 0x252430889868ea7 0x5b42c483bf07ee 0x2a442cd89f68c23 0x12da548c0c50b7a)) (q (w 0x154430a44b789b2 0x57c22a45519a1e 0x2eae13c8b5a82bf 0x2ebe0ac81650c99) (w 0xdaa5dec2271621 0x59c648436b84fa 0x9b4107803c9787 0x6241364bc984b2))) (q (q (w 0x1a7a5e4cbc904b2 0x83c6734bdd80fa 0x24ac49a8a52841f 0x2f7e2d880a494a7) (w 0x28ea4d8c5d51361 0x17442e986090852 0x9f431a89b70a5e 0x2a462028a9097db)) (q (w 0x185c2a7854b15f1 0x1c3615e870c95f3 0x206a5e1c5bd1785 0x10bc1f54bf187f2) (w 0x112e22582a887d7 0x19325e4c2411791 0x253c43b4bf9844e 0x308e1ff89f2981f)))))) (q (q (q (q (q (w 0x2ebc1548bbd0559 0x8f463c4bbd978e 0x30a65de8c2599ee 0x1b8447087bb1166) (w 0x1e044ef4c2d8d92 0x30a2616c905185a 0x1e04614c6e10d92 0xda2623c9df188b)) (q (w 0x8a458343698822 0x31761148d3a98ab 0x20f262fc7af199d 0x311c4094c6184f2) (w 0x245c47487c31176 0x12b653884ac98cb 0x101461487811385 0xb6a63cc81114e3))) (q (q (w 0x2f0c4394c7f801e 0x164459f4bc38ffe 0x32164a189790952 0x21625dfcb5f177d) (w 0x223c0358c8d833a 0xdbc21a4c8f929e 0xb1c4234c9194de 0x14d44d84c9790a2)) (q (w 0x329e041869e9937 0x180a65fc4291705 0xac16e4cc58c6a 0x25364a689c2998f) (w 0x32e4667c4dd02fd 0xe1a65cc5e3121a 0x312c631410f821e 0x104453f43878452)))) (q (q (q (w 0x145e3a8851694ff 0x29ba3a8c635199d 0x1bc3264c4b86e2 0x1e043708bc70d92) (w 0x1be2de83f70bd2 0x10a402d8a19001d 0x175413d8b5b082a 0x3356083800e999f)) (q (w 0x9240818273002d 0x105428e8ae699b3 0x18d463986050c06 0x337e13e883c99b7) (w 0x339643788b510e1 0x218c26c84d515fd 0x32fc5744ce790de 0x21c431a89b715d3))) (q (q (w 0x265a65fccdf107a 0x2cbc1554cf98c6a 0x2be2597c2290a8a 0x250c4bc82e30b22) (w 0x1b5c1ab835b06a6 0x8a421882ab068a 0x2c6c51a42e38a8a 0x2be611483bd1892)) (q (w 0x321258dc3bd1469 0xc7c28b4c858a8a 0x59c1ff894c8a2f 0x91e123897699f7) (w 0x14f267fcb770ffd 0x77c007453d8666 0xde415e826d0d82 0x9dc2d485a106ee))))) (q (q (q (q (w 0x337460849339266 0x186a66ec99305ce 0x116a686c3430682 0x5be0b782ab010a) (w 0x57a625c0b91895 0x112c53c415f8862 0x1dd43c089790dc2 0x19b463d864c8897)) (q (w 0x232636488c898f7 0x2aa2687c0c50d3d 0x2f3c6874aa988f2 0x1b2436682a9049a) (w 0x1e34116821f0dc2 0x1b362e48b13160e 0x2fe2687c15918f5 0x1b8436482ad184a))) (q (q (w 0x89c10d8bb897f3 0x3ee34980fa9773 0xd43dd85630f1d 0x22cc51187e28d27) (w 0x116215ac2b50562 0x1b9416782ed163e 0x7c321863f0cfa 0x166c11d823d1446)) (q (w 0x2c7e5ac84328c7f 0x3545acc23d1895 0x34865b2867f1897 0x146321866300a1) (w 0x13c331c19516a5 0x7406181a50092 0x105466c875e96a7 0x25745ad8ccf0852)))) (q (q (q (w 0x181a4aec5d50bc6 0x34ce2148d318a72 0x1f6269ac4790929 0x2a7a69bc7db033a) (w 0x1c024aecd3712ba 0x19442178543064e 0x8f44fc8617071a 0x842ca859b0476)) (q (w 0x24ac49a8117049a 0x1b5c36c89790d32 0x324c0b383f916ee 0x26dc3fa895d0fae) (w 0x1e3c3f187e90baa 0x2c543f9495d9a6e 0x2a7c62a85351a77 0x10545434d3f8fb2))) (q (q (w 0x324c5764d438852 0x18242148aa295db 0x1fd431a89b70a5e 0x1f7c57687d71a7e) (w 0x1f7a4aecd3712ba 0x9f413c87d715da 0x2a1a4aecd3712ba 0x2a8e2ea8d33020e)) (q (w 0x1cb469fcb1b0fcd 0x59c1fc81130d32 0x1fd455187d71926 0x3bc69b8aa5136e) (w 0x9042ea828104de 0x34da551c287014a 0xa1c0528aa304f2 0x10c4580495d92ba))))))))) (q (q (q (q (q (q (q (q (w 0x8be35e822e9547 0x28c421880271405 0x186451182b50d26 0x8f44bc89350d12) (w 0x1b6c2ca859b0476 0xaa461f86d70db2 0x1af60b683bf0186 0x68c3314d3792ba)) (q (w 0xefc0618c2f034a 0x198e49a8849103a 0x2a9c53481070bc1 0x1754699806b0482) (w 0xa2414586630bc3 0x5b45a480a50502 0x28c40f28aea8cc7 0x1cdc2d5865d09f6))) (q (q (w 0xefc1c4845b06da 0x14cc3f54aeb82da 0xfa430384f3159e 0x29a4136810715d6) (w 0x24d42ea80c30482 0x19e62a1867895d7 0x198c1ad85e115d5 0x2d240528d370502)) (q (w 0x1e6a1adc95d02da 0x2d24052835b0bc2 0x34dc140895d02da 0xefc57b87fa86b7) (w 0x2eb456b8ae08cc7 0x79440e84e10092 0xefc120825904da 0x1406a4ae18bc2)))) (q (q (q (w 0x31cc6828ace800b 0x29a442a81070c6a 0x2b3e2ea82410bc2 0x1a4c518863f01d9) (w 0x1b6c36f86890e66 0xad41fa81710356 0x24d4529835b15ba 0x5b41df80c31256)) (q (w 0x14570435b92ba 0x2dac58880d30cfe 0x1a4c51880ed07d6 0x1a1c396830f02e2) (w 0xefc061835b0db2 0x5b45a480a50baa 0xa24145828112ba 0x19e437d40059a6e))) (q (q (w 0x72c01387af06b7 0x202c1368a230a02 0x16642cd86070f26 0xfe41fa82370b2a) (w 0x2b7415a8b3d07d2 0x30c495893514a6 0x312a31fc5d5077e 0x19fc3fd867987f2)) (q (w 0x28c45b582291622 0x1cb45eb830f0d26 0x1431f86d90d0e 0x2d2405283bf0186) (w 0xa2c140895d02da 0x41c5c440059a6e 0x6ac3038a6909e6 0x294c56e83e9046e))))) (q (q (q (q (w 0x18fe2ea80c31256 0x7942798cc5106d 0x1754120825904da 0x18fc3438a3101a6) (w 0x30c56781e9033a 0x2264302463f877e 0x28c244cc3e907f2 0x1cb415686931a42)) (q (w 0x226452986d90d0e 0xefc06180050c7e 0x5b45a480a50baa 0x34dc145828112ba) (w 0x30d43448662800b 0x1ff40b881a90db6 0xfe411d87931016 0x24d45298add056a))) (q (q (w 0x18fe1df80c31256 0x1ff4331c67f0cf1 0x1a4c5188b6b1622 0x1a1c396830f02e2) (w 0xefc061863f0db2 0x18fe144828b02da 0x18d45c681ab1025 0xfa41fc88170ffa)) (q (w 0x22661df80c314a6 0x19e43fe819d0ff5 0x2dac03f8b110cfe 0xab43498a3101da) (w 0x226436c86870e5a 0x1413c827b0c7e 0x2942ea8d370516 0x30c1df816d1692)))) (q (q (q (w 0x34e4155400592ba 0x1054688463f8ace 0x1a4e66783128cf3 0x336450c805b0625) (w 0x175403587c11476 0x18fc0aa86791133 0x34cc3e0876d00ae 0x269231fc8110baa)) (q (w 0x2b742cd89f916ae 0x1b644bc892b126a 0x30c11289270dae 0x191c38e840a8cf3) (w 0x2da444c8027079a 0x166c11d823d1446 0x24ac49a8a5315ba 0x30c3df88b70bc6))) (q (q (w 0x1b6431f471d821a 0x19e44278d330e3a 0x13dc08685d50bc6 0x213c4e889088c7f) (w 0x242c418819d034a 0x24ac56e859515fa 0xaa436b86d912f2 0x1ca421946799646)) (q (w 0x18641ea871d8ca6 0x1b2c4bc825f119a 0x8e435f816902b6 0x22145c08c130b92) (w 0x1efc47286790c7e 0x2b7231fc0050fde 0x67441848999a26 0xd6a493c84f119b)))))) (q (q (q (q (q (w 0x8f430386470a02 0x842ca85990476 0x2b741f483f10806 0x1a644958a530222) (w 0x34e415641118186 0x22dc47281110db2 0x2c8c27b85670f7e 0x72c49385e11022)) (q (w 0x1754137826d01de 0xa0414380a50482 0x44600287ef0c7e 0x72e5b483d30815) (w 0x140888cb91929 0x221414386788223 0x9b6493827904fa 0xd6e1b7837101f1))) (q (q (w 0x1a340618a2f11a9 0x20c43f78b810d8e 0x2fb413c8b23110a 0x444136890d124e) (w 0x20ba002c0050fde 0x9b60028111966a 0x212a171c4cb05c5 0x7a40d28a1905e2)) (q (w 0x27bc4d580570baa 0x34cc41782410d36 0xbc6002826d0baa 0x24041f8c1a50afd) (w 0x113c36b89791626 0x100e41788fd02da 0x143f682f1014a 0xb8c597426d84da)))) (q (q (q (w 0x22cc3dd83f11202 0x5b4088882f11c2 0x44c1f4884a85c7 0x55c36c8699034a) (w 0x4440f4882f0176 0xa04120826f01de 0x1fb40b685d505c6 0x292171c80f11fa)) (q (w 0x9b440782e315da 0x442136c00511fa 0x9f408842e384f2 0xbc4201827e85e3) (w 0x1fb413682e3014a 0x26dc088426d800a 0x2b52088c2e30baa 0x66c0d680b30356))) (q (q (w 0x22cc3dd88ff129e 0xcbc6138b8c85c7 0x24c22d81bf07d2 0x16042c183bb069a) (w 0xb8c26e85270b72 0x185c10084e90a7e 0x25e4495873313f6 0x1b5c36c86df0d96)) (q (w 0x17241438239089e 0x32d44818111014a 0x1fb447e816d04da 0x1f62002c5e3000a) (w 0x270c3c086e11722 0x1af43f787f707ee 0x23ec4854111800a 0x1b644848545128a))))) (q (q (q (q (w 0x20c45c881a512d6 0x4460028111121e 0xc3c037c1a300dd 0x270c3c086e10fb2) (w 0x1e3c3f787f707ee 0x30d20dfc7e90fc6 0x24ac344826d95ee 0x22e436c86db032a)) (q (w 0x20e40b6822917ae 0xefc46387cf11ea 0xa240df80c319c2 0xb8e00281110516) (w 0x27cc12683ef16f9 0x1dec4e142f19256 0x30d44cd865707de 0x140c17886d9176e))) (q (q (w 0x30d21f8c0c30a1a 0x1e0437086c9176e 0x6540d183f113fe 0x22dc47288310807) (w 0xb8c0df890f0f7e 0x14088828b0512 0x112c0b7806e8223 0x1e3c3f187e90fb2)) (q (w 0x1dfc39987810dc2 0x1dd44bc8a790862 0x1ba0b7c3f71386 0x1f8c3f487d90d52) (w 0x270c3c086e10f1e 0x1fdc0b7828b07ee 0x114076406f8fde 0x9bc3618cd4808b)))) (q (q (q (w 0x137424a859f17a2 0x24840d289171102 0x2946708aa50482 0x9dc140816d1692) (w 0x67442b8b49014a 0x158a0b7cce102da 0x1b643438bbd0cc6 0x5bc40c83f914a6)) (q (w 0x23d43e783bf0186 0x1af441c828b19c2 0x14088806f19c2 0x138c1f7870282df) (w 0x270c0ad866d0652 0xaa45e38bb713fe 0x25e436d877b0c2e 0x6fe2de86bf0cae))) (q (q (w 0xb8e3b682330dd1 0x2c8c205c4051299 0x167c171444b9022 0x13a626e852b092a) (w 0x2e0405281a51212 0x23940ce81bf109e 0x112c3e087bf116e 0x2eec0d682f08897)) (q (w 0x27fc1f784010a96 0x25e44a289f30c2e 0x15fe2de86d70db2 0x112e486844b1061) (w 0x12542cf82e318f1 0x242442784dd0a56 0x22dc47281a5033a 0x1a1a2c0c7c10f7e))))))) (q (q (q (q (q (q (w 0x1604418463f93e6 0x24342258287014a 0x444037816f121e 0x2c5447f406f800a) (w 0x16f457e85091202 0x6745dd41118a02 0x2cc61f416f834a 0x6b40d7844b8f5e)) (q (w 0x5bc37d8bbb0336 0x6a422586508b03 0x1bec08885810332 0x270c27183290e02) (w 0x25e44a2861713fe 0x256c36b86d9085e 0x238445987bb172a 0x2f9467b41118b7a))) (q (q (w 0x140c49589450f46 0x68c5eb8a130db2 0x22cc3dd882f0452 0x23f448285bd11c2) (w 0x112e03780050fda 0xb8c2c0c03b1791 0x14ac51f84950b3e 0x23fc42684dd04ee)) (q (w 0x30b40d2819d101e 0x20bc14380a50502 0x2414088844b1206 0x1403787ed11fa) (w 0x185c5518618800b 0x116c0b58be080df 0x15242a18ad7112a 0x164c30c86170862)))) (q (q (q (w 0x1e9c44888970712 0x2252088c3bf167a 0x17544ee42e393b6 0x10a420a8ae48897) (w 0x82404782348cc7 0x2b9422686af143a 0x14d43b18d1f0baa 0x67444f884116b6)) (q (w 0x9b2104c5e3034a 0x10c42a488230346 0x165411d89f90c2e 0x44438c86c915ba) (w 0x294c343872d0f0e 0x30c3d38891112e 0x332c1044111877e 0x200c4118209833a))) (q (q (w 0x159c08883e907f2 0x1444e87e11136 0x9f417188028223 0x67444f88410ea2) (w 0x9b641188a3034a 0xefc0618a530d0e 0x1b1c346826c85c7 0x200c22588771702)) (q (w 0x32bc17183e907f2 0x226c061811104db 0x178c002889d0fc2 0xb8e29986068223) (w 0x225233cc5430df5 0x1ac34946bd9912 0x82444f88410cc6 0x208c3d481a5033a))))) (q (q (q (q (w 0x159c140827b1816 0x22f444a46938baa 0x208c401889b113a 0x2952349c7e10d26) (w 0xe3c38a88950de2 0xfa43318aa90582 0x226c1df80c30412 0x228426585670fc2)) (q (w 0x6744208535162a 0x2d4a104c1a5113e 0x58c52f86c70e2e 0x225c1048803181e) (w 0x1f841df80c30f4e 0x208c43b82391136 0x1a4c43b828d051e 0x9b40888005113a))) (q (q (w 0x226c3f080c30bc6 0x9ba088c005113a 0x8262ef81070f6e 0xefc08884611149) (w 0x143f0889d1136 0x4463a9875e800b 0x9b631a8ae919b5 0xa3e4388b0510c5)) (q (w 0x8c19382210ccd 0xab41548bc7176e 0x24d436d8117071e 0x2f434386890d32) (w 0x199e568886288c3 0x218a16cc41505b1 0x17142a64693946a 0x1c2438387030cd6)))) (q (q (q (w 0x1be176806f06be 0x153630285d5107d 0x1716156894b0225 0x295c18d82b100dd) (w 0x2dcc68680ed071e 0x25e449a8689077e 0xfac36b86d90db6 0x295a037c3bf08b6)) (q (w 0x268439686e9926a 0x30820afc43102be 0x5b457b82270d12 0xefc0af806e8e13) (w 0x1be36f873302da 0xb8a0afcb6714ad 0x13c46a42e38852 0x184c3998a168ea7))) (q (q (w 0x13442f289810efe 0x17961fb85bd0a12 0x20fe1be80d90765 0x112425c4dd10d9) (w 0xd468140458182 0x1a940e380eb1103 0x19743898bb717ae 0x270c3c0877b0dc2)) (q (w 0x22f61df816d07ee 0xb6a48bcd150cd9 0x126c50e81f70056 0x339a015c52b09ba) (w 0xd5c57c87310a8a 0x207a16dc8631636 0xa2443287dd117a 0x25241c080050516)))))) (q (q (q (q (q (w 0xe0400287dd0b7a 0x22f63998b6a8e63 0x21c405e8c2f10c5 0x20f42f089b70ffe) (w 0xa04143885b0baa 0x2f41fc85c49297 0xfa416d494d82da 0x1ffc0838b29105a)) (q (w 0x21b43a88871129a 0x3bc4a582210342 0xa041df816d04de 0xa1c42d82410baa) (w 0xb6e04f888081df 0x8842e28af701ce 0x20f405e83f908c2 0x3bc13d82790ffe))) (q (q (w 0xefc0b688650f3e 0xa1c42d828b0512 0x1ba077c7dd103e 0x2f41fc8cff0e12) (w 0xa3a037c3bf021a 0x3bc03787ff04da 0x1439888730fba 0x80448b426d8702)) (q (w 0x221c37c867d04c2 0x218a147c3bf016a 0x2c3c1f5828f1912 0x25e434487330c2e) (w 0x1b6c36f85c90d96 0x64c5ca80a50dae 0x9b466f827b033e 0x217c3cf806f0ffe)))) (q (q (q (w 0x1f741df816d10ca 0x14398887301de 0xe04002881f0702 0x16841bf8cd880df) (w 0x29ac66980ad00ba 0x5a433640ef8206 0xe04002886a8327 0x130c65d406f80de)) (q (w 0xfbc2f4419f8a8a 0xacc15b84a684db 0x1dec39e8a24851f 0xe321bfc9bf0a26) (w 0x43c12f447188e2 0x122464085990b2e 0x35c07e80ac821f 0x35e1148782815b))) (q (q (w 0x1a7a07ec33b0369 0x2f1c5c882ad0516 0xa1c366433b8452 0x251c3b344a78472) (w 0xfc22e2c1570a27 0xa2c1f8c1a3032a 0x20144b58bef0512 0x8a43ff87931016)) (q (w 0x102a366c5bd0b8a 0x2dec178440b82c2 0x301c1648709928a 0xf0453684010186) (w 0x33dc05c87088593 0x3564398c6fb0346 0xcec04185750eb6 0x29c40378449055a))))) (q (q (q (q (w 0x8a45f7850d0a06 0x33642ee80168ecf 0x17a41f787308f07 0x1fa43b386d9128a) (w 0x16f43ee878f0fc6 0x15145f7850d0a06 0xfc2398c2290996 0x20f4421879b1092)) (q (w 0xf045a181309017 0x15d41ae841f00ba 0x35641b7870b15ce 0x31c432983cd07de) (w 0x11241568bb702aa 0x1b34286850300de 0x35c144828b1016 0xc341148bef0b7a))) (q (q (w 0x218a416c5450996 0x15d41f78c7106b2 0x1b744a286ff0bd2 0x1434281882d0db2) (w 0xc344058aa704ee 0xa2414586cd0502 0x15145f785bd01ae 0x2fbc1f882290996)) (q (w 0xa2411484cb0a8a 0xfc62de80d70516 0xcc01b84ad0391 0x2edc52044ad8072) (w 0x1d243a386e1180e 0xadc42f828f0e8a 0x11241f882b30562 0xa2c14484ad00de)))) (q (q (q (w 0x2fbc28685bd01ae 0xace11484cb0a8a 0xfc65a8897d16e1 0x132c1f882b30e61) (w 0x2902159c5bd0452 0x8d2366c049009e 0xacc052473183ae 0x100a159c229160e)) (q (w 0xbc2201c2890516 0x1b640d18945176a 0x100c4b58b910a86 0x22fc43787f30186) (w 0x16f415987c711da 0x1b640d182f08567 0x28456e42f1855a 0x1e041eb86c901ee))) (q (q (w 0xdbc34885e90eea 0x5a4638866d07de 0x30c53885bd05e2 0x2861458289050e) (w 0xbc63648bb717e5 0x17a44f987810db2 0x282348c0c30b7a 0x1a44200854b0c26)) (q (w 0x1ebc39184328143 0x25e4495861515ba 0xab436b86d90346 0xa2c2de806f0892) (w 0x307a3a2c69107de 0x33dc3d78c3506e2 0x31c423981a3032a 0x1d140b487499622)))))))) (q (q (q (q (q (w 0xa2c14485bd0142 0x28634883ef0802 0xfbc05082270e91 0xa2414586910802) (w 0x2edc55a40a18b7a 0x15fc348c2a9178e 0x67456e823b0346 0x30c2bfc0a1037e)) (q (w 0x230c48d88710fea 0xace15987cb11e2 0x27b43a2c0270f5d 0x1dec364871315ba) (w 0x30c1f785e90f02 0x1bfc1ae85728e93 0x2dec5f7877d0992 0x1c2c3a48c710a06))) (q (q (w 0x15142de8b110ca6 0x3921aec28b0512 0x741f7864b1a02 0x27cc3448b7b0002) (w 0x1b6436d89450e12 0x30c1ae8169055a 0x1c7459f40018516 0x27cc2f5878706aa)) (q (w 0x417e84010a1a 0xa2406185450b7a 0x8ec56e40018516 0x11cc27686c9039e) (w 0x303438187750f02 0x8b433686b3044a 0x10cc59f41cf904e 0x209c4ff877512f2)))) (q (q (q (w 0x2c4432987290e92 0xa241458001045a 0x56c0e740018b7a 0x2e045da83ef043e) (w 0x25144f982a70552 0x1e343c386e10d92 0x1f64061800115fa 0x20dc41a8545103e)) (q (w 0xacc3cb88251056 0x603784490b7a 0x167437f84730a31 0x30d41b886bf0d8a) (w 0x19b43718cf70f5e 0x68c0d2819d1622 0x1514144828b032a 0x3920e7c2290996))) (q (q (w 0x1b6c34486ad161a 0xace0b48bb70092 0x73a1aac67b15b9 0x15bc2ba831f0b8e) (w 0x2c441aa86c50dfe 0xa04144828b0566 0x30c2a284cb0452 0xa9c4d28c38839f)) (q (w 0x73e2a28229039e 0x73a18fc04f0391 0x1fdc0e7c0a50482 0x24741148b0710e6) (w 0x1f3c46388f51242 0x31c2000c0011072 0x25142f48b7b07de 0x29c42de833b0db2))))) (q (q (q (w 0x1aac1a482ac8677 0x13543f343498db2 0x13b60d288ba86bb 0xab40418b27153d) (w 0x6da28cc9f30db2 0x150c03e8703173a 0x1aac1a48767055a 0xcec14482290db2)) (q (w 0x1c220dbc06f0892 0x14641f781b70346 0xcec11485bd093a 0xd2603784490fc6) (w 0xf5c5ce864501ed 0xab41b7861300fa 0x1b8435881b70ece 0x17a43ba8781128a))) (w 0xa2c14382290b7a 0x1bc224833b14e2 0xfb 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,76171182108774759794384961),(2,1008922873287327797),(3,14942159955973048942596),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1080952980809744496),(21,72846230195433653658820765),(24,3286111874179291240596150509764612),(30,126455515504802),(34,84628054382809525573066757),(40,1460496911638618596537382763282436),(49,14942214005766452543494),(51,9224218816401005355167),(53,102815948365981),(55,1008876143438897217),(56,17614157431096965618529854730591666182),(57,95668115996806),(62,3506508441884340211302494319429598706084306344352864847018450683303084036),(68,66498631538489677579452561),(80,11602063203519342798514734794848877700089374777350),(82,1523770),(86,7748434239113395339411),(88,540414922989025975471548744363363857907716),(91,1711436585461456925),(100,1703885825068828578298268649308164),(106,152834129715218),(107,38387896287281848531796009),(110,974901),(112,108203546859990918712041510),(119,4543804501661673148192130451275923),(120,85837127659277656353087508),(121,140202431004822),(122,1157541660923494484),(125,14610226662232278917138),(126,21103076621985871698679991323070693382),(127,141295700901984),(128,75566055071195379098968221),(135,32522202984711265906358237928279657353968246808605),(136,76775054659740564360036376),(142,1711436585461579853),(143,1393962651480148996154906571809232578257690630),(154,633901773896604304574244364498),(156,49479902519319),(167,990910679573217413),(169,1031441425878114438),(171,11806425149668885504025),(175,31058292606920534653843129826186277166925872332820),(183,2271899778577406285425517808492585),(184,11806425167262682292249),(185,1947304459941199242945950717706246),(189,15033704604),(191,9445872508951737442492),(200,9261323995171387654307),(201,970568567251504534098876243974),(207,4686036006804967432240),(215,1393944955634238029669111417719567076481351684),(218,1324083581899038754),(219,1401969477739353375462632295693392560255849122738865771037590057844742),(221,127006143783075),(223,3445638017386958081052632445916876078267441158),(225,1085496718316232877),(229,473729549459023703516738106775474431811604),(231,95044010419391737309582154341788020175805362789883910),(233,479164099986054271972977220619578732912660),(240,1058449279075770522),(242,128654404575399),(243,9408970009756571443397),(247,1711436585461620813),(252,108203214755541699262816303),(257,84628054283725385901481992),(258,17114644705),(259,314474553301111536276256333856),(260,66195699233428501764817028),(261,84628054283725385901482004),(262,140753059455189),(263,15436439719),(265,1067479020399337635),(266,76775645036654204836135110),(273,309519165960714326864380141609),(279,2271823009066154195719340926566406),(291,1139534964633067683),(309,855787295844155546),(310,1711436586065551445),(312,9445881516150992199878),(313,75566534542408513138040986),(327,13208400242012188368963),(328,34897455101275552323147618288940118525485949198342),(333,1148522920890466438),(334,1148557009979408572),(337,1153061709118423103),(343,1022641234502095135462077472788),(345,3854098562782272578833106396676113),(346,1531340427444641845),(348,887298196832829572),(349,1053966022762799317),(350,950348591616016516),(351,1022406185653944452),(356,69288544861289337764097563979617083398),(359,11953940561512800755716),(360,1053968221517553861),(364,1139532766213791901),(365,2877899257576035639312),(366,125358017388676),(367,125358554259588),(369,9335178527111715979421),(370,459406197741830160),(371,1884359),(372,3579430236418928457734845906412319920512770068),(375,279803768798005839645829832729),(376,4828546918014757342416161802763305291887091718),(377,106390084249006641569308697),(383,140753663484129),(385,14942340130748496445506),(386,28135166616902664084414316646513818551424854835204),(387,923326993851793540),(390,38388006967750141697073197),(391,1441214009675620369),(392,986377388634980484),(393,1058434982672908420),(395,128657491853447),(397,12544182333624384331796),(398,1441214007527809041),(399,89464347903039054343880729),(400,72846340952479082132275244),(406,128452353245149422426816524),(418,279807698175818435469571915808),(419,9372085521654668328988),(420,11600862608276230546995362374684130611423993638441310054678534),(421,2150158270771006118239078453493766),(426,983017481616946023962197041158),(429,10404346509172259651611),(430,62129453735960),(431,12396716465226405969936),(436,1139539363417989184),(437,9445872493554614640766),(441,1787978535727161362),(447,38388006922709196346040365),(450,594249606642517281868748431385),(451,2292152473993263838378639399133216),(476,138003609075862),(493,121510733480134),(495,5071181823651981825033096855437474),(501,106390158035981287140532256),(504,38387896309805346844172336),(505,208915598630941),(510,106389641527145573267013661),(513,1416267480067224677136092697272646846776549382),(516,2150173130585465956269840052797468),(517,38388006841624610300207129),(537,1576312652513886238),(538,1576329145188302878),(547,9408924972660920434854),(549,1153060607593242781),(550,990908478737612924),(551,1441221704109482016),(560,3133427579123855402170244827257285444032995334),(563,51176860029092451087154848689996038150),(567,2048768509300306193827614299308036),(568,7221379650771543236788617770205204),(570,14647192232167689969698),(577,1053968771944571042),(592,102767106765392143265890329),(594,1711436585864405093),(595,172882219830603100732315565182195807223814),(598,35667370430758766072111111),(601,279800140950478200850467782681),(603,1144046262251462854),(605,1157557611426275557),(607,1148547113099509926),(610,15435898981),(623,9408924976504311513222),(628,8892362070658620039302),(630,125348822294569),(633,8744815141316982169778),(634,1126031314254446770),(635,1008859099062509593),(639,596749063320563530166000779398),(643,208915598762029),(649,1445724208050642973),(650,123151275696153),(651,2515296122368746757361809918279724),(669,14295400541),(670,8855504637150434468012),(675,9445818464107210014865),(678,9445872497403911159852),(679,14093884496543895527471),(680,519972560624373217060128007931353023217730),(686,9445881521098995515567),(688,1080995317913796782),(689,84628386424216047893815318),(690,1080987070099333232),(692,37726371512884956802973384372658518878577282498566),(701,77380144799410672119316625),(703,95044101763242709361546858318236211422539767932420102),(704,9224407969235293659271),(718,15237560108916392214578),(727,9445881521099397791878),(728,4685765761137155244052),(738,309521886228190317278174355481),(752,9334908288592877297821),(754,172884213875433257170070192198125877534745),(774,76473782489601626667851933),(776,38388006994764591360647193),(781,1720444884026638398),(782,102770058244438989998563353),(799,1265580220942295060),(800,14352044320389790793794),(801,14499438098204019703812),(803,14647012050793696116740),(804,29319919509901366918627353),(805,14794766178158820032578),(806,14610172612439680614406),(807,3318039),(808,15089733908562725355524),(809,15089787958356128956422),(810,139105066270805),(811,3449141),(812,3481897),(813,77380587633865579531305157),(814,3547417),(815,17181769953),(816,193140408490553001469529890820),(817,1139539363417530432),(819,34155733455305279782854681),(820,3350797),(821,14351918195407746891782),(822,14462598659850004201478),(823,14294949909),(824,14794640053176776130566),(825,129661279064764051601522700),(826,1062977070777868421),(827,1837518131628236818),(828,980486898678258051896658460738),(831,3252503),(832,8707908163813372534997),(833,990912329042010260),(836,3449113),(838,3514649),(839,1711436586065731685),(840,29233467234255035787633120310517851916065545699332),(841,106389641527147773028630560),(843,28683330126454147512456834814838538996538088325138),(844,3416349),(845,1126003273486426285),(846,3547421),(847,1947304454500553425822304321011718),(848,435612607512698110753791341375549239140358),(849,9445872506202488266909),(850,12544200349672429264915),(851,3252519),(852,1441205211434917905),(854,3449129),(855,8707786544080223551645),(856,3547433),(857,3219755),(860,3481901),(861,75566313316601913243377842),(862,84628386329627260170215444),(864,972894631258988677),(865,1044961021390069893),(868,3547445),(869,3383611),(870,15952379017738503676527144149654249478),(872,311984466277949301900057903110),(874,1148547663124029610),(880,3547457),(884,15385138550811373772820),(887,3449161),(888,3481929),(889,3514697),(891,1148557009375518910),(892,1825580282690812405835944039596036),(893,14610298737421724516418),(894,1441187618107891729),(895,3481969),(896,15053020595190753755202),(897,14499618272979467206722),(898,89070240825416),(900,567611759503682254963597924585465068961796),(902,66498779121444518171295876),(903,774708206148550700),(904,3837305613436584140808),(905,3449173),(907,3514709),(909,89070240825384),(915,1144003375592931454),(920,8855279425829293351056),(921,3514721),(922,1053967671761666148),(924,12987503176741796053024),(925,3416421),(926,3449189),(927,37782916823603376439337033),(930,14647025579187113451526),(933,1035916984536039526),(934,954852191243370580),(935,89070240825396),(936,139104396026044),(937,1008859095840792585),(938,8670987626027421057187),(939,89070240825408),(943,89070240825368),(944,1134996176338190460),(945,1139539913710731452),(948,1008895386771816544),(949,9335119983066211024940),(950,9224214305103387164806),(951,8043699253277296517184),(952,1053962173800874068),(953,125354794983452),(955,140204713033918),(956,990909029164671124),(961,65893984287358909412515987),(962,1130522268021661844),(970,1144039658133823529),(974,1080989263283986472),(977,980563363679120083354257047618),(978,139649520484405),(981,1711436585864274005),(982,124809469542550),(983,14647012061241271173124),(986,5152286702964014169661390554677405),(987,986391134744920196),(988,633901773896604307323023433938),(990,140200283291802),(994,1126029114828538034),(998,76473302856242410617045036),(1010,65893984296366659362726035),(1013,15302230069),(1027,125349157838889),(1030,1053962173263609884),(1040,1013405584475791494),(1055,14899937427),(1058,122060287819967),(1061,132506788331572),(1072,1130524467246309524),(1075,9445881522746786422941),(1084,208915598680155),(1085,26598766387492194846162952),(1086,619026846056096037842839535750),(1087,1035948870507216980),(1088,2877899257575767162896),(1089,2292179711696442697310855957446664),(1093,16175136993),(1097,13904122818233013486354436),(1100,983017481616946023962465476614),(1109,85838345315541998721253396),(1110,1387229645803790386),(1111,1148547113166889158),(1112,140753663484120),(1114,139104396042456),(1116,26598766346968594762637317),(1118,1932097572362117152),(1120,2398342471100536193044),(1122,2398342471100536168473),(1124,8783315865663790818708450791825458),(1126,123151745196077),(1128,693323193438320831176116510745),(1137,1153060057568477296),(1139,1135039612349775996),(1141,9445872506202757030113),(1143,15504023661),(1145,1085464828586475654),(1147,16175112417),(1149,1711494867362766973),(1171,123156845822005),(1172,140200551514246),(1173,3416373),(1174,208915598770235),(1175,118761551610047),(1176,14497235079),(1177,534854480056560543610554261638),(1178,3416405),(1179,1148522921024913564),(1180,16980598910),(1181,140202833756358),(1182,3481957),(1183,170159296240658023963203384199824009117700),(1184,2629929),(1185,3383655),(1186,3416445),(1187,3121473),(1188,37783433305407044301864985),(1191,169328750534676),(1192,3121461),(1193,209460522270740),(1194,37783433354950488090910740),(1195,9408979025752724644060),(1196,132506520928429),(1197,314474553264218049226805329945),(1199,187470289715220),(1200,140202900865211),(1201,217903139613466025860607934472),(1202,16020111928430140967780360),(1203,122060287942854),(1204,9445872513899337982109),(1205,314474553264290115616936280105),(1206,1126024166355148978),(1207,9335178530960543547549),(1208,137454121820338),(1209,2109598406346506581414622848909320),(1210,124825944802264998271008806),(1211,1139534964633067698),(1212,3383679),(1213,106389051217824416216391709),(1215,314473646385435442063478226985),(1217,118761551610006),(1218,13356130436),(1219,37783433305411993916342304),(1220,2892097),(1221,11843246596168608317472),(1222,117112082825364),(1223,4612172457769041264672),(1224,139103322153108),(1225,14765695124),(1226,1157565307067269232),(1227,140753663467736),(1228,8302007727800892760212),(1229,2150158270771006118235229424582662),(1230,633901773896608716352905248792),(1231,1004422574141300882),(1233,140752992379096),(1235,1157541660923265108),(1236,7859114700806403817619),(1238,633902377584678750413574733852),(1239,140204712927445),(1240,1153060608666984621),(1241,70730573135648049870381204),(1242,85838345315523856779345932),(1243,1139548160852983981),(1244,37783101313563760603562032),(1245,15385147560759205765140),(1246,208915598639163),(1247,1711437685778587693),(1248,99136086609449551411879961),(1249,208915733127260),(1250,8634107672321068671133),(1251,1044961021927202989),(1252,1153061709319864540),(1253,1153060609606656197),(1254,9445881522747860492493),(1255,1153060609605869661),(1257,1062977070912282820),(1258,70730646931626592939688038),(1259,1053968771273293926),(1260,140204712984792),(1261,84628386370159656615223316),(1263,1711437685778554909),(1264,1139529467276009620),(1265,176480140107884),(1266,1153061709118447806),(1267,1148557009979449534),(1268,517249969381994379188554927942267813642246),(1269,111225861386506744800010320),(1272,1053962173263855674),(1273,1878069770264682516),(1274,9335178533710127923373),(1275,37783433282890696774795284),(1278,139653010940059),(1279,208915733127276),(1280,111225344855152483302383633),(1281,19948530537359028045004804),(1282,1062978720246833348),(1283,1085496718383685828),(1284,990912329042010308),(1285,123709756735686),(1286,9408979020804519690448),(1287,8449599696438547857613),(1288,995382389537726610),(1289,37783433354953237272592409),(1290,209461327675440),(1291,106390084249006641368277017),(1293,2629913),(1294,8707786544080424902813),(1295,1031448573777649837),(1296,9445872497405053075629),(1297,102761941677051505598177305),(1299,106389641527147772021833753),(1300,30528955996465789566951449),(1301,139653278580789),(1302,102762421346442267177754644),(1303,84627943648301887787311124),(1305,1441187619047448601),(1306,106389641527147773028802592),(1307,2695489),(1308,279803768023152512159233417241),(1309,1053965472738410592),(1310,84628386424220445135052825),(1311,132506990731493),(1313,77380513734289947086135456),(1314,1261056275853246471),(1315,17181769941),(1316,139646433271849),(1317,93393356884358187906007048),(1318,120960574963908),(1319,37783433377477285340905520),(1320,10921224649951651635208),(1321,15384998937023700443156),(1323,12544339963460102823956),(1324,8600316145950451930747162090733653),(1325,141304357847136),(1326,8634107674520561860821),(1327,26598323611591230288461832),(1328,1153061709118161007),(1329,26598766324441800062976008),(1330,29319587364910404303265800),(1331,118761551593620),(1334,4612100397977322299417),(1335,27808540860944495759736852),(1336,21104029944759379108411043335368843270),(1337,140200283259030),(1338,1126026914529951907),(1339,8449568160792372723776),(1340,14093884498194169839678),(1341,118761349890143),(1342,118761349439511),(1343,9335106466769972928608),(1344,1148547112965390514),(1345,111225344855152483302449200),(1346,15385147558010628513860),(1347,128657491853336),(1348,15301255213),(1349,11401164267690621059134),(1350,125355868725289),(1351,13577880060690558484528),(1352,4686035993059863732253),(1353,1153061708111863998),(1354,9445881513952169935035),(1355,1085495068914647213),(1356,1148538865956905117),(1357,1080989262411112489),(1358,125347882672152),(1359,15301255192),(1360,1153061708514549950),(1362,1058450378654703789),(1363,1058450378587480221),(1364,139103993372868),(1365,1153061707172241598),(1366,7708078285741688073339318464585778),(1367,8080529691580627828893),(1368,9224227824150619988131),(1369,777463220229410247710043504663),(1371,1148557009174143198),(1372,6778519605),(1373,15301345333),(1374,1031422182612582563),(1375,1148555359906414687),(1376,8671001142324062691491),(1377,1153061709118398654),(1378,1441187619047579689),(1379,115457101795695841451532382),(1380,9445881507354093748384),(1381,11400650838089365364756),(1382,139104396042469),(1384,34155733455309678701781017),(1385,71335257478451739890499797),(1388,97020134343202075430125576),(1389,1153061708313157854),(1390,1387155418031472665),(1391,1144052859253260407),(1393,9445872497403912101940),(1394,128657491853376),(1395,128657491853364),(1399,55531042021400),(1400,562999987106652228),(1401,102763085447249917576388681),(1402,99139628415845147576139784),(1405,13023797650400015990792),(1406,14093884496544566927422),(1407,70619943367099216258004313766825107504),(1408,2576145827663652890332513010057222),(1409,9445746397716004733009),(1411,4685981958109330366512),(1412,13577880128860883583024),(1413,111225344864155832655814697),(1415,14093884494344469569567),(1416,119688341966159519812812806),(1417,14093884491596093202491),(1418,15839584485),(1419,9371954915622247874758),(1420,37783433377478385121165360),(1422,94562295390249),(1423,7099536636717809418832935804674068),(1424,1062975421309165701),(1425,1008892082800304153),(1426,1080995318115123374),(1428,1139541013222342708),(1429,34897588905747242048526904359027362016118834708508),(1430,9408695264887715373203),(1432,1801509126556827678),(1433,140754602909886),(1434,954857684640112681),(1435,1026943866785669161),(1436,11806488200064876650521),(1437,1026937268910596137),(1438,12544222869320035377172),(1439,14093884496544566927454),(1440,21103563432003405450316180622955118598),(1442,279803767727964067984755073044),(1443,138553028739168),(1444,38386531012023421849829401),(1445,128657491853352),(1446,1044962122310926447),(1447,1860053724232704050),(1448,1720444884832141391),(1450,140203303641304),(1452,414379549934395411),(1453,9335178527112722612397),(1454,633902076238838756807358644252),(1455,1441187618846269481),(1456,1441187618846138393),(1457,1531272257522393108),(1458,8032705742153564118512365650313222),(1461,1585320401054588960),(1462,9224173766658688598148),(1463,1139541005369638956),(1465,1261056276323049479),(1466,140204578537635),(1467,1441205211435089949),(1468,84628054292737532555853841),(1469,208915598811243),(1471,94565583691817),(1472,1387155418434150425),(1473,139105066909748),(1474,132506252411079),(1475,1139541005369638964),(1476,9335119983066211024996),(1477,240188780625134525141582520349),(1478,9445872513900143747292),(1479,8302034753247350358097),(1480,1441214007528112169),(1481,11806488226453558616105),(1482,1441205211435089945),(1483,14094316844858177667134),(1484,1135035763589218428),(1485,6004321182859828911059495989559304),(1486,10920940892388331905032),(1487,8276064954694311554513083642109972),(1488,129757741613219),(1489,402940849268342175579308297506820880277512),(1490,980472087565787576298069237766),(1491,1139539913844867250),(1492,1053963823135039540),(1493,9335178527112722604205),(1495,119686534126683053747314694),(1496,1459221259950293061),(1497,1531274456747122755),(1498,14020088513050473832525),(1499,1441187617638129681),(1500,5152044032257279179542126351687710),(1501,2271899778577775274351287710793772),(1502,980545229865414659284123492358),(1503,435574390970560120042609035899428659134470),(1504,972894631594852445),(1505,623968932592706524656005816372),(1506,130857454854307),(1507,1441221704109383721),(1509,1153061708514549982),(1510,13134568228071808999492),(1511,96725650673923516201844767),(1513,309519165702428369790238531609),(1514,309519165554800374005033672729),(1515,1441205211434975257),(1516,140202833838240),(1517,84627943648315082530856985),(1518,1947304454500553425822304320954374),(1519,6862760788310314188820),(1521,37783433377478385121165392),(1523,2892057),(1524,1022435876964696212),(1525,1148541614534860998),(1526,9335137991964142837856),(1527,38388006967750141965828144),(1528,9371648620262064889941),(1530,108313908920452),(1531,77380144799408472895103136),(1532,589382020818824303714407374620712511971334),(1533,8412706208291128754380),(1534,693322588901624034371947405332),(1535,1153060059246952572),(1536,131957033566311),(1537,9298208420038216753177),(1538,34155290679404314486874137),(1539,15384967403578830790681),(1540,68614657803417266240544902),(1541,9224227824150619857043),(1542,517249969199395741771411336494911381028870),(1543,1387210944106897428),(1544,14899912902),(1545,25692072022796068251238425),(1546,3023169),(1547,1441205211435089951),(1548,9445872508951536042110),(1549,1878047777414856729),(1550,2892105),(1553,15385147560757058314260),(1554,119997251088368065889673222),(1556,8782597818727640525625098340900870),(1557,16980443361),(1559,314470925711887851907893633044),(1560,11843318662559813140528),(1561,14295810143),(1562,419240837358325359305714266051415610802180),(1563,37783433377473435439538224),(1565,23386658003769557742834476870315857476640434126980),(1566,194068164771872),(1567,29318849481636657039089684),(1568,11806353092076257017881),(1569,202864257794080),(1570,7727912519337753663579841274028038),(1571,21104029974469940051260169932947824646),(1572,111225344864155832655675433),(1574,42540468498608193416901851415195287584),(1575,84628386370166254490329113),(1576,628949710806950531974747799715),(1577,12986944728738331500553),(1578,4685981958109330366505),(1579,122060287819799),(1580,1153060608600219836),(1581,120960776315076),(1582,309521886228262392466546106409),(1583,517249969381964668627612078815670905651204),(1584,1139514622123343916),(1585,106389641527148872540430368),(1586,5111731767930927968618614777880617),(1587,9445872506202085826686),(1588,127558718603373),(1589,1085496718383702182),(1590,119997251088368065889599494),(1591,7728132912560442328300536864120852),(1592,21103644591356310488466182758950109190),(1594,141294761148480),(1595,119989614136321548591611908),(1597,51177326554227825285614408649511403526),(1598,1148541614534836422),(1599,1053962173800874181),(1600,7221379650771543236786418746949652),(1601,208915598762085),(1602,1022576860198437436877838204966),(1603,138002401026172),(1604,84628386370159656816549908),(1605,1139536065151541452),(1606,1144008871808245801),(1607,762647837003685480734055014420),(1608,58156280634436545555098157024400359444),(1609,116551789551637),(1610,125359358738485),(1611,1026915278745280556),(1612,84627943612279138686312473),(1613,1153060608197222573),(1614,1153061707440677054),(1615,84628054328772927114387461),(1616,84628386370172851560062996),(1617,1062977070777917636),(1618,8486457106853968863316),(1619,1947311891812675323878802223988742),(1620,9445881521099398168751),(1621,141302344581184),(1622,141295700803648),(1623,141295566585920),(1624,12013568064),(1625,1157519670690938924),(1627,1157557054086283376),(1629,38388006967750141697368112),(1630,1711437685778685997),(1631,1139497024904134700),(1632,75566682328031935172329626),(1633,8412688192243149996164),(1635,125358017388685),(1636,140202833346653),(1638,140754603065531),(1640,14563311640),(1641,66497819940297229112336524),(1643,76775202269751642232078534),(1646,76775276056727937070284948),(1647,1139514620110077996),(1648,563003285439946777),(1649,1144042962843959422),(1650,1139529460497563700),(1652,8032626513990533241755717719015430),(1653,5152276789468475225108085965226110),(1654,66499000599488434212601996),(1655,77380661380311127191584943),(1656,1135032458744864809),(1657,567044548187548226914440323212),(1658,9298244510967307911292),(1659,14647012061240600182790),(1660,139104396026072),(1661,4686035998006323953693),(1662,693330443525002913122621734920),(1667,1085496718383685858),(1668,8892389092806341533866),(1669,1153061707574919358),(1670,210015244378174),(1671,419244659132234348366789020977510809206790),(1675,126458737082518),(1676,77380144848955216359719056),(1677,14765694997),(1678,77380587521250845002809429),(1681,1157550457016418404),(1682,141295700672576),(1683,208915598860396),(1684,1157548810836099116),(1685,1153060609606656188),(1686,140204712763580),(1687,131956697014313),(1688,9335178522163913654445),(1689,9335178513916435472541),(1690,129758144561381),(1692,1080987062314213425),(1693,129757740843032),(1694,131945757835313),(1695,106389641527147772827140120),(1696,229256563998828),(1697,1139539363417530392),(1698,71334482607099957166186636),(1699,131956697071657),(1700,16107995248),(1702,1867840),(1704,126450683125801),(1705,126459138850857),(1706,6778519593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2313457 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6dc4a28b7b0695 0x31c05c807d07de 0xd743f1849d0692 0x19cc16187e680fb) (w 0x1dfc34f808300f2 0x10042868bb5131e 0x1f743f18a7100fa 0x16f4000806f0892)) (q (w 0x1e3c14582890452 0x142458a87f080f3 0x1b644a289ff0a02 0x1d3a03ec229054e) (w 0x4c4095805b0206 0x135443140c780d6 0x403c807c81ef 0x135446740798fb2))) (q (q (w 0x1e4415822907e2 0xc6c36640798b7a 0x37e01980e301be 0x37c0e480371681) (w 0xa242688197149e 0x1dec38986b10516 0x1e0437082ad176e 0x142411485bd0bce)) (q (w 0x37c52884b881c7 0x1ac45f78a4f0a7e 0x179c3bd87130f02 0x1b8415680f70b7a) (w 0xa2411485e70f02 0x21b423b84d90516 0x16f4224849d01c6 0x38c43688ef00de)))) (q (q (q (w 0x40378449093a 0x2c5443640df80f2 0x27fc2808509036f 0x8a415386d9128a) (w 0x4b4054874e8587 0x17429b8675018e 0x2abc5538ae7083e 0x9040de82531042)) (q (w 0xb0a063c06b0f42 0x122206fc00101be 0x100a0dec2b1056e 0x100a158c4ed0f86) (w 0x30d215bc8430f36 0xc2161c793100a 0x9dc55787e5001e 0xadc29182c30376))) (q (q (w 0x68c58a84970666 0x2b7411d823d033a 0x171437086c9176e 0xa2c14482810b7a) (w 0x11dc26c8287014a 0x6ee3c088fa8063 0xa1c05282410062 0x127422480e30562)) (q (w 0x13b43e1834a8063 0x8f40d28501162a 0x2b745da89ff07de 0x1b64495894513e6) (w 0xc44b58b910a86 0x403780df0186 0x31a2018c0790b7a 0x1bfc474857308ee))))) (q (q (q (q (w 0xfc43c484c109a2 0xc419e834316a2 0xc62de80010452 0x8f40d6831d1125) (w 0x1b843648add0476 0x1e7441989ff0f02 0x20a206fc28b0512 0x1c4c24b82c10c3a)) (q (w 0x13643c0877b0d92 0x37c158c8fb08ee 0x8ec0d68c3481bf 0x2b742a4815b02d2) (w 0x1b8436486170552 0x27fc3ba878112f2 0x1e5c2de879d1066 0x37c158882b104a))) (q (q (w 0x403c8031103e 0x10142308bda8063 0x1b84178407982c2 0x1f2c41b8d490376) (w 0x37e43888c311e2 0x27fc3c086e10d21 0x35240d18b150a02 0x37c0df8add0476)) (q (w 0x23c446187f510e2 0x401888370f96 0x2c5458484b88063 0xac601887f681bf) (w 0x2e6a15bc03110e5 0x135402782c3973a 0xd54362865911ba 0x12745db8b110d4e)))) (q (q (q (w 0x231c49082890452 0x33f2178c7cf11ea 0x190c0b480490cfa 0x8ec11e81a31622) (w 0x24ac3448add06aa 0x1f3c17886d90db6 0xa2c06188f5118e 0xac401888390002)) (q (w 0x56c5d242f1856e 0xb0460388dc8637 0x11dc5c886d9092e 0xadc1788cf109b2) (w 0xc441c89210562 0xf0403c40018002 0x20840eb84fe8063 0x17422f8469087a))) (q (q (w 0x9dc5738361083e 0x1ffa03cc7a1154e 0xf2450580790062 0x21b4431837f107a) (w 0x294437879f10ca 0x1bc31d8281050e 0x99c093403185ce 0x15c04a802903da)) (q (w 0x1cc1be82bd06ce 0xa5c1da882111e6 0x1ac03c8255052a 0xa650587a104ee) (w 0x10cc0e8813f04c1 0x190c00387210d6e 0x258c2ce80b5047e 0x10b42a583b106da)))))) (q (q (q (q (q (w 0x25e453c86170a9e 0x16f403784490d96 0x320c038400795e2 0x2d845e382fb1386) (w 0x1b5c3758775176e 0x69c0034071809e 0x29e42168c5708da 0xdfc263807112f2)) (q (w 0xf041638af1009e 0x1c01480a4800f 0x217c037863b0792 0x102c3ff88650f3e) (w 0x21b4437837f107a 0x1f74000803110c6 0x403788f705ce 0xa613b80c6800f))) (q (q (w 0xc626d888b00dd 0x1e40f8001000e 0x1c644584dd153d 0x1e6003800100de) (w 0x30c48987c30afd 0x22fc2668710812b 0x23a404a40c7809e 0x6942b3806f11ee)) (q (w 0x13a40524095818e 0x6745c08847018f 0x202446b80a1037e 0x22a43d888cf14e2) (w 0x25446c81a50f66 0x1c00080790062 0x244798a1c8063 0xce423482df02ea)))) (q (q (q (w 0x2d2c298836100ba 0xa1c0528277154e 0x8ba04ac63b0502 0xaa4153815b02d2) (w 0x20741e48a0b012a 0x20d4173837f0a9e 0x16f42b3806f0702 0x2a443fd882b0f2e)) (q (w 0x1b641e08a6d07d2 0x20cc1638c070f0e 0x6b40d740959052 0x26fc641823b047a) (w 0x1b243bd8add13fe 0x2c7a050c7190e26 0x320c32585510e4a 0x28430e86570ef6))) (q (q (w 0x1a1c3c38095093a 0x112441982c7180e 0x1e5c2de856700de 0x1004061882b104a) (w 0x20a41e08a6d07de 0xc403c806f11ee 0x239a003c001000e 0x1c018c449168e)) (q (w 0x2b9a000c06f0002 0x10842254007881e 0x1a04ac7ff00f3 0x26c42a68d2b0a4a) (w 0x1e41e825b0baa 0xe241c682eb0ae9 0x324c61487190eca 0x16ac3eb83e906da))))) (q (q (q (q (w 0xe0447586a30c02 0x8a43f487e30f1e 0x1f5a050c5d509aa 0x1d942078c290896) (w 0x14cc290856f150e 0x29412080a10a02 0x18dc2248545094e 0x8a43f487e30f1e)) (q (w 0xf244d140a189aa 0x1f9c05087f2824f 0x1bc31b81270fea 0x28600087dd153e) (w 0x34ac28e840f0e69 0x1f720dfc6030c0a 0x1c603780a100e2 0x68441e8cdf15c5))) (q (q (w 0x21c460287ff0842 0x2ce2050c86d0c6e 0x28820f6cbdb1436 0x284037423f883a) (w 0x98643180710002 0x1cec1c789cf1901 0x2f45ed8687126a 0xf042ea80790ffe)) (q (w 0x972133c2c709a6 0xbec2cd851709ce 0x1bc41c582af021e 0x7a436589350e76) (w 0x9fc34286870d16 0xf0408680bd17b6 0x43e16384d3009e 0x43c4fa823f1705)))) (q (q (q (w 0x68465f883d0ffe 0x219442f85670bc6 0x99c05282870b92 0x4436806f0c6e) (w 0x43e038826110c6 0x98640b8c551029 0x2c1c60280950149 0x21c469e886f0c6e)) (q (w 0x43c43188f7024e 0x1c403780010c6e 0x11340aa8b48812b 0x1084225827d0a9a) (w 0x30140ce87eb0ee6 0x43e2f183811536 0x67436d815710a9 0x1ff2133cbdb0d12))) (q (q (w 0x1e464d8267033a 0xabe210844c84cf 0x297c0aa816104c2 0x49c13380a50472) (w 0x18dc2f18381021e 0x43e02783c10186 0x17540df82790fd5 0x5841578812837f)) (q (w 0x8e452f81550bc6 0xe0447b81bf014a 0xf0431b81a5021e 0x404a80c3009e) (w 0x2520dfc07100de 0x73a133c1bf100e 0x236c46c8229160e 0x1ec413388f7024e))))))) (q (q (q (q (q (q (w 0x2540df88cf1152 0x431b85e300e2 0x3154429407180de 0x315448a409590aa) (w 0x103c5a541bf9226 0x26c411f85250c0a 0x1f620e7c5d504f2 0x73c3f5423f80e2)) (q (w 0x18dc5c080a5039f 0xabe15787fa84cf 0x2945a48b3902aa 0x18dc2f18381039e) (w 0x207c13386570db6 0x1c40378001047e 0x20d42a282e8839f 0x166441481270782))) (q (q (w 0x58411284b3055a 0x1e464d87fb103a 0x1f6406188370c6e 0x1bc00081cf103e) (w 0x584157407980e2 0x1e40528b4902aa 0x1bc1c0881f0fb2 0x23dc03880010bc6)) (q (w 0x3f2000c06f039e 0x38430b80370306 0x87c19e894312f2 0x67c5f18775045a) (w 0x151428485bd13fe 0x87c687406f8986 0x1b2415382a9045a 0x56c0c940718dc2)))) (q (q (q (w 0x2d4060846e80f3 0xb1c2678c810912 0x107c23440e18782 0x10dc0398ae706ce) (w 0x3f63d08821087a 0x26c2003cc61000d 0x8a403741838a5e 0x2f720c9c5451976)) (q (w 0x164c0af419f8066 0x89450a8cbc82bf 0x58405e80e6839f 0x5960b282ac847f) (w 0x99e01d80db00e5 0x932084c1091981 0xac605c82af847a 0x2e1215bc335198d))) (q (q (w 0x149c67a42df8792 0xbae20c8a7e85d3 0x287a178c03b1811 0x9dc3c1431d88f6) (w 0xcee13e8d32866b 0x1782056c2450159 0x1ac675434384f6 0xd2e2d68c848693)) (q (w 0x1ed21aac33d194d 0xf0c177435d878e 0x9ec13c87fc85df 0xb34285847086fb) (w 0x406e87dc859b 0xf5e410813086ff 0x15bc0ad854905c9 0x1bcc3ae82ab05ee))))) (q (q (q (q (w 0x1d0439e83590dc2 0xb1c24488830e86 0x16b42f280e285cb 0x8a406e886510e6) (w 0x1d3a071c00106fe 0x96457380d90d86 0x9dc5538029155e 0x21ac186883d00d6)) (q (w 0x1364431838509aa 0xa0430780e310da 0x17143ff85ad10de 0x9041bf858910e6) (w 0x38e2b3800101ba 0x162c1e0804f05c9 0x13441bf82290b5a 0x38c436850910c6))) (q (q (w 0xb9600080dd10e6 0xfa42168155171d 0x296430d82ab05f2 0x1bfc4bc86e10dde) (w 0x100e3ac87650eba 0x14fc20188ef0add 0x21ac1e480290972 0xf041c284d5009e)) (q (w 0x11dc25b886305c2 0x73c41e82e509b2 0x182c2d6886f01c6 0x21cc2e287ff0452) (w 0x406e837f0b12 0x14040db40298ace 0x1b644a28d27094a 0xa40528287054e)))) (q (q (q (w 0x37443788730452 0x37440f80010b5a 0x645b640298002 0x1a9c18d40e3801e) (w 0x1a0dbcba30586 0x326440f40078c6e 0xb0e06e8000839f 0x218a09dc13b05b5)) (q (w 0x28443142db870a 0xdfc2b38637024e 0x42d6886f0052 0xb6c4354029903e) (w 0x41bf85670052 0xdc25540298586 0xca434b40378072 0x1be2d6806e8073))) (q (q (w 0xb6e21284130669 0x3343af40ef81de 0x2abc54342e58196 0x3740008cd086ff) (w 0x31143eb44038fba 0x1e3c1f4841b0bd2 0x102e2de87e90fc6 0x9dc2d085811265)) (q (w 0xfcc1ac8c708867 0x30a43b287810aea 0x8a45f785030a1a 0x10cc17283a0886f) (w 0x1f6c21b87d700d6 0x3154140830d0fbe 0x1f8c3c780d70a8a 0x1fcc26685bd0fd2)))))) (q (q (q (q (q (w 0x10ce31d8996861b 0x1fd4205830d0fcd 0x43f68a9f0866 0x30a40dd430d81ba) (w 0x9dc5578a5c8377 0x1f5c0ce87db154e 0x1fa43f1878f0376 0xa0400087ed0816)) (q (w 0x1f414387df0482 0x10cc18687f501ba 0x11ec178407d953e 0xf8c12885ab07b2) (w 0xdd44b38983162e 0x182c1f1c2e7061b 0x43f6807d153e 0x12ec5e2440b81ba))) (q (q (w 0x43f6899305ca 0x10f64d184d901ba 0x2f141ce82d70221 0x2a1c28d855313a6) (w 0x18f421e84250826 0x182c54f84d91346 0x178c06e80010fda 0x1f43f78c470fae)) (q (w 0x102c3c787e30fd2 0x2a1a03ec4030fba 0x14cc290811192da 0x9042ea86010916) (w 0x1fd43f98c550fbe 0x16e454f843309b2 0x43f686370832 0x31243f3439d81ba)))) (q (q (q (w 0x1d8c171837e8817 0x59c3eb837f84f6 0x1b845c882ad0502 0x9042ea840b0eca) (w 0x8a42a28c550fbe 0x14841278110887b 0x2c5425c85f10a66 0x11dc26c840b0a7e)) (q (w 0xab4088c6dd0dfe 0x268c67c87f50452 0x9042ea837e849f 0x2e4c5c887df0502) (w 0x93c0b387d70222 0x1fbc21e87f31346 0x33e43fa8229073a 0x2a7c06e80010fda))) (q (q (w 0x2c2c2a28d3a8223 0xab436e86ff0fce 0x2a1c3eb852102ce 0x4442118411084e) (w 0x2a7c67c87f50452 0x43f6839d0fde 0x100c03e87f701ba 0x22c203ec7d90fba)) (q (w 0x311440b41118c76 0x93e1f4841b0bd2 0x10641bfc3750269 0x100e168839e873b) (w 0x102e2d085dd0bbe 0x230c47885bd049d 0xb54183424f8f96 0x2e445628bba85ab))))) (q (q (q (q (w 0x1bec61286570db6 0xfcc30b832909c6 0x1e043c689ff0bd2 0x10f62de80dd1852) (w 0x7c2226c5d51755 0x118615b82dd0666 0x21a2237c4791a0d 0xa443844718002)) (q (w 0xbfc437448b90d2 0x122c31d84710b5a 0xfac05a893e85ff 0x1cbc65080450912) (w 0x1c4c1a7865d127a 0x2bcc4b987190e2a 0xb1c26983f702da 0x207c435804f0782))) (q (q (w 0x2194436887310c6 0x1634434879f10be 0xbfc03e84710b16 0x3740008b3a85ff) (w 0xbde24382f688e3 0x3740008471105d 0x31c217fc2ff08e3 0x122664183f30a22)) (q (w 0xfa44c9814f019d 0xf1c1ba8cd6894b 0x251424485e6894f 0x298c07582270d0e) (w 0x12260b085bd10f6 0x1b8432e80b11779 0x12942f440b182c2 0x16f408680b10f02)))) (q (q (q (w 0x3f2058c375078e 0xb74230830b03aa 0x106c62d814f0e9e 0x23cc31d80b10ffe) (w 0x217c432883d10e2 0x34c06c80db0f3e 0x260c60884a71262 0x182c02783c706ea)) (q (w 0x16b426381930342 0x65c0d3849d05ce 0x2c6431807d05fe 0x3f628489e302ad) (w 0x1222088c3cb0221 0x21ac1e18bc314fa 0x219443788710222 0x43407e879f10be))) (q (q (w 0x3f61e38375009e 0x70c0358ba906b9 0x182c1408287014a 0x1ac62841938222) (w 0x32c15c82dd17ea 0x106c4cc8c5b029e 0x179a0d3c3751262 0x1b6c4a286ef05ee)) (q (w 0x21c40c98b950db2 0x21ac17083c318ba 0x68441e81a7094e 0xf1c07e87ff10de) (w 0x2c42de82ff0c16 0x2c6269807d009e 0x3f64ad8a7d10f5 0x2c640f80b110c5)))))))) (q (q (q (q (q (q (q (w 0xe7c0a780cb0571 0xbde20d89990327 0x118622c8c1d05f1 0x8a44e08a371881) (w 0x129603582f68913 0x21b207ec16d01f9 0x6a058c8730162 0x12ae1d0814f0196)) (q (w 0x24066805b07ad 0x16841bc869b0036 0x6e13b806b0956 0x6a1ebc9330949) (w 0x6e42a88170836 0x44641b81111069 0x12961168359186d 0x6f425287971869))) (q (q (w 0x25e4364873d16a2 0x27fc3ba87810ef6 0x16f406e8509099e 0x6ba0dec2890516) (w 0x27fc64183f3047a 0x8f64958945049a 0x58405d82a90db2 0x12960cd81ad0356)) (q (w 0xa54410857b00e5 0x1dcc1eb841b052e 0x6c31d8799103a 0x5b445e401b8796) (w 0x16f45a888e50f16 0xa5e2988586852b 0x12ae06e83c301f9 0x66c0d681ab0479)))) (q (q (q (w 0x394025822e847b 0x8f436c8687055a 0xb9c3cb898301a6 0xa24145849d00de) (w 0x2ec0b083c70356 0x12c0de81108097 0x6a025c19b035a 0x6b40d5804b037a)) (q (w 0x20a4412882b0336 0xffc63789de8097 0x10945a5406f8176 0x1ac13b835d155e) (w 0x1bc3fd87eb154e 0x20c4414816d0786 0xa1c05282410096 0xf1c1ba860b0502))) (q (q (w 0x292025c1a500fa 0x58411c85090036 0x25141548aad13fe 0x1e343c386e10d92) (w 0x6e0d585bd00fa 0x69c3fd8d0d0949 0xb9c3cb88250fd6 0x6c30c842d1822)) (q (w 0x16f406e807d0c16 0x12c0d28375078e 0x2ab200dc2ff0162 0x11c495894518be) (w 0x20c45ca84ab0db2 0x20ac3cb88251052 0x1f40d2804b0036 0xf1c1ba85bd0162))))) (q (q (q (q (w 0x2b1c37d401b85fe 0x25c41f8cf7085a 0xfa44c9814f019e 0x27fc2f483f30652) (w 0x204c61487810f1a 0xa1c0528a8d07ae 0x24c42de80dd0502 0x23a445d87c306ea)) (q (w 0x5545fb4047878e 0x2940df85b10c76 0x67442881a700d6 0x316c0a780af05ba) (w 0x204c20d82f71332 0x24c43058047087a 0x23a445d87c306ea 0x2c417f83c70036))) (q (q (w 0x2abc2128734808f 0x2a9c035827706ba 0xa1c0528241151a 0x242463284ab0502) (w 0xdd4305804f008e 0x1f41e3801b11ae 0x6c41980b105fe 0x11e06681308037)) (q (w 0x33c2025c1930741 0x6c41c80b10036 0xf24219848a8037 0x6ec652843680df) (w 0x445988e10f76 0xb52058c4d501ba 0x19419c8131014e 0x8d4049808f04b2)))) (q (q (q (w 0x2c5450e81d7041e 0x14dc20f805d0d5e 0x1ac13b8aaf0ee2 0x2134058880f154e) (w 0x44178903033a 0x196140824101ba 0x24e67b80b318d9 0x2c637086c90d41)) (q (w 0x446988f700c9 0x251447d406581ba 0x35c36c89010223 0x37400085bd1722) (w 0x86413b802a8327 0x1b8456282a7109a 0x37400081931206 0x1e3459589fe8057))) (q (q (w 0x10f4407802b0f02 0x23843dd85bd090a 0x19406e80011166 0x3740008449105e) (w 0x23dc481402b80de 0x37400082870326 0x1bc06e8001105e 0xae00d802b014a)) (q (w 0x21a4000861110d5 0x12032c02b00fa 0xac032806f81ba 0x143c619897e8057) (w 0x30cc59f40658b7a 0x55c36b819392f2 0x19441e83d70ffe 0xf2c2de82e710de)))))) (q (q (q (q (q (w 0x105c57340658f42 0x69e2ee85df0816 0x21bc032828101ad 0x11dc4b840658b7a) (w 0x21c469e81a700ca 0xf2c2198241103e 0x196015801b00fa 0x37e0e481b101bd)) (q (w 0x136423b86ad0dfe 0xa9c43786db0dba 0x34f40278c5509aa 0x10cc431881f10e2) (w 0xac1e5801b00fa 0x19603280a5050e 0x136402784d501bd 0x2cfa06fc22908ee))) (q (q (w 0x1e043c689c3079e 0x143428180b118e2 0x12b41f88bef100a 0x16f41148157176e) (w 0x3032058c54501ba 0x25144f983f3080e 0x30442168b3f0f0e 0x1fec0b080bb055a)) (q (w 0x2c44158797104a 0x6d2058c28b0b7a 0x8ec2548037184a 0x1a9c05d824d0b32) (w 0x14341e786fb0812 0x2cfc4ff89c316f6 0x24ac4a2828f16a2 0x1b5c36c894312f2)))) (q (q (q (w 0xe042de85450162 0x309201bc28901ba 0xacc36c8b111256 0x205411480bb02ae) (w 0x20d447688bf0f8e 0xde14082e7006e 0x2c626484cb1051 0x2c441a84d511b1)) (q (w 0x282c3e28a5c8163 0x6d620581a786ea 0x1f401b81bb8836 0xb9c12083cb0892) (w 0x1b8415440378162 0x2bf43fd878d02c2 0x2052058c5bd01ae 0x23b445f87c7087a))) (q (q (w 0x6ec058c0b1106a 0x1f41e58485006e 0x6d201bc2e70482 0xb9c01b8837049e) (w 0xde1e584330482 0x1774205845d0575 0x11dc4d183750b56 0xf2c120803701af)) (q (w 0xde032802b0036 0x1e343c383751191 0x6ee11c85bd1626 0x4fc1ea80b30df1) (w 0x24ac12f8a79129e 0x6540d186cb12f2 0x1f1c5c886d70db2 0x4340dd8835117e))))) (q (q (q (q (w 0xa1c06e85bd0162 0x2cc01c40b18472 0x27fc4de813f07aa 0x251412f8a79129e) (w 0x1b6436589791256 0xa1c06e85bd0dae 0x4840f840398472 0x297410981dd1582)) (q (w 0x282c4c9893105ee 0xe4153821906ea 0x254127843d04c2 0x23c446187cb033a) (w 0x121417380b1106e 0x2561e58433050e 0xa1c5c881110db1 0x58405d85b08163))) (q (q (w 0x8542918b148223 0x11dc26c83cb0866 0x2f14545894e8243 0xdd44c982f7015e) (w 0x1e643fd841b027f 0x3741e585bd0162 0x4fa058c4d9050e 0x93c42a8121007e)) (q (w 0x2c441b8817033a 0x182c219809509b2 0xa1c06e83cb0b7a 0x1f401b80a50222) (w 0xde032802b0036 0xae2032c3c70055 0x316c0a785ab08f6 0x2c5c05383d90bbe)))) (q (q (q (w 0xb9c66e89831822 0x2561ba89310482 0x17742ef82d1092d 0x25426c84770b56) (w 0x2c6305824106ea 0x33ec12f83ed0271 0x1b5c2c782070d96 0x5b45ca80fd10f6)) (q (w 0x207c431886b009e 0x213a07ec2870b7a 0x2d3c01c412192b2 0x8e406e85bd0dae) (w 0x88409040398222 0xe45ca82a71062 0xa1c07e80dd052a 0xf0c43540fd86ea))) (q (q (w 0x674090413f90c6 0xd0401c41219062 0x3740908b9512b6 0x268c31e80fd027e) (w 0x182c18682e708ee 0x19405880a5050e 0xdc015801b00fa 0xde29484928057)) (q (w 0xc601480311241 0x1b7435686ff01bd 0xa9c48e80398db6 0x196114828718aa) (w 0x105c5cc8c870f89 0x2c61ba8a0b036a 0x90405880d705cd 0x10cc4908065014a))))))) (q (q (q (q (q (q (w 0xf2c46e801b00fa 0x20e40158031120a 0xf1c04a40318056 0x182c56f8001120a) (w 0x406e887280cb 0x177c1748ad28163 0x16e42d5863d0bba 0x2c448283c706ea)) (q (w 0x90403284d908ee 0xdd453d40658c16 0x3740028619078e 0x1b5c069897910e6) (w 0xf0c0b682a910f6 0xa1c46e804f121e 0x20e403280a50b92 0xac018801b00fa))) (q (q (w 0xfbc1b789f68037 0xc62ee87c48057 0x28bc02280b50ca1 0x68443640458782) (w 0x21c2058c81f00cb 0xa441e8c61136e 0x11c42ea88690162 0x6dc003813e81af)) (q (w 0x55c36d86890d5a 0x1ffc4388d3d093a 0xd0c4db8aa50906 0x20f463089771562) (w 0x2c4120804f09a6 0x207c43688650f3e 0x120429e40078baa 0x2ec65040fd848e)))) (q (q (q (w 0x6943b986891212 0x48659182ad0db6 0x48209fc6370f71 0x284417841218452) (w 0x27f412c883f01b6 0x25dc13782e7096a 0x90425382791562 0xf1c1ba813f103a)) (q (w 0x18d46a440db8baa 0x25dc25782e6836b 0x4fc2dc8241094e 0x6de2ea83c706ea) (w 0x4fc06d81210369 0x6dc2ea83c706ea 0x181c07e8c5a81b7 0x109c306827b0096))) (q (q (w 0x3f61ba89310baa 0xdd40038a8901b5 0x182c0db863501fa 0xa2414080d7078e) (w 0x36e4038862800f 0x1e003813f9052 0x1431b8c9b1669 0x6d6000882f10d2)) (q (w 0x21bc0148acd10e1 0x6d406e85ad10d2 0x25420c81a6836b 0x9044bb847705ce) (w 0x2561ba83c70baa 0x294003860b036a 0x1e03e801b050e 0x18dc1e585d50739))))) (q (q (q (q (w 0x6ee59d8868834f 0x21a20deccbf0ffd 0x2c40de41bf800a 0x75e62a89008163) (w 0x16842e885d30805 0x83e1cc8a04840f 0x856469802911b5 0x18dc30581b701ad)) (q (w 0x85408780a0836f 0x30ec30440a18376 0x290c19982b7065e 0x4d40a7839f0616) (w 0xdd44c88c8b0832 0xf240db80a1021f 0x28600d807d0c6e 0x10c42178a011601))) (q (q (w 0xd1416284870dfe 0xd5c51c86dd070e 0x23f4620816d0786 0x8a447f87bb1166) (w 0x34bc10a8d470052 0x486090886a836f 0x122463182e11865 0x1b7c39981210786)) (q (w 0x48659182290556 0x30bc10acb3710d5 0xf1c09089e1015e 0x2846a481b701b6) (w 0x28603e80070036 0x36e43182c311a5 0x48606e85ad19c9 0x6ec087c1a7021d)))) (q (q (q (w 0x159c1e481210002 0x69e00d80a10c6a 0x2c60f68b490161 0x6de43480dd037d) (w 0x5b406b80a50162 0x6c03e80db042a 0x2c60d380a10ace 0x35e45a82e7094d)) (q (w 0x2840d380b1078e 0x20ba050c01b0c16 0x207c06e8001021e 0x185a058c6370792) (w 0x16543d783fd0cf2 0x6b439b878d085e 0x2ec0388649187e 0x2f7a038c0dd02da))) (q (q (w 0x1fec4f080fd015e 0x20ac41b835700e2 0xf0c0b688250f2e 0xf1c41988291062) (w 0x2c440f80dd000a 0x1f400d80070142 0x37400283c701ae 0x182c05080b1103e)) (q (w 0x48400040058036 0x75c48140718052 0x18dc1e4812700e2 0x41c2890c80e3) (w 0x36c03881b70052 0x97c1f581388053 0x1b5c36f86cb0e66 0x5b45ca887b03da)))))) (q (q (q (q (q (w 0x42c780dd10d6 0xeec0db85c9009e 0x29401488f719f2 0x6c03e81b501b6) (w 0x196a014c005000e 0x30ac20c8c5b040e 0x2e4a038c3c70c6e 0x2e5c1d940398072)) (q (w 0x21ec36b80d312f2 0x24340b683c3089e 0x33e402780390242 0x2bc4f040398b92) (w 0x8e40888c3f1012 0xb9c01c886311aa 0x1c404a830d014a 0x182c01483c706ea))) (q (q (w 0x14003801b00fa 0x406e881e8053 0x185c12b8b4c8003 0x1b5c21689790766) (w 0x113c32484d908ee 0xc3405282e70b92 0xd5c40f80dd012a 0x20c441b816d0786)) (q (w 0xf1c1ba807119f2 0xa44148001105e 0x6c03e860b000a 0x25143474001800e) (w 0x1ac19a874a800b 0x554156400790a6 0xa60cc86468037 0xcd201cc06b0e95)))) (q (q (q (w 0x8ba04accd300ba 0x177413940a180fe 0x35e2e0826c8163 0x36e06a864f0da5) (w 0x192a07ec4010239 0x2a145d985bf064a 0x35c49a85e90bde 0x286c5db410f928a)) (q (w 0x18c44f2411196f2 0x213c69489e48243 0x2d406d8a62834f 0x17c08880490526) (w 0x296c310405f8002 0x36e27c81e4816b 0x14e0f5802100a5 0x1bf2088c3e5133d))) (q (q (w 0x2dec07e899b181a 0x188421f84de836b 0x345a0dbc6330c46 0x20820dfc43b0b42) (w 0x107c31284650ab2 0xec0df41d786c2 0x10ec31281d70aae 0x1c2436c41bf8c66)) (q (w 0x8b40ebc8b9055a 0x29b420080c302d2 0x100406181d683cb 0xa0409041d794da) (w 0x189425882e683d7 0x18c421d865f1276 0xa040f585a103db 0x82e09b820a83d7))))) (q (q (q (q (w 0x6d211ac77b1819 0x6d606b86db0ef6 0x12a211ec9f30db1 0x207c26080eb038a) (w 0x140436885870282 0x17bc10c81fb0b22 0x45eb89870f56 0xefc0b6879f10ca)) (q (w 0x1b84395894307ee 0x1cb44a287370cba 0x10b40f5886b142e 0x21bc03a853f0c46) (w 0xa0431786210aae 0x170c4c341c586ca 0x11042aa8ae7038a 0x188c31085af085a))) (q (q (w 0x5b43d082810c5e 0x7ac43583f7077e 0x1b8469e8bd6838b 0x2cc2123ca170e6e) (w 0x1b644a2810f01ae 0x91c0a28d3d055a 0xefc0b688650002 0x7ac0e2886b07ee)) (q (w 0x71626e8214821f 0x91e1b28233052d 0x714123819d034d 0x16bc2208a3b1062) (w 0x2d452d85550c46 0x2d600083810aca 0x43c67087c10502 0x3384466424f83d6)))) (q (q (q (w 0x1364361426183d6 0x1da441881a51212 0x9dc0348c0b0ac2 0x984427876d00d6) (w 0x2943e082810616 0x29b420288110ace 0x14a136c1eb19c2 0x75c35c807903fe)) (q (w 0x19a4112850f0d8a 0x1c0438181a71132 0x42708aa70df6 0x23940f280a50502) (w 0x10041f787bf116e 0x93c53684051022 0x14e0f5810f19c2 0x1884220826d1475))) (q (q (w 0x43c67082810c46 0x75e029824f03d6 0x69448485b30d85 0x9dc60587691062) (w 0xa04130884f00d6 0x29b42028811014a 0x75c0f5810f19c2 0x75c54c8a3a83af)) (q (w 0xfa4202881100a6 0x43c0528ce114da 0x3f4384405383d6 0x75e36c81a3128a) (w 0x14a0f2c229055a 0x7ac0878ce109ee 0x33843e080b480a7 0x2e0432b877b036a))))))))) (q (q (q (q (q (q (q (q (w 0x1efc0298283050a 0x43c67088e5116e 0x1982029c1eb0502 0x2bc4176835f17aa) (w 0x39c07584350182 0x19ac44087250e0e 0x415680850ce2 0x1a9422d83bf02da)) (q (w 0x1b8432e87130e66 0x17a43c0877b0efe 0xa0c1428319130e 0x2b9c0b683bf07ee) (w 0x21943cf886b10b6 0x175c2ec85bb03d6 0x1252042c0530bb6 0x20c40e282150a52))) (q (q (w 0x1dec0da40b5921a 0xa1432b80b5021f 0x221451d894f0506 0x30c47288b70f7e) (w 0x17642eb808519c2 0x7ac029859f0bb6 0x447b8a2a80a7 0xb46798ce2810b)) (q (w 0x15c5578c0b01a2 0x2a9c13b876d0692 0x79448c885902aa 0x206c41d81a5033a) (w 0x248c53683e9080a 0x1f4c1c08241010a 0x30c46587d511f2 0x33844888281111e)))) (q (q (q (w 0x2d6000805310ea 0x2d4068c3c111bd 0x1aba05ac0530002 0x9dc02e812d04d2) (w 0x246442c81550a6e 0x206c0d2819d03ca 0x29b41f484051076 0x30c46588f90fa6)) (q (w 0x2d42ee85df19c6 0x244444780851246 0x14c000887519c2 0x2d6000805301a2) (w 0x195c08780851245 0x2d414182851702 0x21d44658ce11222 0x402987d311f2))) (q (q (w 0x173c2ed888c80a7 0x2d44ca89e4816b 0x21b426e849a825b 0x272c13d87ff1452) (w 0x207c5738d2d0a5a 0x21ac43184410aaa 0x18bc311862110e6 0x14c05a8281014a)) (q (w 0xa04029812d10e2 0x164c2cb8568825b 0x318c330801f0716 0x3b45b1843508b2) (w 0x7e3388725167a 0x34b43018a9515cd 0x26244bd41b58c52 0x9ec63087ff02e2))))) (q (q (q (q (w 0x188c2168441036a 0x21cc4f3886b0c52 0xb620dac28100a6 0x6d442d41e58882) (w 0x4b60968053016a 0x21aa0dac121121d 0x4b41df81b513ce 0x4b60298281016a)) (q (w 0x38a0f5c05310e5 0x2aac21541ff802e 0x91a10ac9e71a56 0x1ffc13f8a291096) (w 0x2724431881f0852 0x2b9c296862b1a5a 0x188c31084410aaa 0x96c438862b0b5e))) (q (q (w 0x19544f3886b0f42 0x207a127c2810002 0x21ac12782618cce 0x7ac32a89e7025a) (w 0x3472096c2810002 0xc5c0ff41eb8c5a 0x7fa127c33b03ff 0x2aac695860309de)) (q (w 0x2722134c6210c0a 0x16aa136c52d0852 0x14fc55f42738906 0x85610a8604850f) (w 0x30c0008229003d 0x1ccc38b868d0d7e 0x6d200fc16d0d8e 0x91c42b4289877e)))) (q (q (q (w 0x15540ce8b990b6e 0x188c31088390882 0x1f443178bff0b5e 0x8b402f88388517) (w 0x1f3c061820b0da2 0x17e029800111ea 0xab4147c2291071 0x96c02f86890db6)) (q (w 0x230202fc16d00a6 0xa3e0618053051e 0x2b74073823b1405 0x1b6c49586890562) (w 0x7ec45c82ad0db2 0x231c3e780c300c2 0xa3c446805f00a6 0xa24096828b1242))) (q (q (w 0xa0402981b502da 0x1863d78c1a80bf 0x1b1c3468bfd1071 0x30c02f80b51702) (w 0x243a05ac053025a 0x5b405a41b583da 0x14c2d08281036a 0x18436c405f80be)) (q (w 0xa4c18780430d9e 0x1672021c0010da2 0xc1b881d109d6 0x220400f8b9f0d66) (w 0x1fc38b866d0ca6 0x230435f86c70966 0x3740218b810472 0x30c07680e70416)))))) (q (q (q (q (q (w 0x180c54a8a3a8007 0x2c8c0f2827b1a5a 0x7e314816d13ce 0x9e4021c8cd034d) (w 0x4b44f3824104d2 0xa0402f86550c52 0x5450840618002 0x29cc06d803d0f7a)) (q (w 0x294c343856301a6 0x7fc296860107d2 0x30c37b85590aaa 0x9a413c827b0eee) (w 0x188c22284410482 0xefc00086550c52 0x2d60ce883680ff 0x4b402f806100fe))) (q (q (w 0x2e2c3fd407f8502 0x1fc0ce84b30b36 0x7c311842d025a 0x18a4120826904f6) (w 0x17c14080010caa 0x115203fc061077e 0xdf41fc8a530e5a 0x10b403083bf00fe)) (q (w 0x18a412082690c46 0x30c02f8655003e 0x7e0008281025a 0x28ea030c7531061) (w 0x18a4696860309de 0x30c03080ec80ff 0x2945c086c70d1a 0x13dc000865513ce)))) (q (q (q (w 0x186000865513ce 0x10a44e481ab1711 0x220206dc1e904fe 0x2d64229833d0102) (w 0x36e06d876a8103 0xefc5228b6b0005 0x69438d41a78186 0x36c00780170032)) (q (w 0x13bc31484411712 0x27240d382810eee 0xad404083e90c0a 0x1841df8a650ac6) (w 0x18a4311842d0702 0x4140805f0caa 0x1a3411c82850506 0x2e0436387330e2e))) (q (q (w 0x7e096801f014a 0x2c8c03f827d0085 0x18a431189e70882 0x5b43bb80010caa) (w 0xa0402f812d003e 0x45c03b813a803f 0x197434e823f0226 0x197407680bd02c2)) (q (w 0x1a1c4684043817a 0x21d441d80c314a6 0xd1c0688001003e 0x4029892507d2) (w 0x14d4515405f803e 0x400f8053124a 0x20ec02f8601191a 0x14c492865510ea))))) (q (q (q (q (w 0x20202fc001003e 0x1cb414182391922 0x35433f872314a6 0x234441d406196b2) (w 0x184447827b1036 0x1a1c2b180ed0416 0x180c30083e914a6 0x249432a88750186)) (q (w 0x5b4000801f00a6 0x28aa030c05f077e 0x89446040778a4e 0x9ec13e888f10b2) (w 0x2f5c0fd800280ff 0x23e43e986d90d0e 0x5b4000801f1196 0x9ec40d4003877e))) (q (q (w 0xfa41fc888f0c0a 0xc4958a531702 0xefc03080771246 0x195443a80c300be) (w 0x7c0008053124a 0x186529800280bf 0x30c03f881b07f2 0x249431a8cb710ea)) (q (w 0x3fc1df816d003e 0x1fe000805300be 0x1fc30383e900c1 0x3fc31a8cb7077e) (w 0x17c02989250caa 0x7c00088750186 0x6ac171891880c3 0xd0c557885919c6)))) (q (q (q (w 0x223c11b84f317e2 0x24ac5298b8115ba 0x17f432a82810006 0x32dc43a80c300c2) (w 0xefc00f89250c6a 0x4029805f01fe 0x12e41d58ada8007 0x22c426d8557097a)) (q (w 0x1db4429401f8c5e 0x24a2029c8890f92 0x954090405f82ee 0x10ec49d83b70b42) (w 0x136c13840618792 0x20616f806080ff 0x3460018d3d054d 0x72402281b300f1))) (q (q (w 0x3dc431804f173a 0x1c0c380881f1a7a 0x1ab406b80fd16f6 0x1b6436d89450d12) (w 0x217c3cf886501a2 0x1424070404590e2 0x1e7c43280df10da 0x35c07e886310be)) (q (w 0x1cec4a286ad0dfe 0x1b6436d86dd126a 0x114437881f1722 0x20a2022c00310e2) (w 0x482068c8db1722 0x2e0405285db0532 0x29b206ac6d91256 0xaa40aa83c11992))))))) (q (q (q (q (q (q (w 0x11400180d10006 0x20402280d50102 0x14241ab82ce808b 0x1b94311862f0aca) (w 0x285c22d8641085a 0xa642f780c1064a 0x25144dd8a850e66 0x170c36c86df014a)) (q (w 0xaa42dd85bf0b82 0x5b41df83f71292 0xe04432885f10d6 0x70425440818006) (w 0x242c46a80dd099a 0x139427185830aae 0x250c3bd85e70a02 0x31b42df86bf0cae))) (q (q (w 0x86410d831b1336 0xa9c1f7840102b6 0xc5368bb70552 0x1efc47288b70186) (w 0x31a060c3bb19c2 0x233419040c78472 0x16e2068cc070582 0x338441881c50182)) (q (w 0x213a060c0810c5e 0x2334052890909d2 0x1b644958b81034a 0x33843e088310182) (w 0x145451140c18102 0x1c4c56e859b0e8a 0x87c087831b0cae 0xc15482a702b6)))) (q (q (q (w 0x33843df88e5116e 0x1b6416488d481ab 0x1efc060856501aa 0x338440888b711ca) (w 0x1161c080450102 0x18c467881270409 0x2992060c8731072 0x1f440278cf1018e)) (q (w 0x20e446e819d10ae 0x2b440d28bb0818f 0xe2c32886e71072 0x3b400e859b0476) (w 0x1a241588add07ea 0x1b6c495893514a6 0x31c49082a90db2 0x304487816d077e))) (q (q (w 0x231c40c88730186 0x7600180450f9e 0x15642be882108c9 0x14745738439156e) (w 0x10844e487a104da 0x20845818570808b 0x327455b829f0a7e 0x192060c4210872)) (q (w 0x207c07b80c11652 0x14043d086dd0dfe 0x21c411284211392 0x40f58cdf008a) (w 0xa940aa8bd88183 0x89421080030182 0x7ac66f804510e2 0x1163ff801d0002))))) (q (q (q (q (w 0x3062b9853f1899 0x207c4e481a1170d 0x283426e8064818f 0x2f2c2168453069a) (w 0x31c1f4841515ce 0x88415286df0e66 0x21c413681bd103e 0x5b43ff801d0006)) (q (w 0x984022886b077e 0x74314804510d6 0xc60980a4808b 0x172c2e6815e80cb) (w 0x2f6401f805e818f 0x1954210806113ce 0x29ba02fc01d0002 0x1a5438f835b0396))) (q (q (w 0x97412f81cd0ce2 0x117a063c239018e 0x2f6401f89290122 0x1844f3843b0792) (w 0x81206ac0010caa 0x7421d8ab70ab6 0x35420e840f101a 0x128202fc01d00be)) (q (w 0x164c5118c97033a 0x158c59e813904be 0xc0008c19192a 0x1afc36582390186) (w 0x2e0436387170d1a 0x35405a885481ab 0x1814225827d014a 0x2d628a80010caa)))) (q (q (q (w 0x9ec14c824104d1 0x56c0b480c681ab 0x23944868bed109e 0x97c09c856301ce) (w 0xfa45378a5706de 0x145405a8a45056a 0x30c2f180030702 0x1a3435f86cb0472)) (q (w 0x2945c086c70e2e 0x195406a805f008a 0x31a05ac01d0002 0xa940ad81690a2a) (w 0x1afc36580c3044a 0x239445b86c70e2e 0x195c36d8b950f7e 0x1f32063c0031702))) (q (q (w 0xcec3018605082a 0x2e54063884f04fa 0x2945c086570db6 0x178c00180d5016a) (w 0x114000801d0caa 0x2acc2b140b580be 0x1a1c2c9836f0d96 0x8e45298a6f0d7e)) (q (w 0x180440083e91702 0x1ff44db852f06fa 0x432a87fb033a 0x31e00183bf0186) (w 0x314c631819d00a1 0x10b41be81a90332 0x188c10a82b101da 0xa6449586890e66)))))) (q (q (q (q (q (w 0x19436c86db0dbe 0xefc0638817172a 0x20143c988111646 0xc1c0805f016a) (w 0x30c000801d0caa 0x7600e8629008a 0x6da022c5130551 0x157c31040519252)) (q (w 0x19aa02fc0731252 0x1b62032c0a501e2 0x101415480450dd2 0x197c2588ab6808b) (w 0x2d540228c02816b 0x2f40b080030792 0x10ec05a4045803a 0x18c4102804500c2))) (q (q (w 0x18611e82a8808b 0xf0410289a3027d 0x11631880450776 0x10e0fc80430e31) (w 0x243205ac98b0551 0x31e46a8831180a 0x7145ed80d10d0d 0x21ac46a8831192a)) (q (w 0x206670808081a3 0x20e4529868713b5 0xfe405e887311ba 0x11b40218a2c81ab) (w 0x58426084dd1066 0x36e41583f9017a 0x114c24a842d0f59 0x37e2938587069a)))) (q (q (q (w 0x11b451684c50085 0x37406d80df1066 0x2f6c415881f106a 0xfe417380bd02c2) (w 0x34c39687470432 0x20a2021c687047e 0x1a1c0768043038e 0x192021c0bd02c2)) (q (w 0x21b441e86651936 0xb1c110821b00aa 0x207c03d8023064e 0xe3c3cf886510c6) (w 0x1a6449a8a53022e 0xfe405e81610086 0x294c34481ce8047 0x8c15286d90db6))) (q (q (w 0x3441fc808101aa 0x584001862f0a2a 0x8e022801d017a 0x8c02280c70039) (w 0x1ccc34988708087 0xaa436c86df14a6 0xefc05e81610006 0x8c021805587f2)) (q (w 0x94c3124023803a 0x22c400f85570756 0x31a00fc62f00fe 0x74011801f00aa) (w 0xa6c654401d808a 0x3054153402380e6 0x404288748087 0x8e45324045803a))))) (q (q (q (q (w 0x237c4d8804f111e 0x249442c863500ee 0x20ec43a8ce1033a 0x400e80451222) (w 0xc0eb8b90808b 0x248c46588f90fa6 0xe061801d0002 0x28ac602819d16b9)) (q (w 0x195400e883b11be 0xc49280ff0002 0x11449188751076 0xe224801d0002) (w 0x248c41d8ad111bd 0x40018911008a 0x21c0954003803a 0x84c24c401d825e))) (q (q (w 0x1562218100808b 0x1960fb805700e5 0x2faa03bc1ad18ed 0x2cc014407f878a) (w 0xfec37d8029849a 0x141c2f385ef0b2a 0x2162e789568103 0x202043c6ff0181)) (q (w 0x24ac4a2824d017e 0x284c36c85950b82 0x206287822502e2 0x1e8a014c7af0051) (w 0x265a05ec6fb0b82 0x31e31780c1878e 0x812068c003105e 0x35631883cb1346)))) (q (q (q (w 0x207a06dc003105e 0x20dc06d88310102 0x1e5c412882b01a2 0x3443f5881e81a3) (w 0x170c6a040d19072 0xa6415480a50db2 0x34440e40db8502 0x834248839e81a3)) (q (w 0x21c36e40df8796 0x5b40b883570786 0xddc41480df1062 0x148441b8b4b044a) (w 0x20bc3058c19139a 0x18a430085010006 0x207c21387eb0b9e 0xc068882f103a))) (q (q (w 0x3461e388fc810f 0x143c0b889470bdd 0x3861e181d281bf 0x3c629386810109) (w 0xd5c1e18a8f1899 0x39c53e82f281ef 0x406048817881cf 0x43e4de8951129d)) (q (w 0x37a01bc2d1006d 0xc41740df87fe 0x49e4cb87ea8227 0x20406d81ed1061) (w 0xf1c09388370a1e 0x1e5c412882b06ea 0x1fec40f8161103a 0x1dda06dc0870226)))))))) (q (q (q (q (w 0x104412a8b4b0aaa 0xb9c09a89830846 0xdd41e3801f132e 0x3dc41441278b9e) (w 0x8940b886dd0dfe 0x26bc4188127106e 0x58406d88390b9e 0x16e43fd881d0982)) (q (w 0x36e0898087078e 0x20e441880df106d 0x18c431787fb103a 0x21e04380db0c52) (w 0x8e446080a114bd 0x6ba050c2850506 0x139c04d83d3017e 0x253c4de85e7030a))) (q (q (w 0x24ac4a2825d04be 0xaa436b86d90d96 0x8d206dc2390b86 0x230432b83fb07da) (w 0x2b2206fc94f021e 0x8b4368412d878a 0x4f461a4139843e 0x22ac11d802100f6)) (q (w 0x1b2434e824d136a 0x34d2010c1fb0176 0x27141d0407b8a46 0x104c676413b8746) (w 0x9dc12480ee827f 0xaa460680a081df 0x1b6c3bd8b6b16c2 0xfb40198b4f0e66)))) (q (q (q (w 0x1afc363865707f6 0x23044a7810f14be 0x5b42e1823901ba 0x28631789968067) (w 0x2cb409d80cd0e35 0x15ac22b415b84ee 0x4e43c081450bde 0x1b643968bd70042)) (q (w 0x2ec1ff806113e6 0x28441b815b0ff6 0x21c018847b103e 0x1e5c412882b0c16) (w 0x25841e3824104b6 0x20c40b6811306ea 0x20e42ed82990242 0x1640ed81f08273))) (w 0x15542bc8b4b0906 0x188c31082330882 0x18bc2d7801f0b72 0x16614c85db0f32)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1040449),(1,5704785945),(2,1878069772278440037),(3,569518312055557765267955957804),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,175932665503792),(14,8117414155484147122321),(15,17114734823),(16,39553281988884988064916578609981191456850656305158),(17,633902378359572640538152796294),(20,983017480915911197966957854724),(21,4612235507615612444692),(24,1058471820607840434),(25,20771155045767958861903289976508063764),(27,596757829656321447083443396813),(28,69520134489333801914761318),(30,126455515504802),(33,202864257908784),(34,8449626719134682554531),(35,66498779238544706290942085),(37,66498890031626627358892166),(40,9408965510004965769350),(41,75566349935332542992826412),(42,77078245363381793302241437),(44,631422266228913455093104615464),(47,77380661420840770092531846),(48,37782326356634788463640596),(49,14942214005766452543494),(50,584364524550259012722882748550),(51,9224218816401005355167),(53,102815948365981),(55,123159530430517),(56,139103590686933),(57,95668115996806),(59,14647169694375189037062),(60,118477608307068424572575750),(61,129208187396269),(62,8523358232),(63,140202833780934),(64,20771479586608467262989130801130708998),(66,1148557009375502556),(67,1148512467341869081),(68,66498631538489677579452561),(73,119997251088368065889640454),(74,66498963701488990584733843),(80,140203907653848),(82,1523770),(86,945843343459516563),(88,8670816494189718904986),(90,29319919527920163474620448),(91,1711436585461456925),(94,980563363679048020811141709890),(96,140753663467733),(99,140203907653845),(100,1703885825068828578298268649308164),(104,123159865720916),(106,140203102314709),(107,208915598630997),(109,1393902753974092754518774757731528181467521030),(110,974901),(111,1393950398656483850800390033808253327805415430),(112,58491711424078890621701312627324690452),(113,75566497784037700388667526),(115,479164099986054275599754679440926067335188),(119,67707705053662882663923859),(120,77078356138428975835455701),(121,140202431004822),(122,1157541660923494484),(123,4103685608047574946880149552983216802551300121),(125,14610226662232278917138),(126,1711436585461522509),(127,141295700901984),(128,114909770924188),(132,41543222946071605709378039526515245202),(135,563000534916046868),(136,122606016749714),(137,116552594948121),(142,1711436585461579853),(143,1393962651480148996154906571809232578257690630),(144,140204511600830),(147,9445881522748665798696),(150,9445881507354093723808),(154,633901773896604304574244364498),(156,77078319190872882868977689),(157,70730610029136197289484436),(159,66196547783655892404306060),(167,990910679573217413),(169,1031441425878114438),(171,11806425149668885504025),(178,1441187618107924497),(183,2271899778577406285425517808492585),(185,1947304459941199242945950717706246),(189,15033704604),(191,9445872508951737442492),(193,1153060609002528941),(200,9261323995171387654307),(201,124829450079968415953330279),(207,237708063293524588113074257929),(221,125358553333801),(223,77078282351448831095718045),(225,1085496718316232877),(240,1058449279075770522),(243,9408970009756571443397),(247,1711436585461620813),(255,1126028564334477490),(257,84628054283725385901481992),(259,9335183030712350212309),(260,66195699233428501764817028),(263,71335294371938787261096149),(265,1067479020399337635),(273,309519165960714326864380141609),(279,2271823009066154195719340926566406),(291,9445818460806594273425),(295,76473782516624321594892445),(307,11678179472),(308,77380661434362016482951346),(309,855787295844155546),(310,9445881522748665733277),(313,75566497838094092204392610),(323,1148555356684542047),(328,34897455101275552323147618288940118525485949198342),(333,1148522920890466438),(334,1148557009979408572),(337,1153061709118423103),(343,169328347611155),(344,169330495365139),(348,887298196832829572),(350,950348591616016516),(351,1022406185653944452),(358,7221379652282700511306904238661652),(360,1053968221517553861),(365,8154420250116200046739),(370,959355791609077784),(371,1884359),(373,1139539363417989216),(375,34155733495842075348115481),(377,106390084249006641569308697),(385,14942340130748496445506),(386,28135166616902664084414316646513818551424854835204),(387,923326993851793540),(390,9371977436918919635142),(391,1441214009675620369),(392,986377388634980484),(393,1058434982672908420),(395,128657491853447),(398,1031441426414936227),(399,89464347903039054343880729),(406,128452353245149422426816524),(413,1139548158436941981),(420,628940037776913478527738871934),(421,124826276857169123925016614),(426,237708969987889299084955287558),(436,1139539363417989184),(437,9445872493554614640766),(441,1787978535727161362),(447,77380587633862830148223189),(476,138003609075862),(493,121510733480134),(495,5071181823651981825033096855437474),(497,9371981943267862970581),(505,208915598630941),(516,2150173130585465956269840052797468),(517,9261296970277639069883),(547,9408924972660920434854),(550,1139536614571597997),(560,2109610787560398836092710112460808),(563,51176860029092451087154848689996038150),(567,132506923630821),(570,14647192232167689969698),(577,1053968771944571042),(595,1144039664711803078),(607,1148547113099509926),(634,1126031314254446770),(669,14295400541),(675,9445818464107210014865),(686,9445881521098995515567),(688,1080995317913796782),(718,15237560108916392214578),(727,9445881521099397791878),(799,1265580220942295060),(803,14647012050793696116740),(805,14794766178158820032578),(806,14610172612439680614406),(808,15089733908562725355524),(809,15089787958356128956422),(811,3449141),(812,3481897),(814,3547417),(817,1139539363417530432),(822,14462598659850004201478),(823,14294949909),(827,1837518131628236818),(833,990912329042010260),(836,3449113),(838,3514649),(839,1711436586065731685),(846,3547421),(847,1947304454500553425822304321011718),(852,1441205211434917905),(854,3449129),(855,8707786544080223551645),(857,3219755),(861,75566313316601913243377842),(862,84628386329627260170215444),(864,972894631258988677),(868,3547445),(869,3383611),(872,311984466277949301900057903110),(874,1148547663124029610),(880,3547457),(887,3449161),(892,1825580282690812405835944039596036),(893,14610298737421724516418),(895,3481969),(896,15053020595190753755202),(898,89070240825416),(902,66498779121444518171295876),(903,774708206148550700),(907,3514709),(915,1144003375592931454),(920,8855279425829293351056),(921,3514721),(924,12987503176741796053024),(926,3449189),(927,37782916823603376439337033),(933,1035916984536039526),(934,954852191243370580),(935,89070240825396),(936,139104396026044),(938,8670987626027421057187),(939,89070240825408),(943,89070240825368),(944,1134996176338190460),(950,9224214305103387164806),(951,8043699253277296517184),(952,1053962173800874068),(953,125354794983452),(955,140204713033918),(956,990909029164671124),(962,1130522268021661844),(970,1144039658133823529),(974,1080989263283986472),(978,139649520484405),(983,14647012061241271173124),(987,986391134744920196),(994,1126029114828538034),(1013,15302230069),(1027,125349157838889),(1040,1013405584475791494),(1058,122060287819967),(1072,1130524467246309524),(1075,9445881522746786422941),(1084,208915598680155),(1086,619026846056096037842839535750),(1087,1035948870507216980),(1110,1387229645803790386),(1111,1148547113166889158),(1112,140753663484120),(1116,26598766346968594762637317),(1120,2398342471100536193044),(1122,2398342471100536168473),(1137,1153060057568477296),(1145,1085464828586475654),(1171,123156845822005),(1172,140200551514246),(1173,3416373),(1174,208915598770235),(1175,118761551610047),(1177,534854480056560543610554261638),(1179,1148522921024913564),(1180,16980598910),(1182,3481957),(1184,2629929),(1186,3416445),(1191,169328750534676),(1193,209460522270740),(1194,37783433354950488090910740),(1196,132506520928429),(1199,187470289715220),(1200,140202900865211),(1202,16020111928430140967780360),(1203,122060287942854),(1204,9445872513899337982109),(1206,1126024166355148978),(1207,9335178530960543547549),(1208,137454121820338),(1210,124825944802264998271008806),(1212,3383679),(1217,118761551610006),(1218,13356130436),(1219,37783433305411993916342304),(1222,117112082825364),(1223,4612172457769041264672),(1225,14765695124),(1227,140753663467736),(1228,8302007727800892760212),(1229,2150158270771006118235229424582662),(1230,633901773896608716352905248792),(1233,140752992379096),(1235,1157541660923265108),(1236,7859114700806403817619),(1238,633902377584678750413574733852),(1239,140204712927445),(1240,1153060608666984621),(1241,70730573135648049870381204),(1244,37783101313563760603562032),(1246,208915598639163),(1249,208915733127260),(1251,1044961021927202989),(1252,1153061709319864540),(1254,9445881522747860492493),(1257,1062977070912282820),(1258,70730646931626592939688038),(1259,1053968771273293926),(1260,140204712984792),(1268,517249969381994379188554927942267813642246),(1269,111225861386506744800010320),(1272,1053962173263855674),(1273,1878069770264682516),(1279,208915733127276),(1281,19948530537359028045004804),(1283,1085496718383685828),(1284,990912329042010308),(1287,8449599696438547857613),(1293,2629913),(1294,8707786544080424902813),(1299,106389641527147772021833753),(1301,139653278580789),(1303,84627943648301887787311124),(1305,1441187619047448601),(1306,106389641527147773028802592),(1310,84628386424220445135052825),(1311,132506990731493),(1315,17181769941),(1316,139646433271849),(1317,93393356884358187906007048),(1318,120960574963908),(1319,37783433377477285340905520),(1321,15384998937023700443156),(1325,141304357847136),(1327,26598323611591230288461832),(1328,1153061709118161007),(1329,26598766324441800062976008),(1331,118761551593620),(1334,4612100397977322299417),(1337,140200283259030),(1338,1126026914529951907),(1339,8449568160792372723776),(1344,1148547112965390514),(1345,111225344855152483302449200),(1347,128657491853336),(1348,15301255213),(1350,125355868725289),(1352,4686035993059863732253),(1353,1153061708111863998),(1355,1085495068914647213),(1358,125347882672152),(1359,15301255192),(1360,1153061708514549950),(1362,1058450378654703789),(1363,1058450378587480221),(1364,139103993372868),(1365,1153061707172241598),(1366,7708078285741688073339318464585778),(1367,8080529691580627828893),(1372,6778519605),(1373,15301345333),(1374,1031422182612582563),(1377,1153061709118398654),(1381,11400650838089365364756),(1388,97020134343202075430125576),(1390,1387155418031472665),(1394,128657491853376),(1395,128657491853364),(1399,55531042021400),(1402,99139628415845147576139784),(1405,13023797650400015990792),(1406,14093884496544566927422),(1407,70619943367099216258004313766825107504),(1413,111225344864155832655814697),(1415,14093884494344469569567),(1418,15839584485),(1420,37783433377478385121165360),(1422,94562295390249),(1424,1062975421309165701),(1426,1080995318115123374),(1430,9408695264887715373203),(1433,140754602909886),(1434,954857684640112681),(1439,14093884496544566927454),(1442,279803767727964067984755073044),(1445,128657491853352),(1447,1860053724232704050),(1453,9335178527112722612397),(1455,1441187618846269481),(1456,1441187618846138393),(1458,8032705742153564118512365650313222),(1463,1139541005369638956),(1465,1261056276323049479),(1466,140204578537635),(1467,1441205211435089949),(1469,208915598811243),(1471,94565583691817),(1478,9445872513900143747292),(1480,1441214007528112169),(1482,1441205211435089945),(1484,1135035763589218428),(1486,10920940892388331905032),(1488,129757741613219),(1491,1139539913844867250),(1495,119686534126683053747314694),(1499,1441187617638129681),(1500,5152044032257279179542126351687710),(1501,2271899778577775274351287710793772),(1503,435574390970560120042609035899428659134470),(1504,972894631594852445),(1509,1153061708514549982),(1510,13134568228071808999492),(1511,96725650673923516201844767),(1513,309519165702428369790238531609),(1515,1441205211434975257),(1516,140202833838240),(1521,37783433377478385121165392),(1523,2892057),(1524,1022435876964696212),(1530,108313908920452),(1532,589382020818824303714407374620712511971334),(1533,8412706208291128754380),(1536,131957033566311),(1539,15384967403578830790681),(1542,517249969199395741771411336494911381028870),(1543,1387210944106897428),(1544,14899912902),(1547,1441205211435089951),(1548,9445872508951536042110),(1553,15385147560757058314260),(1554,119997251088368065889673222),(1560,11843318662559813140528),(1561,14295810143),(1562,419240837358325359305714266051415610802180),(1566,194068164771872),(1569,202864257794080),(1572,111225344864155832655675433),(1575,84628386370166254490329113),(1580,1153060608600219836),(1581,120960776315076),(1585,106389641527148872540430368),(1587,9445872506202085826686),(1589,1085496718383702182),(1590,119997251088368065889599494),(1594,141294761148480),(1597,51177326554227825285614408649511403526),(1598,1148541614534836422),(1599,1053962173800874181),(1601,208915598762085),(1604,84628386370159656816549908),(1606,1144008871808245801),(1607,762647837003685480734055014420),(1609,116551789551637),(1610,125359358738485),(1613,1153060608197222573),(1614,1153061707440677054),(1615,84628054328772927114387461),(1616,84628386370172851560062996),(1617,1062977070777917636),(1621,141302344581184),(1622,141295700803648),(1623,141295566585920),(1624,12013568064),(1625,1157519670690938924),(1633,8412688192243149996164),(1638,140754603065531),(1648,563003285439946777),(1649,1144042962843959422),(1652,8032626513990533241755717719015430),(1655,77380661380311127191584943),(1656,1135032458744864809),(1659,14647012061240600182790),(1660,139104396026072),(1668,8892389092806341533866),(1669,1153061707574919358),(1676,77380144848955216359719056),(1677,14765694997),(1681,1157550457016418404),(1682,141295700672576),(1685,1153060609606656188),(1686,140204712763580),(1688,9335178522163913654445),(1690,129758144561381),(1692,1080987062314213425),(1694,131945757835313),(1695,106389641527147772827140120),(1697,1139539363417530392),(1698,71334482607099957166186636),(1700,16107995248),(1702,1867840),(1704,126450683125801),(1705,126459138850857),(1706,6778519593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2313457 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a9c025842507bd 0x56e120806b04ee 0x17bc4c780210f01 0x1fec05d83ff00c2) (w 0x207c02c879d02b6 0x2584418816d0272 0x21c1e383750242 0x209441587990226)) (q (w 0xa642ed88390f2e 0x175c0a987c48043 0x37c057813b0746 0x7a440f80db050a) (w 0x20944158799010e 0xdd401080a50f2e 0x20e41e380a1106e 0x44c06a883102da))) (q (q (w 0x207c05d810e80b3 0x20c402c87fb07fe 0x84052883901aa 0x19bc4c340598226) (w 0x10b40b683c30066 0x207c03f8c111062 0x7a400f882905ce 0x8405285c3010e)) (q (w 0xc12019c8390226 0x191c4188ce9061e 0x2fc059819b1332 0x20ac40f894f015e) (w 0x2d843648797104a 0x170c34787810dc2 0x8b463d881e80c3 0x58451982ad0506)))) (q (q (q (w 0x1b245b080610ff6 0x20dc34787810dc2 0xdd402c88330066 0x20944158113078e) (w 0x8405285c30f2e 0xe4465140219072 0x16631481268067 0x181429284111695)) (q (w 0x18a42e78d2d0c06 0x1ccc070882880c3 0x20c412686c70d1a 0x20dc1e38375135e) (w 0x1fec0b080bb00b2 0x8e4305862906d6 0x18440f8279014a 0x21c0108003105e))) (q (q (w 0x117c0a481008043 0x10ec1ba83b3025a 0x6a40144059878a 0x63c08882748053) (w 0x13ec2d54061802a 0x35609b8202817f 0x36e1bc83770215 0xae206fc5d907cd)) (q (w 0x37a036c06d015a 0x26a206fc3770826 0x12040ff40e181b2 0x1b45ba85ab00aa) (w 0x1b60a3810a80ab 0xe9454081e70b55 0x42e00088408203 0x316a077c0cb01dd))))) (q (q (q (q (w 0x2ac0584111878e 0x148457240a98152 0x18143018d2b0822 0x97410086168163) (w 0x27c4b24113851a 0x98c024816b01f2 0x1a5435b81d10ca6 0xfb432583030e02)) (q (w 0x16f411c8113161e 0x8440f1404981ba 0x109c401409f84ca 0x3e606180bb1136) (w 0x448380030ff1 0x2b941bb8a4c8227 0x4862ff85210a66 0x4843008aa906d1))) (q (q (w 0x3343ab41218162 0xab2093c06b01de 0x1ac3ed412d82ce 0x3de0b680f68273) (w 0x4ee115821d1335 0x526411819d10b9 0x8cc3b641539082 0x1dbc2ee851f03e6)) (q (w 0x264a0afc7a915ca 0x16c09f815f084a 0x9dc07781270eae 0xf1c037412780d6) (w 0x21746558cad02bf 0x4bc1bb806c82d3 0x227a036c3a10262 0x104c57281a500f6)))) (q (q (q (w 0x1b042d9882300da 0x2c066805b02d2 0x32ac656806f024e 0x2e0a9885d1146) (w 0x2b940ee851f03e9 0x1d5c0368413084a 0x2b9428f81f680db 0x2b4209842511e6)) (q (w 0x1ea403683790742 0x2b940ec8d0880db 0x2b420988f300e6 0x4be3d483790742) (w 0x5a624089591575 0x2b941bb84130741 0x15c097875702d2 0x1b642e806d00ba))) (q (q (w 0x208a097c47b12b1 0x4bc44f8c830092 0x60436589790ef6 0x1d5c1fd86bf0cae) (w 0x2bc065810f049a 0x1e9c44b889100da 0x21dc11c810d03d2 0x1f8400583c710ba)) (q (w 0x1bc0938c75195e 0x21744518cab195a 0x57c42e400b82a6 0x7c427e80be8093) (w 0x4942128ae50a3e 0x23cc02483a10826 0xde412280cb015a 0x12642e806f0f52)))))) (q (q (q (q (q (w 0x137454b812f14ed 0x217441181a5113e 0x2c024885d00de 0x228c6558cad02a6) (w 0x27cc34386bc8017 0x58c42e80bb1046 0x32bc005880307fe 0x2a5a005c7e118ea)) (q (w 0x2ae442e404989ba 0x1be03788a680db 0x9ba056c00b0b71 0xa6c011862302a2) (w 0x6744ac88408047 0x1bb457a8586817f 0x16bc0278c070466 0x226c03787e1099a))) (q (q (w 0x1ea41e483c7112a 0x14ac05683bb0016 0x67442080490582 0x69444f80bf0b3e) (w 0x133418f400b9146 0x2e005885c815b 0x49621d86331795 0xe44080848f1391)) (q (w 0x406314839b0732 0x12442d583931391 0x2fd408089d9091a 0x173c3d4812105ae) (w 0x3c44cb41018c52 0x155c66640f189ba 0x49e2aa8ccc8243 0x22820a8cc9b1081)))) (q (q (q (w 0x137405f800b08ee 0x208c45181a5113e 0xb5c1d3400b90ba 0x18a403740bf819a) (w 0x17cc10341538c6e 0x268c1f1415f8c7a 0x57e005856702be 0x5a629b852315c9)) (q (w 0x53c16b85fb0925 0x57c31e85ab130a 0x268c23b84d9061a 0x2c2b38d55113e) (w 0xf8c0afc3c706ea 0x1c64ec882300e2 0x5ae03884d907c5 0x12442ff8a0915c9))) (q (q (w 0x4040b541718a42 0x2c429981708203 0x106431b82070c02 0x722038c0710202) (w 0x20ea026c04d0456 0xaf41cf40b18042 0x6400780170572 0x175c2ae4101862e)) (q (w 0x266c606816482d7 0x5965bd83f3016e 0x5c62eb84f50c41 0xaba0bcc5cf0539) (w 0x2abc4ea41818166 0xa641208aa7165a 0xaf20c7c06b04ee 0x1162d28379008a))))) (q (q (q (q (w 0x247a0ccc2131741 0x11a0cdc0010042 0x4450404780b6 0xe5c02241a7923e) (w 0x18ac4e4404586ee 0x1c14d82088353 0x1f2402d805700ba 0x8ba003c85304ee)) (q (w 0xc3f9405d88ce 0x8a0d7c901035b 0x4c43bc83390122 0x176c212853105a6) (w 0x1d2c0c780cd04ee 0x7a403580ef000e 0x214a003c62f0f92 0x20d44378007033a))) (q (q (w 0x1124000891f035e 0x161c0488088800f 0xafc47981051a32 0xb5c1cc805505a2) (w 0x1ec01989c70b4e 0x28429589590092 0x2bc6a9812f09ba 0x5b41e1804f14be)) (q (w 0x222411c87c90fe6 0x18bc41a88d9000e 0x21bc2248001123e 0x214c0ce886e800f) (w 0x2efa003c835000e 0x1c0d740238d52 0xce6a88834800f 0x13c05d863f01d9)))) (q (q (q (w 0xeec48e87f307fe 0xcc48980a101e2 0x6b448088d9106a 0x18bc003881502ce) (w 0x1e4378001123e 0x4aa02ac23904c5 0x1c450408985b6 0x3340658038800f)) (q (w 0x113405482728073 0xde412482790baa 0x27cc36c81568153 0x24741ff80ef8336) (w 0x21bc3f988a10152 0x205405780071236 0x3bc45040a98072 0xb408840ef90de))) (q (q (w 0x33c00a80a8805b 0x66a016c039005a 0x214c43788a1033a 0x3282016c7f3005a) (w 0x22840cd81571436 0x2f5a01cc0071236 0x246c0cd80a98452 0x2d1441a4131800e)) (q (w 0x1c48d886f0fe6 0xb444488a1015e 0x6b612185aa805b 0xc45041af88f6) (w 0xb448081b58fe6 0x6de2878222805b 0x4b2015c5c10055 0x14944b741bd8452))))))) (q (q (q (q (q (q (w 0x25ba0e2c27d049e 0xfdc4de41cb84fa 0x73e61e8a34839b 0xb601681b510fd) (w 0x24ac4a2818113d1 0x2ec07741b58b86 0xfa4003891b10de 0xe446c41d3805a)) (q (w 0x240421388150176 0xb443788a10006 0x6d40c788888073 0x4c4429891f0db2) (w 0x228404080010336 0x21bc47688bf0f8e 0x240421280071236 0xe448e886f19c2))) (q (q (w 0x74c40a4007805a 0x1fcc01c891d000e 0x24044d7891e800f 0x242c45080030002) (w 0x264a016c7f3000e 0x242c05d88150836 0x30c48080af000e 0x69a01cc7f310de)) (q (w 0x4c6003890b0c62 0x247c0038bd91215 0x1620c7c8a10002 0x2404000891f0262) (w 0x242c3f988a10006 0x6fc0284059800e 0x3274410816b13ae 0x63c02c81771252)))) (q (q (q (w 0x4c4003890b0f92 0x1464508001123e 0x244c444840b00a5 0x8a4019819d1182) (w 0x1640bb80511236 0xe4437818f02aa 0x228400189010796 0xce003890b0fe6)) (q (w 0x205407781251235 0x105c20d840d13ae 0x240448f803307d2 0x242c45080030002) (w 0xb448e87f3000e 0x1bea003c8350072 0x8c4677402d984a 0x2dc495802c8067))) (q (q (w 0x1d5a016c3f316f6 0xf1c4c140398002 0x1e4201dc03f0076 0xec3a687570006) (w 0x2600980090022 0x1a008c4db000d 0x1274173401389ae 0xfe23b80068077)) (q (w 0x120a028c47d000d 0x155c0034053893a 0x3be25c800680b3 0xf2092c49d0ac1) (w 0x1364003403d893a 0x63e23f80068263 0x1a0cdc55b000d 0x268c00341a78abe))))) (q (q (q (q (w 0x6fe53a8006836b 0x1a0e9caff000d 0x1b5400341d7915e 0x76e58a800683b3) (w 0x1a0eeca3f000d 0x70c00341e398d6 0x79625f80068387 0x1a0f3c9d3000d)) (q (w 0x2e9c00341eb9526 0x7c6458800683db 0x1a00fc01f000d 0x1274592405f80be) (w 0x7de223800683e7 0x1a0afc15f000d 0x67438740078242 0x1d3438680cf10ce))) (q (q (w 0x18a43ab80030042 0x27c2090c0090e9e 0x2bc1f4810f12c2 0xc4418983a30202) (w 0xaf415f83070572 0x439380030e9a 0xc3a683c70012 0x33c4c641018e9e)) (q (w 0x43938121084e 0x4043b082bd0572 0x40600480030e9a 0x351201ac0351405) (w 0x4c424b412185a6 0x2403941f9807e 0x806004887c80e7 0x24a2101c00911e5)))) (q (q (q (w 0x2415e42058012 0x8260048310840f 0x1eda105c0090571 0x245fa420d8012) (w 0x84e00485ae8423 0x12a10ac0091265 0x24071404b8012 0x17e004805e81c7)) (q (w 0x1920adc00902b5 0x2402240658012 0x1161e3830c8013 0x2eba0adc21502b5) (w 0x88e3648bf9184a 0x1fbc44e819d010d 0x2a02043c911109e 0x8961ba898304a2))) (q (q (w 0x75a116c03b078e 0x8b40da81310756 0x242429a89c905d6 0xec60841d7834a) (w 0x14d44e482eb0336 0x75c0d2861f1212 0x1fbc043889d0042 0x243c48880ff1272)) (q (w 0x21c000889c810f 0x227400187ee810f 0x21e04381d791fa 0x8b631085470409) (w 0x22dc4728c350d3d 0x564154422f8f7e 0x63c0d64159850a 0x6b602c861e831f)))))) (q (q (q (q (q (w 0x112043c08710d5 0x448842318076 0x7da11acc7514b6 0x21aa0fbc013007e) (w 0x148c0fa423d924e 0x80409541f583be 0x40c044401d803a 0xb64a2802c8113)) (q (w 0x75c11e83c702b5 0x1fba081c2990bb6 0x204401686d902ae 0x443589110206) (w 0x21c47288b70f7e 0x1e040b241039062 0x1b645af81590446 0x2044435802d805a))) (q (q (w 0x20c447288b70f7e 0x4ae0438103110a 0x47e11c85c3023d 0x25144a7866f0bd1) (w 0x170c0eb86d91256 0x40c442808710d6 0x8bc5db87ee82b3 0x5964a78025032a)) (q (w 0xa14141810d1256 0x20c4095886b023e 0xab43df88b711ca 0x22142b38d3902b2) (w 0x253a100c0870206 0x15d2111c1d71a36 0x18c041804d093e 0x74435a86b708ea)))) (q (q (q (w 0x1b2c2ce8055030e 0xf4426a82230d7e 0x143420488d507a6 0x2dec2f485e707d2) (w 0x75c1c0823d03d2 0x8e40d280dd021a 0x47c14282830b86 0xab43df88b711ca)) (q (w 0x1aac2b38d3902b2 0x4ac43582010eb6 0x21c4188103110a 0x1e043648164809b) (w 0xa140ac82ad009a 0x434435811f0506 0x34e408188850256 0x21c47288b70f7e))) (q (q (w 0x13644e85671062 0x3600a800d019d 0x265a00acc9510d5 0x24340eb838101a2) (w 0x8d200ac015009a 0x57a00ac015009a 0x2ae444f806f0462 0x674058404d9046)) (q (w 0x338a037c00100c7 0x108c2088399140e 0x20e67c8c1909ba 0x21e1a783fb08b5) (w 0x34601d8485094d 0x44c06880451231 0x116026803b0002 0x34603582150095))))) (q (q (q (q (w 0x16a41bb81c50f49 0x3340658727031e 0x264c00089251272 0x24940228113084e) (w 0x79a081c04d0002 0x1c9c0a782d70bf6 0x4c401f8971048a 0x44c1e3893906ea)) (q (w 0x6f441d411f8002 0x8dc12686570db6 0x108c2088ce303da 0x20ea095c0bb029e) (w 0x29c1d9842d05de 0x4ac08088df1986 0xf1c49c818f023e 0x248c081881b06ea))) (q (q (w 0x44c00a87f90c6a 0x1340008925008a 0x2c40da87948207 0x1fe40818001078e) (w 0x11402680010226 0x16ac2ef80a48207 0x206a08fc2370472 0x2bc05d89930826)) (q (w 0x39c1e188de8257 0x27cc40d86870e5a 0x2fec1bb83e90826 0x1fe40b683c70256) (w 0xc2400a81030002 0x39e026811306ee 0x237c3468ca11075 0x1fe4095824d0d8e)))) (q (q (q (w 0x39c01f811f002a 0x44c0008377008a 0x20442c40e7809a 0xdc0f389230a6e) (w 0x23e4098803f05a2 0x28ac67188cb0fa6 0x543fc810301ce 0x1340898001008a)) (q (w 0x2060988a2a806f 0x1b2c36d8bcf1771 0x1afc32b83ed07f6 0x8e44a788c1021e) (w 0x21640e180a50b86 0x20ec2708001033a 0x5b40898a470c7a 0x5404080370bc6))) (q (q (w 0x43fc80450206 0x18f452340e7809a 0x40c04085e30226 0x4ae0268001008a) (w 0x10b41f483c3130d 0xdd41d9899311be 0x5b40e180a50b86 0x78c12b8a470b6a)) (q (w 0x1fe464680010102 0x4ac41d81130002 0x40c01b80e7015e 0x540268001008a) (w 0x1160008896806f 0x13647c803b00fd 0x2382022c04511f1 0x225c0018001009a)))))))) (q (q (q (q (q (q (q (w 0x18c4022404d8fd2 0x13340278460808b 0xd0419f833d0786 0xdc0b68021119e) (w 0x1fa40268015112e 0x1fe63e8014809b 0xda040c3c90029 0xbbc46740e78c5e)) (q (w 0x544158341112e 0x11407388f10fd2 0x4c40d288e8808b 0xc52388e081cf) (w 0x39c02287e9112e 0xda022c04d1056 0x5201bc62b0c72 0x18dc00a404d8c62))) (q (q (w 0x40e1e5801481cf 0x52095c62d0029 0x106400a414f8c72 0x57e210801482b3) (w 0x520b2c1770029 0x18cc00a41778836 0x63e20e8014830f 0x520e1c4170029)) (q (w 0x10e400a41c58876 0x78e21f801483af 0x520f3c3670029 0x103400a41ed86c6) (w 0x85620780148403 0x520bac1750029 0x117c00a422388d2 0x562318014845f)))) (q (q (q (w 0x10aa0bdc44902f5 0x11240be42318892 0x8d6315826c82fb 0x20c078c63501e1) (w 0x8de0e2861e8107 0x2f2a022c04510c9 0x244117423d838a 0xf841cf4015802a)) (q (w 0xc420409187b2 0x3c01c423f8fb6 0x126429980170032 0x33e08680ce8073) (w 0x17442cf82d10071 0x217201cc9390ba6 0x88a086c9390002 0xcbc6278a2f02aa))) (q (q (w 0x1a340628ae50fc2 0x31411c824d0d8e 0xe3c1fc8080849f 0x93c4af83bb018a) (w 0x93e1608239018a 0x95e401827d1639 0x42e985d1049e 0x17d42ea80a51272)) (q (w 0x167c2fb84990bf2 0x24e40008823021a 0x226c49c8001112a 0x93e49c80010072) (w 0x1264304833118fd 0x93c2e985d10b3e 0x24e4000810d02a6 0x14cc57240398072))))) (q (q (q (q (w 0x174c2e880010072 0x11436840399272 0x93e022864c821b 0x19b212fc0450df5) (w 0x1143294261808a 0x9b6022870084cb 0x2eea137c0450811 0x1144cd4271808a)) (q (w 0x5ce022817284e7 0x33a213ac0451869 0x1140b74283808a 0x67e022819e82df) (w 0x4ea03cc04500f1 0x114011413b808a 0x176022805c8047 0x2f2016c0450059))) (q (q (w 0x83c1b44045808a 0x1c42da85b70c02 0x54460740718072 0x28f43f040bd833a) (w 0x1a1c040889502a3 0x198c40180c514a6 0x208c1dd85b71a6a 0x54c30083e91136)) (q (w 0x16aa107c03900e2 0xa261b683b504a2 0xa241c483c10fc1 0x5440c78ae508f2) (w 0x1c5c44a803b07b6 0x208c05e86c70d1a 0xe430083e91136 0x1c40a9820f036a)))) (q (q (q (w 0x54c01c860304ae 0x1f8205ec82300e2 0x54c30080bd01f2 0x208a038c03900e2) (w 0x14d442080bd833a 0x2c2038c85d00e2 0x464640b18002 0xc59a40f98162)) (q (w 0x89412881fe82a3 0xf1c60889830882 0x18a40a889cd0076 0x1c401c80b101f2) (w 0x5460ce802081f3 0x762ef81070039 0x97409e809b0df1 0x6540b784e700aa))) (q (q (w 0x7143114025804a 0x4f62e18954820f 0x30c20a9c2030b09 0x8a45c8850909a2) (w 0xa840f1862282df 0x80e1428c1683ff 0x1ca107c9410159 0x78c0a9416582ca)) (q (w 0x8120a9c5551796 0xec20f3c62103ce 0x95e0e282258102 0x180212ec3ed04e5) (w 0x346c650428582b2 0xdfa144c6db0d12 0x310a145c10302b2 0x292441d428d8452)))))) (q (q (q (q (q (w 0xa4e01f8494851f 0x1f7c3eb813905c9 0x287404687308273 0x3c29b81210d5e) (w 0x16c017813f03ea 0x188a046c27705ae 0x7a413f4121840a 0x7d61bc8206827f)) (q (w 0x1fe081837500fd 0x16aa103c00110e9 0x260a0c8c4810322 0x42c42c42958206) (w 0xebc0f242978c5e 0x27c0c681bf0312 0x7ac0cd81d90c3e 0x32ca04fc5ff0ba2))) (q (q (w 0xddc09a410b8216 0x11420c4c4110ba6 0xef41ab8c49050e 0x16fc2a08b18831b) (w 0x76601d807e837f 0x40c42881e5836a 0x2164026823f109a 0x20f2143c8410002)) (q (w 0x121414dc81d151a 0x2a2143c287053b 0x3dc150c7650dc2 0xaa65bf84d5054b) (w 0x1faa155c011148d 0xa1c15488550106 0x24e442c823f109a 0x20742f1810b0002)))) (q (q (q (w 0x211c41e87db1082 0xaa61468a828217 0x175c2ec82d10931 0x2a0c07b85010b3e) (w 0x214415084d50452 0x213440e8847053a 0x1f6c000800310b2 0xa6a14ec841050e)) (q (w 0xa7442a83c7132e 0x211a11fc23f109a 0x1b7c399816d144e 0xa1c3ed881d0152) (w 0x8fc14b88551082 0x24c5bd80448537 0x251414d83fb107a 0x207405486d91256))) (q (q (w 0x1f6c421879b1082 0x21540858857050e 0x97a085c23f052e 0x354086407780ee) (w 0x3560fd804f044e 0x27220fdc37512c1 0x9d2113c12b02be 0x2dec12f423f976e)) (q (w 0xa1e05b83f3184a 0x97a14bc0390c09 0x8f214dc5bf0b82 0x40c1d04187830e) (w 0x5dc111423d86ea 0xa864038828853b 0x8b20b2c17502c9 0x91c085417580b2))))) (q (q (q (q (w 0x1600286d8855f 0x188c29f828102dd 0x14153416f8c3e 0xa0414c885b0b86) (w 0x1642e800110ea 0xa3a0a9c51f02a5 0x21cc314885d0002 0x14040218a82851f)) (q (w 0x28c1b940439392 0x81e103885c8147 0x13410342b38c5e 0x207c69e82a8856b) (w 0x21c428484cf02da 0x1f7442e828f0566 0xaa615a886310da 0x1f74001828b10d1))) (q (q (w 0x21cc42e80011272 0x42a145c28f090a 0x108c4e485390342 0x3da159c00110ea) (w 0x5b44388d3d051a 0x24ba07bc81f09a6 0x2b9c2aa8621078e 0xad61e38188851b)) (q (w 0x173c24282b3051a 0xa3c155803b10e6 0xc42e428d90ba 0xa34159c869051f) (w 0x3c4159428d903e 0x3c6439828d10da 0x54e2aa81e702a5 0x804090c0150241)))) (q (q (q (w 0x7640f841e783ae 0x7c2146c62f10d2 0xa3c14642b38c5e 0x1f72146c0810fba) (w 0xa3e1e388690006 0x2172024c0490215 0x3c43ee42b7851e 0x2d84354825c81e3)) (q (w 0x1b6c2f48c8316be 0x32843438689128a 0x2b9c18c8785015e 0x176c2eb85d910b6) (w 0x21a442f879f0b76 0xa245b0425d8006 0xd2144c00310d2 0x2f340cb80990596))) (q (q (w 0x197439e8ca101d6 0x141464187810ef6 0x5b41e1804f09a6 0x6cc1078b5e8133) (w 0x26413940eb8436 0x1d603a82128133 0x2620cbc29902b5 0x217c3cf828901d6)) (q (w 0xffc3ff819710b6 0xc43483e907da 0x97403a81a10216 0x3c414681f110ba) (w 0x218c050886d0fba 0x2e5203ac62f056e 0x1e0431186e10502 0x170c4c385e9085a))))))) (q (q (q (q (q (q (w 0x3545eb409982da 0x2d439b86e10cba 0x188c3ff842d05e6 0x2640528299032e) (w 0x5b41e1860b0f3e 0x26642e800310d2 0x97404c83fb00e9 0x18bc42e81a10216)) (q (w 0xa3443187dd103e 0xadc05080f110da 0x1b840ab87fe80eb 0x15bc111876502ca) (w 0x69c02f81c303da 0x18840f18ae70a7e 0x1354434816f03ce 0x140f58509103e))) (q (q (w 0x21c44368d3d0516 0x217400185b91802 0x88a02fc07510c6 0x1e041a686e10036) (w 0x2b9c3478a4f0386 0x7ac02f85bb0bb2 0x21a41458509000a 0x207c43884d51a7a)) (q (w 0xc2dc8c0110da 0x1603a886310ba 0x173c42d8bd310e5 0x21b400280f70bb6) (w 0x217440f807510e2 0x2f040e7400590c6 0x16842eb85d905a2 0x21a41e1816d054a)))) (q (q (q (w 0xec03f84d50006 0x21c42dc80050262 0x34f440f800310d2 0x16431807510ba) (w 0x10b40698afb18c5 0x21c401d8c111306 0x13c03a800310d2 0x5b443183c3103e)) (q (w 0x74c36e80a88037 0xf0c1ab801b0262 0x135400282a9009a 0x34f440f887110c6) (w 0x2174147807510ba 0x2042dc40058fba 0x17e00282068037 0x1f6203ac229039d))) (q (q (w 0x5b403a40998042 0xc3f840758786 0x202426a8816816b 0x1f9c26a87f481ab) (w 0x3c604081b481d7 0x444f40f7809a 0x108c0d4416f9232 0x15dc0fe856c8343)) (q (w 0x6160c281d0834f 0x74e23c85210929 0x14cc54382991585 0x78e31480390c02) (w 0x59c0f5c1cf0fcd 0xf20f6c3bb0036 0x76c0d78a730ab2 0x17fc1d483ad0fea))))) (q (q (q (q (w 0xa64134862303da 0x1f641108ccd0482 0x78c1f489d90072 0x18a464d810b03a6) (w 0x3da0e9c7d70fc2 0x78e0fb87f5037a 0x9540f1803b01e5 0x93432b86db04a6)) (q (w 0x1f8402f80c50472 0x78e0d2805e818b 0x76a0f6c7f10fb2 0x115c21689670076) (w 0x1b7c39987e706ae 0x25141ff85ef0a02 0x59c11482ad0db2 0x1ccc69f41f18fc2))) (q (q (w 0x59c15683ff0dbe 0x7c41dd81ea83ef 0x59c11481f70fda 0x7ae3ec83ff0fc2) (w 0x1cb41568b6516ed 0x27cc5658c6d0db2 0x1e3c3f1805f1926 0xef43f083ff02ce)) (q (w 0x7c63ec87ed0fce 0x161c0fbc52b0215 0x1fd20fec2190442 0x1fe40f881eb018e) (w 0x42a0f5c7e10002 0xf3c13741f196b6 0x63e0c78a86840f 0x1f643f680c50461)))) (q (q (q (w 0x1f5c26e8083048e 0x814305808512d2 0x7b42e782990fbe 0x63e10a818e818b) (w 0x3140a981ed010a 0x13742c340858b9e 0x15540798a86818b 0xec26e858304aa)) (q (w 0x81411980c506ca 0x1640098582818b 0x4e1028233018a 0x187a02cc187031d) (w 0x14742bc8a8703ae 0x173c0a781a90a5a 0x1660a7801b00b2 0x1f82062c3830b39))) (q (q (w 0x1640a7c7f90002 0xa5c62c818e80b3 0x7cc113893682a7 0x39c02c8153036a) (w 0x85c3f080010ff2 0x54c0d587f082a7 0x2040e281070c3e 0x407389390ff2)) (q (w 0x54e3ee81e90fc2 0xec0e28845020d 0x449c87f9036a 0x61e04087e101ce) (w 0x26c40bc8525031d 0x43fc80e704f2 0x6a60a9810b0fc2 0x1de1b8836f00ed)))))) (q (q (q (q (q (w 0xb3403b8aef0719 0x1b1c3628717127a 0x1fb42708c93129e 0x57c0ac818f0fae) (w 0x1fd43c787e307d2 0x1f7c0c387f100b2 0x2042dc84c10352 0x48202cc0e70fba)) (q (w 0x149429c8a8703ae 0x42c04080590c02 0x43fc893902a6 0x93a02cc0e70fc2) (w 0xc3c1018283043e 0xef44c187ec80ef 0x187c21684510776 0x1bfc3998c490a7e))) (q (q (w 0x10c36e86df07d2 0x8a41408255054e 0x449c87f90fb2 0x10e02c83570fc2) (w 0x26720a9c19d0215 0x2c2c3b286e1025a 0xec02187770a7e 0x1f6411480590996)) (q (w 0x24e43fc87dd0fea 0x7b43f387e10002 0xf41d682588087 0x2142d3847b0c46) (w 0x350c0e9827f092a 0x306411685550ab2 0x1d4426e80a10a4e 0x449c87f90086)))) (q (q (q (w 0xf63f087dd153e 0x1ce2021c629029d 0x140430f8601085a 0x1ccc5858a830a7e) (w 0x6f436e86df0dfe 0xd5c26a822902ce 0x9f404f8d42810b 0x24e43fc86030c02)) (q (w 0x5e413e8152813f 0x350c2908a9c8143 0x1fe43eb809f0142 0x27e3ec80430002) (w 0x1f6404f80850fcd 0x449c87f9007a 0x1f843ee80590086 0x16400f87f480b3))) (q (q (w 0xf43f080010ff2 0x2514143403d8086 0x1660cc810a8087 0x49204fc4810ea9) (w 0x9dc08540a1842e 0x4b613c810a824b 0x42a0a7c5350215 0x9f408541538a72)) (q (w 0x16e02d810a82b3 0x42a0afc5230215 0x77c08541678a4a 0x63e0ea810a830f) (w 0x42a02bc0570215 0xc740854199954a 0x7561a4810a8353 0x42a035c06b0215))))) (q (q (q (q (w 0xcec08541df92b2 0x1ee03d810a83db 0x42a032c0650215 0x27c08541f385b6) (w 0x5a60b4810a813f 0x42a097c12f0215 0xcc0854047808e 0x26004810a8067)) (q (w 0x42a044c0890215 0x72c085415b82b6 0x60e0c1810a8397 0x42a046c08d0215) (w 0x25408540d181a2 0x816698810a812b 0x42a07cc1e901f1 0x4c0854197832e))) (q (q (w 0x7600e80948027 0x1d7a04ac0b5113d 0x5c00780b58202 0x5e03a88de801f) (w 0x42e5138be71911 0x7a63fb81eb0fad 0x3a04ac09511fd 0x13ac02a400f8032)) (q (w 0x8e406e86cb0b3a 0x159c04c800a8033 0x14e0308052841f 0x1863f3800311a5) (w 0x83a10ac0810565 0x252107c005034a 0x2044cb820f00fe 0x1fe31782150076)))) (q (q (q (w 0x83e3fb80031209 0x8a10ac0bb1845 0x43c3c080b90dc2 0x3a011c3f7039a) (w 0x6b428e852d0882 0x2c317801102ea 0x3a008c5cf0ace 0x2e63058c670342)) (q (w 0x3642118aa101c5 0x62409a825104aa 0x173c1ba83c7076a 0xaac01d860b0106) (w 0xc0dd40e38c5e 0x3cc12a8aaa826b 0xabc11a813e82eb 0x84c2aa81750ee2))) (q (q (w 0x2e340bf8527045a 0x20bc01d813509ba 0xf400180e30022 0x159c005862f04b6) (w 0x18c0e940118b9e 0x13740bf800504f6 0x4405281830c16 0x18e2b3800b0c5e)) (q (w 0x2940c181ab0009 0x18c04a862f0022 0x294317812680c7 0x14b400740118022) (w 0x18c31780110172 0x20c15a85670016 0x46317860b00c6 0x12031c3c702b5))))))))) (q (q (q (q (q (q (q (q (w 0x176c03140839512 0x14c0fd40638532 0x188c063808300c6 0xa6400382411542) (w 0x297a003c62f0bb6 0xf0c02789870cde 0xf1c47185c30542 0x1c052816d0472)) (q (w 0x159c005862f0132 0x14e008800500fe 0x1b6c3448b730049 0x14a012c0bb0472) (w 0x18bc155803b1866 0x98a029c62f0182 0x11cc273859d0146 0x9941fd83ed04da))) (q (q (w 0x1aa44de892d049e 0x1b6c3bd820316be 0x37435f86570d96 0x322041c5c30472) (w 0x7ac16b820b012e 0x65454f8049025e 0x674041894f0346 0x14c3c787e30fee)) (q (w 0xe0403f80050132 0x2942b3800b0022 0x1e31782ab000e 0x14040fb873f0129) (w 0x176422082a280a7 0x146c370800f054e 0x88404a87810a52 0x18bc029873f0bde)))) (q (q (q (w 0x1fc1fb801f00c2 0x1f640088007041e 0x14042b3800b0006 0x12542208d0a80a7) (w 0x11141dc4097801e 0xabc039821304ce 0xcc0098aa1012e 0x140d2809509ba)) (q (w 0xc3ec801f0076 0x159c005800700a6 0x67400240138c5e 0x2c00187d90026) (w 0xc0433b40058ace 0x92c022846b0b3a 0x21c0ef829b0ca2 0x25404981811912))) (q (q (w 0x24ac4a286890e66 0x1b6c36f81a5032a 0x2f5c45c86d70db2 0x3741e188b30f76) (w 0x1fb40b68061033a 0x83c0028869105e 0x2c03f8011000e 0x95407940118ace)) (q (w 0x7f41978771012e 0x13740fb849b08de 0x67401d81a5012a 0x14434882f003e) (w 0x159c00580070c5e 0x1ac38240058022 0x460ce805e800f 0x4e0a081c701c9))))) (q (q (q (q (w 0xec1e380d90769 0x77416b820b0b4a 0x7dc097804903be 0x17c00881a502de) (w 0x142b3800b0226 0x1400580011076 0x323c39340058ace 0x2bc06680cb10ea)) (q (w 0x206c00088028023 0x2cc0a18034803f 0x32845318b9d193e 0x35402783c305de) (w 0x5b411488051012 0x2a436d86ad0d12 0x17c3fd8005102e 0x792019c7d71006))) (q (q (w 0x7c019804d0206 0x1f5c4018003101e 0x5ca00fc05f0ee6 0x33dc12f4033843a) (w 0xac406b80fd16f6 0x12659081f4806b 0x93a029c12b0509 0x2d8411f40298052)) (q (w 0x1fe0d1819516be 0x1a2446f8c4f0ff1 0x10a043c1bd0db6 0x55c3fc40439256) (w 0x1f4c45380430db2 0x1449188751196 0x53c07c87f88087 0x21d40738285036a)))) (q (q (q (w 0x21d404380958072 0x21e08980051246 0x16d4300819d029d 0xfa443a8039010e) (w 0x21e43a89250f2a 0x58404a810b11bd 0x248c3fc81130176 0x21c43a8925000a)) (q (w 0x237a04aca491232 0x44c0b08103039e 0x21c04a83bb0ff2 0x229c00289230452) (w 0x63c55e40438086 0x251401a40878372 0xe421381f0812b 0x5c0bb403982b2))) (q (q (w 0x241c002892307d2 0x7bc02240178006 0x24ac4a2809316f6 0x25e1148bd70db2) (w 0x1fc00881d5111d 0x1e040aa86e10d92 0x232c3e985ef131e 0x249400289230452)) (q (w 0x21d400189070072 0x5540ea40a3802e 0x1b8403f82ad111e 0x4414d85e90f02) (w 0x8a446587d30126 0x28c286801710ea 0xc4838039124a 0x342049c0051246)))))) (q (q (q (q (q (w 0x26f4140888f0206 0x195c36d877b1722 0x249404b80170126 0x248c00189070072) (w 0x1f4c4658875000a 0xf4c0c280548127 0x143403c82730d66 0x223c2e1892d16be)) (q (w 0xa0409b810302b6 0x2edc5c882ad16f6 0x195c36586db0ef6 0x249404b82290d7e) (w 0x248c00189070072 0x1f4c4658875000a 0x6c404f40558126 0xe7c0e483cd05a2))) (q (q (w 0x13c26a826f0096 0x179c46f850d0206 0x168c2d085bb16f6 0x195c02a86590ef6) (w 0x25c00b82290d8a 0xc4838039124a 0x232c43a80051246 0x15600f80930fa6)) (q (w 0x25c02a80110479 0x1f4c01c8925002e 0x248c43a801f1196 0x1e540018907000a) (w 0x229c3fc819d10ea 0x7a008c8750086 0x4441d401782ee 0xe602d802e8023)))) (q (q (q (w 0x12a021c167001d 0x1dd401a404b83ea 0x7cc00e40358d7e 0x1560658088803b) (w 0x8040eb85d90241 0x226081829c80f3 0x8f2049c29f02d5 0x27e05780bb002e)) (q (w 0x28e2eb819b046d 0x7a059c1c3141d 0x57c59040b98826 0x31e0bc816e8183) (w 0x2d3a064c1c50021 0x34606e85c30472 0x262014c02900b9 0x4008805f034a))) (q (q (w 0xa640cc405d91fe 0x35e0d2802081ab 0x366417819d10d1 0x38e00880f51359) (w 0x3d407185cf0109 0x4008805d120a 0x20bc06c80051206 0x22cc3dd809711a6)) (q (w 0x14481882f10d2 0xa6408340858fda 0x211431140d98bb6 0x20412b81c50b42) (w 0x4404289a70076 0x269c02e80f10002 0x7202ec001010a 0x134051401d8492))))) (q (q (q (q (w 0x406a8010810b 0x72c0f680428147 0x38e21182048087 0x4b407180a3001d) (w 0x431480108147 0x39600288c281c7 0xa0446d80371541 0x1a3436d8c4f16ee)) (q (w 0x253c11486c70cae 0x4401080bb118a 0x400880530002 0x29400f803d02ce) (w 0x180201bc0a30086 0x3c0a9842301c6 0x35c0084037806e 0x40c0f340438002))) (q (q (w 0x14c62788d680a7 0x7c0ab86db0d12 0x31c5b781590bfa 0x8401b84110086) (w 0x53c01e80010022 0x28c3148c668147 0x173c01b80010022 0x126201bc00300ba)) (q (w 0x42051c5a5072e 0x44402e40c783ae 0x91408040d78006 0x67423c80c11502) (w 0x70c100800d1732 0x44010807502ee 0xfa400289210002 0x2374001805d072a)))) (q (q (q (w 0x40c533400d81ae 0xfa400688dd00ea 0x4008802101ae 0x14490800300ba) (w 0x40c07f81e4801b 0xd5c56c40758022 0x13c26a80a90786 0xb0446e80750183)) (q (w 0x1740088021001a 0x1449080010006 0x4008802119e2 0x16845308574801b) (w 0x5dc044839f069a 0xab4140801f02aa 0x1b6c0548b9102ae 0x8a436286570dfe))) (q (q (w 0xc02e85b90982 0x1b6410a810680eb 0xa640cb801f02ae 0x1d44a780a50bb6) (w 0x2bc0088021033a 0x1d6000800300ba 0x7c066806b0095 0x2944f9821507d2)) (q (w 0x2f5c0ce88c10db2 0x2bc03a804d02da 0x400880210452 0x1a03ac00300ba) (w 0x7c64480cd0196 0x1b6c05282150d12 0x2f5c0ce88c10db2 0x17403a810302da))))))) (q (q (q (q (q (q (w 0x8411480af0006 0x172003c0010022 0x3a03ac00303b2 0x21408882010386) (w 0x44001805d00ea 0x4c01040758002 0x1a1c0b680010022 0x85436c8b9517ae)) (q (w 0x2edc10d810d0027 0x85436c8bd7172a 0x21600080110042 0x334065806b0201) (w 0x1740528085003e 0x44010819d0006 0x253a044c0af0002 0x8400180890106))) (q (q (w 0x39405780010022 0x236a044c0050f96 0x14363868d1912 0x4008816d0042) (w 0x2240fc8d4881af 0x1e003800500ea 0x3b408080410071 0x49403583bb003a)) (q (w 0x1a241f4801f074e 0x1b6436d89f3042a 0x1c001805d0152 0x40088021033a) (w 0x18c00f403982da 0xc02e87cb010a 0x40088021033a 0xe600280a50072)))) (q (q (q (w 0x7fc6668109001d 0x70c2d483790532 0xe9c1d1807902ee 0x442ed8103009a) (w 0xc02e80390083 0xe605280070002 0x4001804100b9 0xba020c0a5000e)) (q (w 0x11c033817d0116 0x49403581f500b6 0x1de42ed80bb003e 0x1bc0008011014a) (w 0x104001805d000e 0xc02e83a50072 0x49406a402f800e 0x109400780010022))) (q (q (w 0x106001805d0826 0x2ec00f802f033a 0x4401080a50072 0x143e5402f8002) (w 0x1b24054807f0073 0x1dd43c080d10dc2 0x16e00080110042 0x16c4de83e90221)) (q (w 0xbe001805d005e 0x253c5b980970049 0x1b2c068892b0d12 0x8436b86d90db6) (w 0x5b42e180010022 0x26f41fd892d10f2 0xbc081402580b6 0x1c533800300ba))))) (q (q (q (q (w 0x14a003c00300ba 0x714117402f8bb2 0x71400a4053865e 0x7fc04980730206) (w 0x134001805d0bae 0x5c200ac0010022 0x43c05282990482 0xe4c0bb801f0176)) (q (w 0x174003801507d2 0x4008804d0006 0x3c1988052802b 0x40c026802f002a) (w 0x4008800300ba 0x2ab200ac00d000e 0x16c49583bb06ea 0x1b6401282390b86))) (q (q (w 0xa0414c8b95014a 0x4008800300ba 0x192012c00d002a 0x26cc199811b033a) (w 0x1741ba8b33001e 0x400880210006 0x1a40bd800d000e 0x9400a817d011e)) (q (w 0x3e001805d078e 0x1f0c45d80971a45 0x5400080110042 0x8400781a5001a) (w 0x2452007c0010022 0x1f0c45d8005012e 0x22a43d88096804b 0x400880210182)))) (q (q (q (w 0x3400a80070582 0x41422083e680a7 0x176420981af0412 0x3c16b82d106ee) (w 0x4008800300ba 0x540bd800d000e 0x8441ba86ba801f 0x400885d7062a)) (q (w 0x1c001805d05ae 0x82007c00f001a 0x540008011004a 0x3c0d28025801a) (w 0x3e00080110042 0x18e092818704d5 0x26f449683fb04e1 0x18c052805b10f2))) (q (q (w 0x14c27080e500de 0x37c021802505a2 0x3c0a5814d028e 0x44001805d02f6) (w 0x3400a80070002 0x12140298270801f 0x26f41fd892d10f2 0x18e00a800d00b6)) (q (w 0x8241cd810501c1 0x176410881af0096 0x18c27082d106ee 0x9416b805301ca) (w 0x16c4de83e90086 0x4008800300ba 0x960068015000e 0x10402380550415)))))) (q (q (q (q (q (w 0x94052812500d6 0x34003800300ba 0x35c0144003801e 0x2edc07280390436) (w 0x4c36c80a917ae 0xc00f80bb042a 0x84006801500de 0xda001c0010022)) (q (w 0x4008800302a2 0x252001c03d0003 0x63403040079256 0x4dc01187df0bb6) (w 0x1d6c5c882ad0502 0x8a400386d90e5a 0x143fa87e30f1e 0xfdc1c0807d0022))) (q (q (w 0x1f6400080030fee 0x43ec400d8002 0x76c04188ac801f 0x24b42f4850107d2) (w 0x3402e87e30f1e 0x1fdc05285c30472 0x4e000800f0006 0x274131801903a1)) (q (w 0x33dc0ca86b30136 0x1dc5af824d04c2 0x1b843648bcf061e 0x4c3ba87810d96) (w 0x29411c85c3001e 0x143fa87e30f1e 0x3e00080030fee 0x4e400e808d0169)))) (q (q (q (w 0x3c12d812500d6 0x1fdc0f581e9000a 0x3402e80010006 0x340ce8098801b) (w 0x36000807d0022 0x3e008804d01b1 0x4e006800100fa 0x1cc0b280570251)) (q (w 0xe5c0ff80db010e 0x6a45ba81af0486 0x5dc05f804b00b2 0x560268103005e) (w 0x127c17a80c505f1 0xd540e485750946 0x2f3c5af82ad033e 0x1b6435586ed0eb6))) (q (q (w 0x17401a80070d96 0x8a43f380dd002a 0x170c0ce800d01d6 0x294016801f0472) (w 0x143fa878f0026 0x2643f180030fee 0x3dc000807d0022 0x403e8011001a)) (q (w 0x3602e889a8007 0x42009c503037d 0x175c00840158bb6 0x762ec80108033) (w 0x42010c2990021 0x188c00840238c42 0xa630f8010804b 0x7a008c6270021))))) (q (q (q (q (w 0x32c00f402d884a 0xde091801e805f 0x7a01cc0cd003d 0x324112401f8232) (w 0xa40508024807b 0x8400a80248053 0x1f82012cd250192 0x217403888a519c2)) (q (w 0x1f82020c06d113e 0xfc1bd811f15ba 0x1b24411819d02d2 0x10469289ff0f02) (w 0x1c445282930a02 0x1b444f813110ba 0x227c09880410036 0xd64139401b80da))) (q (q (w 0x2b400985750366 0x8ac01940418996 0x185c51781450082 0x1aac3ad84010c2a) (w 0xac53689790d0e 0x151406e8035000e 0xf0454880c30b7a 0xef453687e08057)) (q (w 0x229444a885d07ee 0xedc01580c88067 0x1a1c07480d30102 0xec00588910f4e) (w 0x217406188a50036 0x1f841e08823009e 0x1e9c00388950066 0x2174452800b1122)))) (q (q (q (w 0x9443b40079046 0x227c03880068037 0x58c085400780da 0xae0388d4c804b) (w 0xce00383c70019 0x253c3ab81e110ed 0x2bc0178039003e 0x299c42e8007001a)) (q (w 0x1c00680b915ca 0x7e16083190066 0xe7c01c80bd0011 0xcc003800d074e) (w 0xdc533403590ba 0x1c0068035003e 0xb04036889f0066 0x195c3bd85ee803f))) (q (q (w 0x2294005850d003e 0x2a00fc3230056 0xd601588a5023a 0x45c3d7813301f5) (w 0x604013824d022a 0x9e05d86c90d3a 0x4f401387810069 0x22443d3801f0176)) (q (w 0x2c28682fd10ba 0xc9c191802b114a 0x27fc01e401f8fc2 0xfec12686570ef6) (w 0xac452850d10ba 0x16e2013c00b015e 0x14340f789ff1a4a 0x10b40ae8456806b)))))))) (q (q (q (q (q (q (w 0x8ac29f801104ea 0x26e42b681a70042 0x14341fd835313d6 0x151414840118996) (w 0x68c2cf8011001e 0x165411d811f10ee 0x1ccc126894f0fc2 0xddc4bc86c90dfe)) (q (w 0x1dd43c0877d0efe 0x1e9c03d803515ca 0x217406e80331122 0x143418c806d113e) (w 0x1c006802b114a 0x2c05788230996 0x540108022801f 0x2f8c008c53f0a8a))) (q (q (w 0xd4401588a50a1a 0x8e443b85950016 0x15145f1401590ba 0x229428680151a4a) (w 0x165400583510056 0x2f8c2d98010802b 0x21742ca823910ee 0x132c01588a50a1a)) (q (w 0x2c44a83511046 0x9c01c80088023 0x2c28685ef016e 0x1c006802b114a) (w 0x44036889f0076 0x4442e8953001e 0x260a480af001e 0x3e00583511129)))) (q (q (q (w 0x24003853b0019 0xcb43be85ee8013 0xac452850d0012 0x26005800f003e) (w 0x27fc2f685c30035 0xac452800b0a1a 0x932008c0090656 0x1c00687e1013e)) (q (w 0x443c086c910ba 0x208c2658895002a 0xf0c3f040118016 0x7c0e3889505f6) (w 0x1bbc00584cb001e 0x132c4dc85ef0ef6 0x2c28680090656 0x44007802b114a))) (q (q (w 0xb462d40099046 0x3e003800d0066 0x208c00580250fc1 0x4601588a507fe) (w 0x5240b480a30166 0x2b94168800f112a 0x2bc036889f0066 0x5a2007c007001a)) (q (w 0x227c42e8499017a 0xa54006401580da 0x33c00880a7000e 0xb5c44a803b015e) (w 0x11e4003800d002a 0x56036889f001e 0x1afc1a58207021d 0x640d88877129e))))) (q (q (q (q (w 0x32c40d781910062 0xac4528891072e 0x1384057800910ba 0xe40178757001e) (w 0x1324003800d002a 0x2c036889f112a 0x54019801718b6 0x16200bc007001a)) (q (w 0x11200dc85d017a 0x1bb4364894518da 0xf0c02782fb0dea 0x225426483571046) (w 0x1d5c00b801b0582 0x5401780390fc2 0x22443d3800f09c2 0x217401588a50016))) (q (q (w 0x2bc004806d113e 0x932007c007001a 0x1f841e1804f1496 0x2c1ab882310ba) (w 0x47c41184cb015e 0x2174036889f08f6 0x1c00683770016 0x2446084015801e)) (q (w 0x3c01980150582 0x5601d8007001a 0x4401780390ead 0x2bc003800d002a) (w 0x7044ba4011912a 0x2dec00985410eea 0x934636859904be 0x4ec020401381ba)))) (q (q (q (w 0x151459f8afd028a 0x349401440158b7a 0x2dec00a801d018e 0x25e432c86ff0ef6) (w 0x4c35f86c50cae 0x1444887a70fc2 0x2401588a510ba 0x3c1e68315015e)) (q (w 0x2c00888950992 0xb5c65840059046 0x341ba83a30f8a 0x1b444f8033000e) (w 0xf646084009800a 0x34168803b0d06 0x1b444f8033000e 0x6a4024400f800a))) (q (q (w 0x13041ab8823036e 0x70c19b8493112a 0x2fa41f4837715ca 0x2c00783a70746) (w 0xac4528007001a 0x14036889f0066 0xec0c98774801f 0x218400c83e91386)) (q (w 0x1400780090b76 0xcc003800d0016 0x76c002c02b114a 0x21742788abb0013) (w 0x2ac0c587568017 0x13bc07789711326 0x144003800d0012 0x16aa007c0050262)))))) (q (q (q (w 0xb5c00783931962 0x34028800b1a9a 0x1f82005c005000e 0x83443b810f0176) (w 0xfa41ee80b912da 0x217416b802b114a 0x341688005007e 0x25b2007c00b000e)) (q (w 0x24b400e8877041a 0x93432b877b13fe 0x1a0c00480af0a02 0xb441bb811f001e) (w 0x1c006803f05ae 0xac452885d0066 0x1e6a6800b000a 0x1c00281f91a99))) (q (w 0x21b400087f0800b 0x1f62000c1e3113e 0xc00088230162 0x500be) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  intro h18 h30 h58 h64 h91 h92 h100 h107 h122 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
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
  have u82 := (R u18 Z864 18)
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
  have good : Claims4 f s2313457 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3964,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1145 7),Z2346,(R Z3205 u122 122)⟩,⟨⟨(R u7 Z341 7),Z4055,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1553,(R u121 Z2532 121),Z3427⟩,⟨⟨Z629,Z4135,Z629,Z629⟩,(R u37 Z1885 37),Z2753,Z3670⟩,⟨Z811,Z2117,Z2906,Z3879⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z3983 u84 84),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,Z1193,Z2371,(R Z3259 u123 123)⟩,⟨⟨(R u1 Z404 1),(R Z4074 u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,(R u91 Z1598 91),Z2612,Z3472⟩,⟨⟨Z695,Z4163,Z695,Z695⟩,(R u37 Z1909 37),Z2784,Z3752⟩,⟨(R u18 Z877 18),(R Z2166 u122 122),(R u121 Z2940 121),(R Z3904 u90 90)⟩⟩,⟨⟨⟨Z141,(R Z4002 u96 96),Z141,Z141⟩,(R u121 (R u91 Z1274 91) 121),(R u107 Z2420 107),Z3318⟩,⟨⟨Z455,Z4094,Z455,Z455⟩,Z1712,Z2647,Z3564⟩,⟨(R u7 Z722 7),(R u37 (R u7 Z1973 7) 37),Z2807,Z3782⟩,⟨(R u18 Z971 18),Z2238,(R u57 Z3111 57),Z3926⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4021 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1471 u30 30),Z2483,Z3351⟩,⟨⟨Z559,Z4114,Z559,Z559⟩,Z1765,Z2700,Z3619⟩,⟨Z770,Z2051,Z2855,Z3830⟩,⟨Z1067,(R u101 Z2313 101),Z3155,(R (R Z3945 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3968 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1158 71),Z2351,(R Z3210 u122 122)⟩,⟨⟨(R u71 Z364 71),Z4060,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1562,(R Z2562 u58 58),Z3434⟩,⟨⟨(R Z647 u69 69),Z4147,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u101 Z1891 101),Z2764,Z3690⟩,⟨(R u65 Z849 65),(R Z2140 u58 58),(R u57 Z2919 57),Z3884⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3987 u84 84) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1200,Z2375,(R u124 Z3291 124)⟩,⟨⟨(R u65 Z418 65),(R Z4079 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2616,Z3508⟩,⟨Z700,(R u37 Z1913 37),Z2791,Z3757⟩,⟨(R u18 Z881 18),(R u107 Z2197 107),(R u121 Z2944 121),(R Z3910 u96 96)⟩⟩,⟨⟨⟨Z158,Z4006,Z158,Z158⟩,(R u121 Z1280 121),Z2435,Z3323⟩,⟨⟨Z462,Z4100,Z462,Z462⟩,Z1727,Z2653,Z3570⟩,⟨(R u71 Z736 71),(R u101 (R u71 Z1999 71) 101),Z2815,Z3792⟩,⟨(R Z995 u28 28),(R u124 (R u107 Z2255 107) 124),(R u57 Z3118 57),Z3930⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4025 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1493,Z2487,Z3380⟩,⟨⟨(R Z570 u28 28),Z4120,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1825,(R u37 Z2716 37),Z3651⟩,⟨Z775,(R Z2059 u100 100),Z2869,Z3852⟩,⟨Z1076,Z2329,(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z3949 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3973,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1169 71),Z2361,Z3230⟩,⟨⟨(R u71 Z369 71),(R Z4065 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1574 u27 27),Z2579,Z3443⟩,⟨⟨(R Z673 u30 30),Z4152,(R Z673 u30 30),(R Z673 u30 30)⟩,(R u101 Z1898 101),Z2770,Z3708⟩,⟨(R Z859 u82 82),Z2145,(R u57 Z2923 57),(R Z3896 u76 76)⟩⟩,⟨⟨⟨Z88,(R Z3992 u84 84),Z88,Z88⟩,Z1212,Z2392,(R u124 Z3296 124)⟩,⟨⟨Z441,Z4084,Z441,Z441⟩,(R u37 (R u1 Z1666 1) 37),Z2626,Z3515⟩,⟨Z704,(R u101 Z1936 101),Z2795,Z3761⟩,⟨Z917,(R (R u107 Z2217 107) u123 123),(R u124 Z3095 124),(R Z3915 u100 100)⟩⟩,⟨⟨⟨Z164,Z4011,Z164,Z164⟩,(R u92 (R u91 Z1370 91) 92),(R Z2456 u64 64),Z3327⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4104 u100 100),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,Z1755,Z2660,Z3610⟩,⟨(R u71 Z746 71),Z2023,Z2829,Z3816⟩,⟨(R Z1046 u5 5),(R u37 Z2281 37),(R u121 Z3136 121),Z3936⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4030 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1497,(R u57 Z2497 57),Z3386⟩,⟨⟨Z602,Z4124,Z602,Z602⟩,Z1839,(R u101 Z2734 101),Z3656⟩,⟨Z780,(R u57 Z2074 57),Z2882,Z3866⟩,⟨(R Z1125 u82 82),Z2336,Z3186,(R Z3954 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3978,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1182,Z2367,(R Z3234 u64 64)⟩,⟨⟨(R u1 Z389 1),(R Z4069 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u91 Z1592 91),(R (R Z2592 u82 82) u122 122),Z3452⟩,⟨⟨Z685,Z4157,Z685,Z685⟩,Z1905,Z2778,Z3715⟩,⟨(R u18 Z869 18),Z2154,(R u57 Z2927 57),(R Z3900 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3997 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1242 57),Z2411,Z3304⟩,⟨⟨Z450,Z4090,Z450,Z450⟩,(R u101 (R u65 Z1692 65) 101),(R Z2642 u123 123),Z3531⟩,⟨(R u7 Z714 7),Z1957,Z2799,Z3769⟩,⟨(R u91 Z954 91),(R (R u107 Z2222 107) u123 123),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z3920⟩⟩,⟨⟨⟨Z289,Z4016,Z289,Z289⟩,(R (R u91 Z1393 91) u123 123),(R Z2460 u64 64),Z3335⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R Z4109 u100 100),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,(R Z1759 u100 100),(R u124 Z2675 124),Z3615⟩,⟨Z761,Z2030,Z2841,Z3826⟩,⟨Z1053,(R u101 Z2304 101),(R u121 Z3143 121),(R (R Z3940 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4051,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1535,(R u121 Z2519 121),Z3410⟩,⟨⟨(R Z621 u5 5),Z4130,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1843,(R u101 Z2742 101),Z3663⟩,⟨(R (R Z805 u76 76) u96 96),(R u121 Z2100 121),Z2886,Z3875⟩,⟨(R u7 Z1135 7),Z2342,Z3194,(R Z3959 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3965 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1146 7),Z2347,(R Z3206 u122 122)⟩,⟨⟨(R u7 Z343 7),Z4056,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1555,Z2537,Z3428⟩,⟨⟨Z631,Z4136,Z631,Z631⟩,(R u37 (R Z1888 u5 5) 37),Z2755,Z3675⟩,⟨(R u18 (R u1 Z814 1) 18),Z2119,Z2907,Z3880⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3984 u84 84) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1195,Z2372,(R Z3260 u123 123)⟩,⟨⟨(R u1 Z405 1),(R Z4075 u96 96),(R u1 Z405 1),(R u1 Z405 1)⟩,(R Z1603 u96 96),Z2613,Z3488⟩,⟨⟨Z697,Z4164,Z697,Z697⟩,(R u37 Z1910 37),Z2786,Z3753⟩,⟨(R u18 Z878 18),(R Z2167 u122 122),(R u121 Z2941 121),Z3907⟩⟩,⟨⟨⟨Z152,Z4003,Z152,Z152⟩,(R u121 (R u91 Z1276 91) 121),Z2424,Z3319⟩,⟨⟨Z456,Z4095,Z456,Z456⟩,Z1723,Z2648,Z3566⟩,⟨(R u7 Z723 7),(R u37 (R u7 Z1974 7) 37),Z2808,Z3783⟩,⟨(R u18 Z973 18),Z2241,(R u57 Z3112 57),Z3927⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z4022 u90 90) u100 100),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1472 u30 30),Z2484,Z3352⟩,⟨⟨Z564,Z4115,Z564,Z564⟩,(R Z1787 u43 43),(R u37 Z2703 37),Z3620⟩,⟨Z771,Z2052,Z2856,Z3831⟩,⟨(R Z1070 u69 69),(R u101 Z2316 101),Z3158,(R Z3946 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3969,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1161 71),Z2353,Z3211⟩,⟨⟨(R u71 Z365 71),Z4061,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1563,Z2568,Z3436⟩,⟨⟨(R Z651 u69 69),Z4148,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u101 Z1892 101),Z2765,Z3696⟩,⟨(R u65 Z851 65),(R Z2141 u58 58),(R u57 Z2920 57),Z3885⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3988 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1201,Z2377,Z3292⟩,⟨⟨(R u65 Z421 65),(R Z4080 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R Z1631 u28 28) u64 64),Z2618,Z3509⟩,⟨Z701,(R u37 Z1914 37),Z2792,Z3758⟩,⟨(R u18 Z882 18),(R u107 Z2201 107),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3912⟩⟩,⟨⟨⟨Z159,Z4007,Z159,Z159⟩,(R u18 Z1296 18),Z2442,Z3324⟩,⟨⟨Z473,Z4101,Z473,Z473⟩,Z1728,Z2654,Z3589⟩,⟨(R u71 Z739 71),(R u101 (R u71 Z2000 71) 101),Z2817,Z3801⟩,⟨Z1023,(R u124 Z2261 124),(R u57 Z3123 57),Z3931⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4027 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1494,Z2488,Z3382⟩,⟨⟨(R Z571 u28 28),Z4121,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1829,(R u37 Z2719 37),Z3652⟩,⟨Z776,(R Z2060 u100 100),Z2875,Z3854⟩,⟨(R Z1100 u30 30),Z2330,(R (R Z3182 u30 30) u64 64),(R Z3950 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3974,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1172 71),Z2362,Z3231⟩,⟨⟨(R u71 Z370 71),(R Z4066 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1579 u27 27),(R Z2588 u122 122),Z3445⟩,⟨⟨(R Z675 u30 30),Z4153,(R Z675 u30 30),(R Z675 u30 30)⟩,(R u101 Z1899 101),Z2771,Z3710⟩,⟨(R u18 Z865 18),Z2148,(R u57 Z2924 57),Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3993 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1224,(R Z2404 u43 43),Z3298⟩,⟨⟨Z443,Z4085,Z443,Z443⟩,(R u37 (R u1 Z1672 1) 37),Z2630,Z3519⟩,⟨(R u7 Z707 7),(R u101 Z1937 101),Z2796,Z3762⟩,⟨Z924,(R (R u107 Z2219 107) u123 123),(R u124 (R u92 Z3096 92) 124),(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4012,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u92 (R u91 Z1372 91) 92),Z2457,Z3328⟩,⟨⟨Z493,(R Z4105 u100 100),Z493,Z493⟩,Z1756,Z2663,Z3611⟩,⟨(R u71 Z751 71),Z2025,Z2833,Z3817⟩,⟨(R Z1048 u5 5),(R u37 Z2285 37),(R u121 Z3137 121),Z3937⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4032 u90 90),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1498,(R u57 Z2499 57),Z3388⟩,⟨⟨Z609,Z4125,Z609,Z609⟩,Z1840,(R u101 Z2736 101),Z3658⟩,⟨Z782,(R Z2086 u43 43),(R Z2883 u64 64),Z3868⟩,⟨Z1126,Z2339,Z3187,(R Z3955 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3979,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1187,Z2368,(R Z3235 u64 64)⟩,⟨⟨(R u1 Z392 1),(R Z4070 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1594,(R (R Z2593 u82 82) u122 122),Z3456⟩,⟨⟨Z690,Z4158,Z690,Z690⟩,(R u37 Z1906 37),Z2780,Z3733⟩,⟨(R u18 Z873 18),Z2158,(R u57 Z2928 57),Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3998 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1244 57),(R u107 Z2414 107),(R u124 Z3307 124)⟩,⟨⟨Z452,Z4091,Z452,Z452⟩,(R u101 (R u65 Z1698 65) 101),(R Z2644 u123 123),Z3540⟩,⟨(R u7 Z716 7),Z1958,Z2800,Z3776⟩,⟨(R u91 Z958 91),Z2223,Z3105,Z3921⟩⟩,⟨⟨⟨Z290,(R Z4018 u90 90),Z290,Z290⟩,Z1447,(R Z2461 u64 64),Z3337⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R Z4110 u100 100),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,(R Z1760 u100 100),(R u124 Z2678 124),Z3616⟩,⟨Z764,Z2031,Z2843,Z3827⟩,⟨Z1054,(R u101 Z2307 101),(R u121 Z3144 121),(R Z3941 u76 76)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4052,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1536,(R u121 Z2523 121),Z3412⟩,⟨⟨(R Z625 u5 5),Z4131,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1844,(R u101 Z2745 101),Z3665⟩,⟨(R (R Z807 u76 76) u96 96),(R u121 (R u107 Z2102 107) 121),Z2887,Z3876⟩,⟨(R u7 Z1137 7),Z2343,Z3198,(R Z3960 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3966,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1149 7),Z2348,(R Z3207 u122 122)⟩,⟨⟨(R u7 Z344 7),Z4058,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1556,Z2541,Z3432⟩,⟨⟨Z632,Z4138,Z632,Z632⟩,(R u101 Z1889 101),Z2758,Z3677⟩,⟨(R u18 (R u1 Z817 1) 18),Z2135,Z2909,Z3881⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z3985 u84 84),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,Z1197,Z2373,(R Z3262 u123 123)⟩,⟨⟨Z410,(R Z4077 u96 96),Z410,Z410⟩,(R (R Z1627 u28 28) u30 30),Z2614,Z3500⟩,⟨⟨Z698,Z4167,Z698,Z698⟩,(R u37 Z1911 37),Z2788,Z3754⟩,⟨(R u18 Z879 18),(R Z2168 u122 122),(R u121 Z2942 121),Z3908⟩⟩,⟨⟨⟨Z155,Z4004,Z155,Z155⟩,(R u121 (R u91 Z1277 91) 121),(R u107 Z2427 107),Z3321⟩,⟨⟨Z459,Z4096,Z459,Z459⟩,Z1724,Z2650,Z3568⟩,⟨(R u7 Z725 7),(R u101 (R u71 Z1988 71) 101),Z2811,Z3784⟩,⟨Z976,(R u107 Z2250 107),(R u57 Z3116 57),Z3928⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4023 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1475,Z2485,Z3372⟩,⟨⟨(R Z567 u28 28),Z4118,(R Z567 u28 28),(R Z567 u28 28)⟩,(R Z1791 u43 43),(R u37 Z2706 37),Z3632⟩,⟨Z772,Z2053,Z2857,Z3832⟩,⟨(R Z1072 u69 69),(R u101 Z2317 101),(R (R Z3179 u58 58) u64 64),(R Z3947 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3970,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1163 71),Z2356,Z3228⟩,⟨⟨(R u71 Z367 71),Z4063,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1568,Z2570,Z3437⟩,⟨⟨Z652,Z4149,Z652,Z652⟩,(R u101 Z1895 101),Z2767,Z3701⟩,⟨(R u65 Z854 65),(R Z2142 u58 58),(R u57 Z2921 57),Z3886⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3989 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1202,Z2382,Z3293⟩,⟨⟨Z436,Z4082,Z436,Z436⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2619,Z3510⟩,⟨Z702,Z1931,Z2793,Z3759⟩,⟨(R u18 Z884 18),(R u107 Z2203 107),(R u57 Z3010 57),Z3913⟩⟩,⟨⟨⟨Z160,Z4008,Z160,Z160⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2444,Z3325⟩,⟨⟨Z484,Z4102,Z484,Z484⟩,Z1729,Z2657,Z3596⟩,⟨(R u71 Z740 71),Z2011,Z2821,Z3803⟩,⟨Z1025,Z2276,(R u57 Z3124 57),Z3932⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4028 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1495,(R u57 Z2490 57),Z3384⟩,⟨⟨(R Z572 u28 28),Z4122,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1831,Z2722,Z3653⟩,⟨Z777,Z2064,(R Z2880 u64 64),Z3856⟩,⟨(R Z1123 u82 82),Z2332,(R (R Z3183 u30 30) u58 58),(R Z3951 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3975,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1174 71),Z2365,(R Z3232 u64 64)⟩,⟨⟨Z386,(R (R Z4067 u96 96) u100 100),Z386,Z386⟩,(R u91 Z1590 91),(R (R Z2589 u82 82) u122 122),Z3446⟩,⟨⟨(R Z677 u30 30),Z4154,(R Z677 u30 30),(R Z677 u30 30)⟩,(R u101 Z1901 101),Z2776,Z3712⟩,⟨(R u18 Z866 18),Z2150,(R u57 Z2925 57),Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3994 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1233 u84 84) u96 96),(R Z2408 u43 43),(R u124 Z3301 124)⟩,⟨⟨Z444,Z4086,Z444,Z444⟩,(R u37 (R u1 Z1677 1) 37),Z2636,Z3521⟩,⟨(R u7 Z710 7),(R u101 Z1938 101),Z2797,Z3763⟩,⟨(R Z938 u27 27),(R (R u107 Z2220 107) u123 123),(R u124 (R u92 Z3097 92) 124),Z3918⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4013,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u92 (R u91 Z1373 91) 92),(R Z2458 u64 64),Z3331⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z4107 u100 100),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,Z1757,Z2666,Z3613⟩,⟨Z758,Z2027,Z2834,Z3820⟩,⟨Z1050,(R u37 Z2291 37),(R u121 Z3138 121),Z3938⟩⟩,⟨⟨⟨Z334,(R Z4033 u90 90),Z334,Z334⟩,Z1499,Z2511,Z3390⟩,⟨⟨Z618,Z4128,Z618,Z618⟩,Z1841,(R u101 Z2738 101),Z3660⟩,⟨Z788,(R u121 (R u107 Z2093 107) 121),(R Z2884 u64 64),Z3873⟩,⟨(R Z1127 u82 82),Z2340,Z3188,(R Z3956 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z3980 u84 84),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,Z1189,Z2369,(R Z3236 u64 64)⟩,⟨⟨(R u1 Z396 1),(R Z4072 u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1595,Z2594,Z3458⟩,⟨⟨Z693,Z4160,Z693,Z693⟩,(R u37 Z1907 37),Z2781,Z3745⟩,⟨(R u18 Z875 18),Z2161,(R (R u57 Z2929 57) u58 58),Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3999 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1245 57),(R u107 Z2415 107),(R Z3314 u96 96)⟩,⟨⟨Z453,Z4092,Z453,Z453⟩,(R u101 (R u65 Z1703 65) 101),(R Z2645 u123 123),Z3545⟩,⟨(R u7 Z719 7),(R u37 (R u7 Z1962 7) 37),Z2802,Z3778⟩,⟨(R u91 Z961 91),Z2234,(R u57 Z3106 57),Z3922⟩⟩,⟨⟨⟨Z293,(R (R Z4019 u90 90) u96 96),Z293,Z293⟩,(R Z1469 u30 30),Z2464,Z3339⟩,⟨⟨Z553,(R Z4112 u100 100),Z553,Z553⟩,(R Z1761 u100 100),(R u124 Z2684 124),Z3617⟩,⟨Z765,Z2033,Z2847,Z3828⟩,⟨Z1056,(R u101 Z2310 101),(R u121 Z3149 121),(R (R Z3942 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4053 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1546,(R u121 Z2525 121),Z3424⟩,⟨⟨Z626,Z4133,Z626,Z626⟩,(R u37 Z1875 37),(R u101 Z2746 101),Z3666⟩,⟨(R (R Z809 u76 76) u96 96),(R u121 (R u107 Z2106 107) 121),Z2888,Z3877⟩,⟨(R u7 Z1139 7),Z2344,Z3199,Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3967,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1151,Z2349,(R Z3209 u122 122)⟩,⟨⟨(R u71 Z362 71),Z4059,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1557,(R u18 Z2560 18),Z3433⟩,⟨⟨Z635,Z4139,Z635,Z635⟩,(R u101 Z1890 101),Z2762,Z3689⟩,⟨(R u1 Z830 1),(R Z2138 u58 58),Z2911,Z3882⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z3986 u84 84),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,Z1199,Z2374,(R Z3263 u123 123)⟩,⟨⟨(R u65 Z415 65),(R Z4078 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2615,Z3501⟩,⟨Z699,(R u37 Z1912 37),Z2790,Z3756⟩,⟨(R u18 Z880 18),(R Z2169 u122 122),(R u121 Z2943 121),(R Z3909 u96 96)⟩⟩,⟨⟨⟨Z156,(R Z4005 u100 100),Z156,Z156⟩,(R u121 Z1279 121),Z2432,Z3322⟩,⟨⟨Z460,Z4099,Z460,Z460⟩,Z1726,Z2651,Z3569⟩,⟨(R u71 Z733 71),(R u101 (R u71 Z1997 71) 101),Z2813,Z3786⟩,⟨(R u18 Z982 18),(R u124 (R u107 Z2252 107) 124),(R u57 Z3117 57),Z3929⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4024 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1487,Z2486,Z3373⟩,⟨⟨(R Z569 u28 28),Z4119,(R Z569 u28 28),(R Z569 u28 28)⟩,(R Z1814 u100 100),(R u37 Z2710 37),Z3641⟩,⟨Z774,Z2057,Z2859,Z3833⟩,⟨(R Z1075 u69 69),Z2325,(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R Z3948 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3971,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1167 71),Z2358,Z3229⟩,⟨⟨(R u71 Z368 71),Z4064,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1569,Z2573,Z3439⟩,⟨⟨Z659,Z4151,Z659,Z659⟩,(R u101 Z1896 101),Z2768,Z3706⟩,⟨(R u65 Z856 65),(R Z2143 u58 58),(R u57 Z2922 57),(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z3990 u84 84),(R Z87 u82 82),(R Z87 u82 82)⟩,Z1205,Z2385,(R u124 Z3295 124)⟩,⟨⟨Z440,Z4083,Z440,Z440⟩,Z1659,Z2623,Z3512⟩,⟨Z703,(R u101 Z1932 101),Z2794,Z3760⟩,⟨(R u18 Z887 18),(R u107 Z2207 107),(R (R (R Z3024 u27 27) u43 43) u60 60),Z3914⟩⟩,⟨⟨⟨Z161,Z4010,Z161,Z161⟩,(R u92 (R u91 Z1369 91) 92),Z2450,Z3326⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4103 u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,Z1735,Z2659,Z3609⟩,⟨(R u71 Z745 71),Z2022,Z2824,Z3811⟩,⟨(R Z1044 u5 5),(R u37 Z2278 37),(R u121 Z3132 121),Z3935⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4029 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1496,(R u57 Z2493 57),Z3385⟩,⟨⟨Z599,Z4123,Z599,Z599⟩,Z1836,(R u101 Z2729 101),Z3654⟩,⟨Z778,(R u57 Z2070 57),(R Z2881 u64 64),Z3861⟩,⟨(R Z1124 u82 82),Z2335,(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z3953 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3976,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1175 71),Z2366,(R Z3233 u64 64)⟩,⟨⟨Z387,(R Z4068 u96 96),Z387,Z387⟩,(R u91 Z1591 91),(R (R Z2591 u82 82) u122 122),Z3449⟩,⟨⟨(R Z678 u30 30),Z4156,(R Z678 u30 30),(R Z678 u30 30)⟩,(R u101 (R Z1904 u69 69) 101),Z2777,Z3713⟩,⟨(R u18 Z868 18),Z2152,(R u57 Z2926 57),(R Z3899 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3995 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1235,(R u107 Z2409 107),(R u124 Z3302 124)⟩,⟨⟨Z446,Z4089,Z446,Z446⟩,(R u37 (R u1 Z1678 1) 37),(R Z2641 u123 123),Z3524⟩,⟨(R u7 Z713 7),(R u101 Z1939 101),Z2798,Z3764⟩,⟨(R Z943 u27 27),(R (R u107 Z2221 107) u123 123),(R u124 (R u92 Z3098 92) 124),Z3919⟩⟩,⟨⟨⟨Z287,Z4015,Z287,Z287⟩,(R u92 (R u91 Z1375 91) 92),(R Z2459 u64 64),Z3333⟩,⟨⟨(R u91 Z531 91),(R Z4108 u100 100),(R u91 Z531 91),(R u91 Z531 91)⟩,Z1758,Z2674,Z3614⟩,⟨Z759,Z2028,Z2837,Z3823⟩,⟨Z1051,Z2299,(R u121 Z3142 121),(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z4050 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1534,(R u121 Z2516 121),Z3401⟩,⟨⟨(R Z620 u5 5),Z4129,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1842,(R u101 Z2740 101),Z3661⟩,⟨Z799,(R u121 Z2096 121),(R Z2885 u64 64),Z3874⟩,⟨(R Z1128 u82 82),Z2341,Z3193,(R Z3958 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z3981 u84 84) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1191,Z2370,(R Z3258 u123 123)⟩,⟨⟨(R u1 Z398 1),(R Z4073 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u91 Z1597 91),Z2607,Z3469⟩,⟨⟨Z694,Z4161,Z694,Z694⟩,(R u37 Z1908 37),Z2783,Z3746⟩,⟨(R u18 Z876 18),(R Z2164 u122 122),(R u121 Z2939 121),(R Z3903 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4001,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1253 57),Z2418,Z3317⟩,⟨⟨Z454,Z4093,Z454,Z454⟩,(R u101 (R u65 Z1704 65) 101),(R Z2646 u123 123),Z3563⟩,⟨(R u7 Z720 7),(R u37 (R u7 Z1971 7) 37),Z2806,Z3780⟩,⟨(R Z966 u84 84),Z2236,(R u57 Z3110 57),Z3925⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4020 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1470 u30 30),Z2482,Z3341⟩,⟨⟨Z557,(R Z4113 u100 100),Z557,Z557⟩,(R Z1762 u100 100),(R (R Z2696 u84 84) u100 100),Z3618⟩,⟨Z768,Z2034,Z2850,Z3829⟩,⟨Z1058,(R u101 Z2311 101),(R u121 Z3150 121),(R Z3944 u76 76)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4054,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1547 u90 90) u96 96),(R u121 Z2529 121),Z3425⟩,⟨⟨Z628,Z4134,Z628,Z628⟩,(R u37 Z1876 37),Z2748,Z3668⟩,⟨(R (R Z810 u76 76) u96 96),(R u121 Z2109 121),Z2897,Z3878⟩,⟨(R u7 Z1143 7),Z2345,Z3204,(R Z3962 u90 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
