import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s830123 : Store4 := (node (node (node (node (node (lf 286725) (lf 12550856883) (lf 3227913) (lf 286725)) (node (lf 46730922074117) (lf 175926021685280) (lf 3277139) (lf 46730922074117)) (node (lf 12550643867) (lf 118761551708308) (lf 1884262) (lf 12550643867)) (node (lf 30239724216359) (lf 135255434215590) (lf 30239724216359) (lf 30239724216359))) (node (node (lf 1122313) (lf 11437512784544503578662) (lf 3244315) (lf 1122313)) (node (lf 117108257235077) (lf 179227241136199) (lf 3440993) (lf 117108257235077)) (node (lf 10805829783) (lf 119311441764553) (lf 10805829783) (lf 10805829783)) (node (lf 10920940892388331929636) (lf 974931) (lf 10920940892388331929636) (lf 10920940892388331929636))) (node (node (lf 1155085) (lf 101716973658265) (lf 3424565) (lf 1155085)) (node (lf 100615985504407) (lf 972888033719779464) (lf 3211631) (lf 100615985504407)) (node (lf 88521357631641) (lf 778327) (lf 88521357631641) (lf 88521357631641)) (node (lf 3288637453) (lf 2023543) (lf 3288637453) (lf 3288637453))) (node (node (lf 10805715081) (lf 4228341791) (lf 3506497) (lf 10805715081)) (node (lf 119307280490633) (lf 5839151123) (lf 3473791) (lf 119307280490633)) (node (lf 2751766563) (lf 6913024035) (lf 2751766563) (lf 2751766563)) (node (lf 401449) (lf 1720442135784439870) (lf 401449) (lf 401449)))) (node (node (node (lf 1335443) (lf 1482805) (lf 3260687) (lf 1335443)) (node (lf 46732801187861) (lf 1613893) (lf 3490133) (lf 46732801187861)) (node (lf 85835946946058649289785356) (lf 1761367) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 10847144907794660253730) (lf 1108012517094375590) (lf 10847144907794660253730) (lf 10847144907794660253730))) (node (node (lf 40133852274697) (lf 105015777091751) (lf 3522847) (lf 40133852274697)) (node (lf 117110136283269) (lf 15436792007) (lf 3539297) (lf 117110136283269)) (node (lf 12819095703) (lf 119311374647496) (lf 12819095703) (lf 12819095703)) (node (lf 10920940892388331913224) (lf 1007667) (lf 10920940892388331913224) (lf 10920940892388331913224))) (node (node (lf 9664831620) (lf 94905178124558541550665754) (lf 3359031) (lf 9664831620)) (node (lf 963857191877664914) (lf 5436448837) (lf 3359091) (lf 963857191877664914)) (node (lf 1335331) (lf 6376104017) (lf 1335331) (lf 1335331)) (node (lf 1351112876781502476) (lf 7986798679) (lf 1351112876781502476) (lf 1351112876781502476))) (node (node (lf 10134659219) (lf 516143) (lf 3342663) (lf 10134659219)) (node (lf 7969714099905612644488) (lf 14295916691) (lf 102265050841116) (lf 7969714099905612644488)) (node (lf 29139809902597) (lf 195720049868836) (lf 29139809902597) (lf 29139809902597)) (node (lf 1466419) (lf 3187075) (lf 1466419) (lf 1466419)))) (node (node (node (lf 4630814725) (lf 1387141674136010772) (lf 3227927) (lf 4630814725)) (node (lf 99516071190675) (lf 5704884293) (lf 3424599) (lf 99516071190675)) (node (lf 87971467575436) (lf 12618104422856248573974) (lf 87971467575436) (lf 87971467575436)) (node (lf 127005875314855) (lf 7047028777) (lf 127005875314855) (lf 127005875314855))) (node (node (lf 9740205152083120300036) (lf 9076653869361651925158) (lf 3408169) (lf 9740205152083120300036)) (node (lf 30238650343447) (lf 44535120453641) (lf 3457381) (lf 30238650343447)) (node (lf 270367) (lf 1826971) (lf 270367) (lf 270367)) (node (lf 101166412513416) (lf 13651140118577370775602) (lf 101166412513416) (lf 101166412513416))) (node (node (lf 1433745) (lf 102816283967642) (lf 3506487) (lf 1433745)) (node (lf 1261025489527668744) (lf 5167947789) (lf 3449251) (lf 1261025489527668744)) (node (lf 2886000675) (lf 193520355475488) (lf 2886000675) (lf 2886000675)) (node (lf 7449485359) (lf 16577781943) (lf 7449485359) (lf 7449485359))) (node (node (lf 1220629) (lf 4228341791) (lf 3490121) (lf 1220629)) (node (lf 7969822190145161560200) (lf 51132995624981) (lf 117659824472116) (lf 7969822190145161560200)) (node (lf 434213) (lf 1892455) (lf 434213) (lf 434213)) (node (lf 3557187603) (lf 3260675) (lf 3557187603) (lf 3557187603)))) (node (node (node (lf 13221601413) (lf 99517749035156) (lf 3424537) (lf 13221601413)) (node (lf 86321931657349) (lf 1630279) (lf 3178845) (lf 86321931657349)) (node (lf 2214846491) (lf 9076798002144061571222) (lf 2214846491) (lf 2214846491)) (node (lf 1035923583082487970) (lf 7449927727) (lf 1035923583082487970) (lf 1035923583082487970))) (node (node (lf 110511187435657) (lf 9076653868811560468630) (lf 3391789) (lf 110511187435657)) (node (lf 10256632915856673923090) (lf 12101532530700077023240) (lf 3424615) (lf 10256632915856673923090)) (node (lf 270365) (lf 6241820701) (lf 270365) (lf 270365)) (node (lf 7181131819) (lf 1859795) (lf 7181131819) (lf 7181131819))) (node (node (lf 5435957261) (lf 499765) (lf 3350935) (lf 5435957261)) (node (lf 119307817394327) (lf 1513254010118275088) (lf 3359103) (lf 119307817394327)) (node (lf 11476983971) (lf 843875) (lf 11476983971) (lf 11476983971)) (node (lf 12819226795) (lf 8255299679) (lf 12819226795) (lf 12819226795))) (node (node (lf 46732801122323) (lf 105015575691422) (lf 3293515) (lf 46732801122323)) (node (lf 1270031589472165906) (lf 1531274456545771540) (lf 1523770) (lf 1270031589472165906)) (node (lf 99517145063557) (lf 108203214782563847118798886) (lf 99517145063557) (lf 99517145063557)) (node (lf 12282405043) (lf 3482023) (lf 12282405043) (lf 12282405043))))) (node (node (node (node (lf 141839281831940) (lf 12282388643) (lf 3162383) (lf 141839281831940)) (node (lf 46732801155093) (lf 1441185969645944864) (lf 3375445) (lf 46732801155093)) (node (lf 12550627475) (lf 972894631594852500) (lf 12550627475) (lf 12550627475)) (node (lf 56628540153895) (lf 127008761233574) (lf 56628540153895) (lf 56628540153895))) (node (node (lf 40133852209157) (lf 11437512784544503578646) (lf 3277083) (lf 40133852209157)) (node (lf 117110136316053) (lf 127008023060679) (lf 3473761) (lf 117110136316053)) (node (lf 12819112095) (lf 119311441764505) (lf 12819112095) (lf 12819112095)) (node (lf 89464347790445215167578120) (lf 974899) (lf 89464347790445215167578120) (lf 89464347790445215167578120))) (node (node (lf 1140957189) (lf 101717040857256) (lf 3473717) (lf 1140957189)) (node (lf 118209782161559) (lf 118760746303624) (lf 3285391) (lf 118209782161559)) (node (lf 88521223381137) (lf 6376054815) (lf 88521223381137) (lf 88521223381137)) (node (lf 1351112876781551652) (lf 974951) (lf 1351112876781551652) (lf 1351112876781551652))) (node (node (lf 87970662154376) (lf 516155) (lf 3522881) (lf 87970662154376)) (node (lf 119309428007061) (lf 1522263958689046546) (lf 3506559) (lf 119309428007061)) (node (lf 3557072931) (lf 15504007331) (lf 3557072931) (lf 3557072931)) (node (lf 3288670225) (lf 1720442135247568958) (lf 3288670225) (lf 3288670225)))) (node (node (node (lf 10872832132) (lf 1387141674136125476) (lf 3326223) (lf 10872832132)) (node (lf 46732801122309) (lf 5167980613) (lf 3539285) (lf 46732801122309)) (node (lf 85837127663781805736280084) (lf 12618104422856248672326) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 100616656707747) (lf 7047274569) (lf 100616656707747) (lf 100616656707747))) (node (node (lf 40134926016521) (lf 105015777091735) (lf 3211559) (lf 40134926016521)) (node (lf 7822230220957683957892) (lf 1646665) (lf 3375461) (lf 7822230220957683957892)) (node (lf 14966841503) (lf 119311374647448) (lf 14966841503) (lf 14966841503)) (node (lf 828755251310133384) (lf 811091) (lf 828755251310133384) (lf 828755251310133384))) (node (node (lf 385055) (lf 94905178124558541550600218) (lf 3408183) (lf 385055)) (node (lf 1253401) (lf 6241787981) (lf 3391859) (lf 1253401)) (node (lf 2617548835) (lf 6376103969) (lf 2617548835) (lf 2617548835)) (node (lf 3288719403) (lf 7986798647) (lf 3288719403) (lf 3288719403))) (node (node (lf 10403094675) (lf 516127) (lf 3408201) (lf 10403094675)) (node (lf 7969822190145161576596) (lf 1761491) (lf 1277980) (lf 7969822190145161576596)) (node (lf 3557105701) (lf 1603338648525766692) (lf 3557105701) (lf 3557105701)) (node (lf 3691421747) (lf 3195139) (lf 3691421747) (lf 3691421747)))) (node (node (node (lf 11074084997) (lf 101167217918116) (lf 3277079) (lf 11074084997)) (node (lf 117108257235091) (lf 5704818693) (lf 3473751) (lf 117108257235091)) (node (lf 86321998758028) (lf 119311441649815) (lf 86321998758028) (lf 86321998758028)) (node (lf 100617059360931) (lf 7449960491) (lf 100617059360931) (lf 100617059360931))) (node (node (lf 92919001325701) (lf 9076653869361651925142) (lf 3424553) (lf 92919001325701)) (node (lf 47832447000599) (lf 44535120437257) (lf 3506533) (lf 47832447000599)) (node (lf 2214830105) (lf 1728667) (lf 2214830105) (lf 2214830105)) (node (lf 101166412497032) (lf 2023651) (lf 101166412497032) (lf 101166412497032))) (node (node (lf 11678236816) (lf 4094124085) (lf 3522871) (lf 11678236816)) (node (lf 84122774184073) (lf 5436448841) (lf 3187075) (lf 84122774184073)) (node (lf 11208532131) (lf 193520355377184) (lf 11208532131) (lf 11208532131)) (node (lf 7449468971) (lf 16577650871) (lf 7449468971) (lf 7449468971))) (node (node (lf 29138736029715) (lf 105015911309487) (lf 3162443) (lf 29138736029715)) (node (lf 1269787) (lf 46734814781461) (lf 1474612) (lf 1269787)) (node (lf 303109) (lf 61029942616103) (lf 303109) (lf 303109)) (node (lf 3959873587) (lf 3326211) (lf 3959873587) (lf 3959873587)))) (node (node (node (lf 11074183301) (lf 101167217803412) (lf 3490073) (lf 11074183301)) (node (lf 99516339658901) (lf 56630687899719) (lf 3318163) (lf 99516339658901)) (node (lf 2080595991) (lf 9076770979996205891734) (lf 2080595991) (lf 2080595991)) (node (lf 1384489) (lf 1648378493627318318) (lf 1384489) (lf 1384489))) (node (node (lf 110512261177481) (lf 101717107974313) (lf 3440941) (lf 110512261177481)) (node (lf 10256777031044749778962) (lf 12101532530700077006856) (lf 3457383) (lf 10256777031044749778962)) (node (lf 2214797329) (lf 6241755165) (lf 2214797329) (lf 2214797329)) (node (lf 102816082649251) (lf 1859763) (lf 102816082649251) (lf 102816082649251))) (node (node (lf 5435957257) (lf 4094074909) (lf 3375425) (lf 5435957257)) (node (lf 101715094462601) (lf 1728595) (lf 3383707) (lf 101715094462601)) (node (lf 15235113123) (lf 876643) (lf 15235113123) (lf 15235113123)) (node (lf 12819226791) (lf 7986733119) (lf 12819226791) (lf 12819226791))) (node (node (lf 29139004497941) (lf 4228259873) (lf 3342667) (lf 29139004497941)) (node (lf 1270046982769172498) (lf 1531270608053633044) (lf 1638472) (lf 1270046982769172498)) (node (lf 92370051022980) (lf 108203214755541699262988326) (lf 92370051022980) (lf 92370051022980)) (node (lf 12550840499) (lf 3514795) (lf 12550840499) (lf 12550840499))))) (node (node (node (node (lf 1204357) (lf 12282388627) (lf 3211535) (lf 1204357)) (node (lf 29139004465157) (lf 175926021586976) (lf 3391829) (lf 29139004465157)) (node (lf 1286173) (lf 117112082825364) (lf 1286173) (lf 1286173)) (node (lf 56628540137507) (lf 1108012517094375590) (lf 56628540137507) (lf 56628540137507))) (node (node (lf 40134925950981) (lf 11437512784544503480342) (lf 3391773) (lf 40134925950981)) (node (lf 99516339626117) (lf 14362935495) (lf 3490145) (lf 99516339626117)) (node (lf 10671579287) (lf 119311441666201) (lf 10671579287) (lf 10671579287)) (node (lf 10920940888539839889416) (lf 1007715) (lf 10920940888539839889416) (lf 10920940888539839889416))) (node (node (lf 1946296333) (lf 101717040758936) (lf 3506485) (lf 1946296333)) (node (lf 118209782145171) (lf 118760746287240) (lf 3342703) (lf 118209782145171)) (node (lf 88521290514576) (lf 778271) (lf 88521290514576) (lf 88521290514576)) (node (lf 1351112876781551628) (lf 974935) (lf 1351112876781551628) (lf 1351112876781551628))) (node (node (lf 3422724115) (lf 4228309023) (lf 3547567) (lf 3422724115)) (node (lf 119309428072601) (lf 14430150867) (lf 3539327) (lf 119309428072601)) (node (lf 3557105701) (lf 15436898466) (lf 3557105701) (lf 3557105701)) (node (lf 401425) (lf 1720439936224313406) (lf 401425) (lf 401425)))) (node (node (node (lf 1089541) (lf 1387141674136125460) (lf 3277077) (lf 1089541)) (node (lf 83417800140907063963435012) (lf 5704851525) (lf 3359063) (lf 83417800140907063963435012)) (node (lf 85837127663781805736230924) (lf 12618104422856248672278) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127004935774371) (lf 7047274537) (lf 127004935774371) (lf 127004935774371))) (node (node (lf 40134926082057) (lf 135801968320663) (lf 3309863) (lf 40134926082057)) (node (lf 1237015) (lf 44535120453701) (lf 3391845) (lf 1237015)) (node (lf 1318945) (lf 119311374549144) (lf 1318945) (lf 1318945)) (node (lf 101166412513444) (lf 811059) (lf 101166412513444) (lf 101166412513444))) (node (node (lf 148437157003280) (lf 104466155454634) (lf 3424567) (lf 148437157003280)) (node (lf 1261025489527685140) (lf 5436448781) (lf 3424627) (lf 1261025489527685140)) (node (lf 2885984291) (lf 6376005665) (lf 2885984291) (lf 2885984291)) (node (lf 3288719399) (lf 7986667575) (lf 3288719399) (lf 3288719399))) (node (node (lf 10403111059) (lf 34638576148511) (lf 3424585) (lf 10403111059)) (node (lf 7969822186296669536392) (lf 14430134419) (lf 1376296) (lf 7969822186296669536392)) (node (lf 2751766533) (lf 195719646969892) (lf 2751766533) (lf 2751766533)) (node (lf 3959857203) (lf 3227907) (lf 3959857203) (lf 3959857203)))) (node (node (node (lf 13221568645) (lf 101167217918100) (lf 3326231) (lf 13221568645)) (node (lf 99516339626131) (lf 13423386756) (lf 3490135) (lf 99516339626131)) (node (lf 87971467526284) (lf 9076798002144061571270) (lf 87971467526284) (lf 87971467526284)) (node (lf 127005875298467) (lf 7449960551) (lf 127005875298467) (lf 127005875298467))) (node (node (lf 110511187370117) (lf 9076626847213796245654) (lf 3457321) (lf 110511187370117)) (node (lf 47832446984211) (lf 12101532530700077023300) (lf 3539301) (lf 47832446984211)) (node (lf 2214830097) (lf 14899888282) (lf 2214830097) (lf 2214830097)) (node (lf 1400875) (lf 2023635) (lf 1400875) (lf 1400875))) (node (node (lf 1187857) (lf 499771) (lf 3359035) (lf 1187857)) (node (lf 101715094462613) (lf 5436448785) (lf 3219847) (lf 101715094462613)) (node (lf 11476967587) (lf 193520221159456) (lf 11476967587) (lf 11476967587)) (node (lf 7449468967) (lf 1007723) (lf 7449468967) (lf 7449468967))) (node (node (lf 46730922074131) (lf 105015911309471) (lf 3195211) (lf 46730922074131)) (node (lf 17044376608787) (lf 51132995510293) (lf 102266795671606) (lf 17044376608787)) (node (lf 3557072901) (lf 61029808136231) (lf 3557072901) (lf 3557072901)) (node (lf 3691405347) (lf 3350935) (lf 3691405347) (lf 3691405347)))) (node (node (node (lf 13221666949) (lf 1499191) (lf 3522841) (lf 13221666949)) (node (lf 117108525703317) (lf 179226167279687) (lf 3375457) (lf 117108525703317)) (node (lf 6375858207) (lf 9076798002144061472918) (lf 6375858207) (lf 6375858207)) (node (lf 26940786647049) (lf 1007735) (lf 26940786647049) (lf 26940786647049))) (node (node (lf 110512261243017) (lf 101717107974297) (lf 3375413) (lf 110512261243017)) (node (lf 10256777044239291965458) (lf 118760746303684) (lf 3506535) (lf 10256777044239291965458)) (node (lf 270361) (lf 1567303803253391388) (lf 270361) (lf 270361)) (node (lf 11678343330) (lf 1728691) (lf 11678343330) (lf 11678343330))) (node (node (lf 5436219409) (lf 499741) (lf 3408193) (lf 5436219409)) (node (lf 119307280507017) (lf 5839167571) (lf 3408255) (lf 119307280507017)) (node (lf 1351717) (lf 811043) (lf 1351717) (lf 1351717)) (node (lf 401455) (lf 1720442135784570974) (lf 401455) (lf 401455))) (node (node (lf 46731190542357) (lf 1441185969645944864) (lf 3178833) (lf 46731190542357)) (node (lf 102815008792731) (lf 1531274456545656852) (lf 1736788) (lf 102815008792731)) (node (lf 1368103) (lf 108203214782563297027211302) (lf 1368103) (lf 1368103)) (node (lf 12148170915) (lf 3547567) (lf 12148170915) (lf 12148170915))))) (node (node (node (node (lf 1335429) (lf 12550824083) (lf 3244303) (lf 1335429)) (node (lf 46731190509573) (lf 175925887369248) (lf 3424597) (lf 46731190509573)) (node (lf 51129237069845) (lf 118761551593620) (lf 51129237069845) (lf 51129237069845)) (node (lf 10846928735012546469922) (lf 135255433986214) (lf 10846928735012546469922) (lf 10846928735012546469922))) (node (node (lf 22541666230281) (lf 101717107957911) (lf 3522845) (lf 22541666230281)) (node (lf 117110136348821) (lf 15436677319) (lf 3514795) (lf 117110136348821)) (node (lf 12819095707) (lf 119311307448473) (lf 12819095707) (lf 12819095707)) (node (lf 10920940892388331929608) (lf 1007699) (lf 10920940892388331929608) (lf 10920940892388331929608))) (node (node (lf 86321394720901) (lf 94905178124558541550665770) (lf 3522869) (lf 86321394720901)) (node (lf 819742003801809042) (lf 22146793548) (lf 3482023) (lf 819742003801809042)) (node (lf 88521290481808) (lf 14967029918) (lf 88521290481808) (lf 88521290481808)) (node (lf 1351112876378849292) (lf 974903) (lf 1351112876378849292) (lf 1351112876378849292))) (node (node (lf 1812127763) (lf 516151) (lf 3211591) (lf 1812127763)) (node (lf 6789122479188201341064) (lf 1745107) (lf 1245208) (lf 6789122479188201341064)) (node (lf 335909) (lf 195720049868868) (lf 335909) (lf 335909)) (node (lf 3288670225) (lf 3162371) (lf 3288670225) (lf 3288670225)))) (node (node (node (lf 2483101701) (lf 11363464594523139899412) (lf 3211543) (lf 2483101701)) (node (lf 86321931657363) (lf 4899512325) (lf 3408215) (lf 86321931657363)) (node (lf 87971467575444) (lf 12618104419007622332438) (lf 87971467575444) (lf 87971467575444)) (node (lf 100617059377319) (lf 57731273269289) (lf 100617059377319) (lf 100617059377319))) (node (node (lf 9740061028098951421956) (lf 7010591510958326464662) (lf 3326247) (lf 9740061028098951421956)) (node (lf 30238247673875) (lf 57729796874311) (lf 3424613) (lf 30238247673875)) (node (lf 2214846489) (lf 119311240331416) (lf 2214846489) (lf 2214846489)) (node (lf 92919873962120) (lf 679987) (lf 92919873962120) (lf 92919873962120))) (node (node (lf 1302673) (lf 104466155454618) (lf 3473719) (lf 1302673)) (node (lf 1261025489527685128) (lf 6241755205) (lf 3252619) (lf 1261025489527685128)) (node (lf 6644080675) (lf 193520355475536) (lf 6644080675) (lf 6644080675)) (node (lf 4228259887) (lf 16577781975) (lf 4228259887) (lf 4228259887))) (node (node (lf 7748434236364146507923) (lf 4228341815) (lf 3457353) (lf 7748434236364146507923)) (node (lf 7969822190145161576584) (lf 1744981) (lf 102266661453876) (lf 7969822190145161576584)) (node (lf 3557072901) (lf 195720049623076) (lf 3557072901) (lf 3557072901)) (node (lf 3557187619) (lf 3252619) (lf 3557187619) (lf 3557187619)))) (node (node (node (lf 11074117765) (lf 828761849185206420) (lf 3408153) (lf 11074117765)) (node (lf 117110136283283) (lf 14228693124) (lf 3539287) (lf 117110136283283)) (node (lf 1302559) (lf 8191327264458147414166) (lf 1302559) (lf 1302559)) (node (lf 127005875364007) (lf 7449960495) (lf 127005875364007) (lf 127005875364007))) (node (node (lf 92919001391241) (lf 9076653869361651826838) (lf 3522857) (lf 92919001391241)) (node (lf 47832447049751) (lf 12101532526851584983048) (lf 3359079) (lf 47832447049751)) (node (lf 2214830097) (lf 6241820749) (lf 2214830097) (lf 2214830097)) (node (lf 3959775267) (lf 2023603) (lf 3959775267) (lf 3959775267))) (node (node (lf 1140957193) (lf 4094124061) (lf 3522875) (lf 1140957193)) (node (lf 119307280507029) (lf 5436416017) (lf 3416479) (lf 119307280507029)) (node (lf 15235063971) (lf 1859683) (lf 15235063971) (lf 15235063971)) (node (lf 11745452199) (lf 1007675) (lf 11745452199) (lf 11745452199))) (node (node (lf 29139004465171) (lf 105015844126878) (lf 3244363) (lf 29139004465171)) (node (lf 32437673631771) (lf 1531274456545771588) (lf 1490998) (lf 32437673631771)) (node (lf 99517145063587) (lf 108203214782563847118798918) (lf 99517145063587) (lf 99517145063587)) (node (lf 3691405331) (lf 3449251) (lf 3691405331) (lf 3691405331)))) (node (node (node (lf 13221798021) (lf 11437260579116744491030) (lf 3195163) (lf 13221798021)) (node (lf 99516071190661) (lf 179227241021511) (lf 3408225) (lf 99516071190661)) (node (lf 86441664369572614550798358) (lf 9076798001593970114710) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 10920688686960707141640) (lf 974947) (lf 10920688686960707141640) (lf 10920688686960707141640))) (node (node (lf 900812294115631236) (lf 101717107875993) (lf 3391797) (lf 900812294115631236)) (node (lf 100615582834835) (lf 110514207752328) (lf 3539303) (lf 100615582834835)) (node (lf 270353) (lf 1826911) (lf 270353) (lf 270353)) (node (lf 4094042149) (lf 135255098540210) (lf 4094042149) (lf 4094042149))) (node (node (lf 10805715085) (lf 1564735) (lf 3440961) (lf 10805715085)) (node (lf 119309428007063) (lf 5704933395) (lf 3441023) (lf 119309428007063)) (node (lf 29139809902627) (lf 7181492323) (lf 29139809902627) (lf 29139809902627)) (node (lf 3288719401) (lf 1720442135784570942) (lf 3288719401) (lf 3288719401))) (node (node (lf 29138736029701) (lf 175926021685296) (lf 3211601) (lf 29138736029701)) (node (lf 102814874558611) (lf 118761551708356) (lf 1753174) (lf 102814874558611)) (node (lf 30239321546787) (lf 135255434215622) (lf 30239321546787) (lf 30239321546787)) (node (lf 12148170899) (lf 3178761) (lf 12148170899) (lf 12148170899))))))
set_option maxRecDepth 524288 in
private def p830123 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17e618683a70a3514c629882848bef14f410645f58a120be22f9c08b0a1d12f609e828486ef0ddc25e84b908e2137c18583a70bbd17c616e82f90616142424745138aee144c142427d88be09f2251c4070945163e2c7828684cb09942f7c131050102ae07780ed028602aa2f5c1d70bd517b610380ff049d177620e85dd08b117ae0ac81bc8bd307ac13382228b4f0e842d345e785fe0c0400e82948bcb07e411e82348a5b0f4c061852c8bc7080c102800a8bc307d40fb83ea8bbf0f141a083dc8bbb11c422845db83fe07f400545d980e20bea2d4c049022909861ad85a88233098408c82808baf07540e881a082330464124426d83e602c4136435d88ee0d741f745d581e6043a2e9c1df04d209fa2e8c3d106c606541c045cf872e0f7a097c12f0162033a2b0c3cf0ac109b613682228b9b01d422045cb867e0f822e4c3ef0b59171e0ae81a084af095c2e2c1390501069e0d0800f034d170e13184c2848b086410d81f90489170616582c905f90b3e17c82cf05f509c61eb834504e116fe1d884de8b7b020c2d8c2530b6116ee05680cc84e309c41f045b9878a13fa2dbc02101a107160da81c48b6b14f410545b18a86098c2d845b384c6150c129813d0b6314f414045af82ca15322d6c26904d60fc22d5c3d704c6146a2d4c16706d1169e03e833905f116960ed81988b270f5c28d4573871a15ca2bcc3dd0a420c2a2afc28d06d5155e1f9833708f5108609f815f02d21082169c2d705a6135a28dc3c50aad141e1ac837a802f005c08a44d7868a14d226ac027027603420f1c1e309a701140e444d185be0be2267c0170015025605280950015133622e843f0a31132e1dc8314898f057428344c383c215e2150c51b054112ee12e825509d1129e0b381a889370f1c1104495862e0c641e782a680c700e4031448183de07c41f7447988f2093a182c3bd06090ece0f58222870f07ac110438387060ecc1c344798206002a22cc3cd0b250fce22c83f2885f116421742c789360b1a001c4c300051046267841088cb13542af43eb89aa0faa026c4d30099047e232811e886f119421b43b189a20ec2236c4d108d9100e26b840288e3129c24a446f894e11c2214c4c70975101e263846e876313341d8440389960ec2171c48105c50b1e23c82c6823f10a408f404d880601321f8c4070099000e1f8800287e70fcc0014343879a0d0a297c52f0a7515c61e785708aab08042aa456783e6159a2c9c2dd01660c3226dc4130813102402643eb87d6000a22bc46508ad115626d84548993031411944c189b61322210c0790a1d0fb607c800307da108223ac2c7073611d426a84c0869f164c10642f385e60bda18ec17d03610ab61a782ad06150c5e18b83b50639168e1e782a30639102626184088b430a8c18a42f387560bcc1b5459f815a0c6201dc03b03610f9e26983e700051006267840086370bac18d459d841a147417c459b860a0c1c172832c88f711ec16345998a260a022a1c1ed04a608321b0c2350466076c2a1435f86be0d842204597874e0be22cac0b1015e143a2c2c28d0b09164e1d782f8883b02cc1e682228833134420c43fd87fa1072202c405009916460538214886b0c1414482b687f30fe421a458f8a2206a2219c4d1086516360d482850a231444219458b818a08d22c4c2570b1111de23b82c68b1304cc140458786de12b4218458586b20d9a2c1c13d0199160604483390aff0a3417e457d805a03422bdc08305f515e612a827e8837129c20d45778796060c110452987520e8c29441a583060e3c0d2448d89b6123226cc2e7060911ce26c84db08790fa61f48473058d15d60f68253041515ce1ac83688ae30a8c2a4856f87720e121f2c2dd06190f8e1f2839d07c515b61eb82468ad70e8c1d483e08ad305ac279448789a2121a2b3c3c704de088a2b2c2db0631158e1d5836c8ac30a8c18f455f88ea0b1a2aec09d0ab70b9418045598402105607e8275049d0fd620a82c707ea11ea2abc34107c1153e12782510246153a2aac18f04e608ba2a9c3b9060115460d881530365153e0ec805289630dac25883f908860842212c4d708491536143854b8a7a08422a4c2a3079e0c6a297c52f0a71151e0c58203046908de1db82368a8b062c101822e8a87048c029442787fa109a256c4d7095915060bb82128a7f0a5c160452f85ba0bea20fc40f09aa107a21cc4d70871121629784848a7b10fc22e4093864e024c07645178a2e109229dc32709f910ee0e4836d087612be26884ae8a730c9427f45298a5209fa29bc525093914d602682c7080a135423a453385120c0a298c461094b129c252452f89ae127a296c2e5063514ae0ff8097042914a61ef851f8a3e136225cc4d10971114e1fe84528a4f0ce409c83508a4b136c26c40c7824a01b4063452389be1136268844c8a43137c248c4d10921147e26d845a888f0ff4223451d87f61112264c4c90761146e234840b809a0fd4205451982ca082a244c13d05010fee1fd84888a2f135c22e4515895612de26d84b68a27116c224c4db08911446268845e8a1f000c02683eb09aa10121f7c00307db0fbc1f6450d898e12c2285c1eb0419118e1fe84628a13135c242450780e20862220c003058e0fb4267847687ef0fdc220443f89ae10fa282c19103610d0e05b834304ca140e18683af0445) (ReplayFast.packedGroup 6 0x92409685d48233080420a834705ce0f22023c4f309da010427f84fd05ba011c27c83d703da094c2d584e509ba118c22384570806174c31f8543041604640a7813f00f217ca023c32909da096427f834109fa08a427e84ff0682078402380ad07ca125c24684630c0e0192023c20107a217ec2c08047022908a612c83d103c208a405680bf01be0f941188635092d08a610082dd07a217ec2c080550072039c032848d06160a641d1800b0bda18dc114856e80cb05940f0843d08b61464108827f00ca07bc04585c887470f441d1404181860c8c19284f309da13f427d804101c610ec258c3d1011e02642f184b10015192e27581390c9302242d7c1e10b5d190627c81650c81191603c81ca808313b4020820109f215a627985690c8315d429e85c28b03147420a80528a3b0f440cb8273047110ee275825b08750106276804109e510ee27980890ad2160428e821080830c8c27e825903c2059432081e1064a13ec19184fd01860f4414682eb008217ec08a404180820efc1ab843a8c8313ac09c80890a9917ee07285f782860d822ddc2ed018a01bc198844080ff081417680c500fe01ba274c541042a13a410943a386c60e8a15fc013003e0afa2dac0a70ab5025e04b80a9001503fe07f806e8b67030c19185fb0015166e044827a85430a8415a455f828603a2274c01b001508c62f1800b032a08c2264c14300a512660a1841b81ce0264047800a81bb0374282439f847e08d41cf85e287cf06dc28743a3832a0e120a2c0510289072e09881ca867b00e40294015802a0f1c27b4015802a0f0419e84e707860f1428084ff0227030c11f8191022608d21cfc03301da006c0d5403b8076014a1cec17d05320e0a19ec3c509fe0f0c28084ed002a139c104839f074609642b4820b0886143419e8539064613ec27e83910abd0cf627f839f067a13ec1c8836b05120a342ff84fc867b030c0d6c2eb0a91051e2f184c90015048612d825309d1044e0c881ad0bc5017e08781130242017c0a3420d82fa097c117407f86620c6200ac01501060f1c27b85b309f2080412c820c802b0e741d1813d002a13e42d9826304a618fc03f807b00e6116c22e846108aa10fc2528247049215d40a6864507ce000c24c8423067a03e41a282ca802b16d427683c709ee0f041e183c509fa190415585010322032c1008259041a01c42cd8295003e00540d7420d8b6a13b41e384f7027a0f0c280819107460f042fb820d04be111411c841b0b75007617f801d0601190617784ff09f60c84320464785d60f22320c50109fe13dc0de84fd09f619041df82ff060200742f145b582ca16d2322c13d073a0e8c2d8826304a618fc039845b08c21154252824906a2000c1a2842301f116d609e81e104b20e8c2da828685970d4416583528c7f098c31f4643840208d2320c36307720c8431085488af70a342bd463f84a60a02228c34108a118d623186348c231844108463d81361712174c2e9001518ee12c8529099a09fa31cc0ad062117160fc823d0429132e12d85c48713132c1c4463781fe17b4115806e8c6b097c13f4633827e102a318c183043d09be0f9826e893707ac133849a8c5f07840b281c28c5b09640f585f68c37186c3128052844b04b4142421f844a0e8c10f462b87a206542fc80d5046118a60ea81d103450eb61d6839f044118760ae836884df09bc24d4611810a1202088c101022104ee09d8027019d12fe080824e82bf05a40af83ee84fb10cc13e44b986b20f1c0c1838d06f612fc25c845309be17a62b58576894f0e4425344c7878e17a217dc48b096a0bec263836a8793040419a430f87920c3a307c3c50c21140e1e2861c879b0f342814573879a15ca1e5c3cb0c1d18861dc86208b0b0e2c2c2423787a608da220c3d308810c3e14d82dd06b20e2c146836b095612cc246846f07f60c3c15b82fb015a008403880ec8c4f027c0bc82168bbb12ac1b54599813a0c02299c0710a6511e62cc8386840f117c14241bd89fa0b9427f410386821772002c103040e00240028479037a0942312c201031e09cc118462386c6002a310c2ff06020074034800a8c3f0ef418a45078716141a093c12704ed110617680c5063d0a3e16b835285170a2c14784408c3b0d0428d83a70615186e11a8129046118660bb817900150c0e14a8302835b06b400981b08c2f064411a40c980da032230ac3c304d20e641ef427b82720ce413d454183fa1502309c1fb049d18461eb85ab03e616fa2fac301012e002a0dec1d9037909ee2fa8350839704fc13d8247029a072c287458b87a60d0427f4125827a15f2064c125019115e603f802301a1130610184b1832a08d21f8c015052d08de102858a845f08dc117437785360f141a08377074a0eac2bc42e388ee0b8c1ea84c086bb0d6c1ae41cf86020bfc0388289096104760e7835506a2017408e83f080ef01dc106452d854614b2307c57703060eb41bc460d83d6082a305c51f091118260c0817f0a1d14de1f0853706a10c1e04e83068c0f04fc14345f58bea127a156c4a5055a0bda302c411017104ae18c823503b604ac13b45f984060f440ca82388bef17dc244445188a2113423884df0bf1121624282f68c070f5429a460185ba0c2a2ffc2e505fd17f609f82848bf70284181801501d915ce059841d075e0c320b5c16b0ae5)) (q (ReplayFast.packedGroup 6 0x12c05683110922137c2d584f900c617bc275406385360d04188849109be0222025c4fd064613fc02085010a7613ec14d8085043a032c03184eb005e000427c402f84b604e41a0829b07ae098c2d581ed0a6e139427184e10676118c22b8471094a10a4141824906220c2c09b80f700ce0eac05c400184b604e41a0829b047e087406582010aaa00bc27284e309c2118c223846f08e212942148311061604dc16583af07560b84000828304d60662000c29b047e066c10e80cb0172012c08b8053006e03041ca800081830a6c18e837c817302e4207841308ca10241ca81cd06f900be11f820106820a6c0cd821d01960224017825f04d609a4117817d0182104c2048137093a12dc28340c1853602e4170830b092610a4283402f84b604e41a0829b043a0f842b583e30a060e941ea8399092e124c2468447080e10a424e81370596000616383e9085a0ffc1c5837b0002061c0388163041d000610e837b02fa061c11a8001076a00bc21a408982720d0414d8311092e123424e813706a20b2c060826b01110306223825b07c215ac1f183d5073214d423b811f01ea041c107816302de0fba044c2690a6a180c1ca85de80c70d04042821d0196041403184f907ae098c2d581ed04a61394271845708e209241888067023603e420f80b880c708fc04e80630aaa1692031c0370286039a023c2050b7500461778085047e022401e8011015a02fc06080d701b214e41a0814f07ca13ac24884df0b5613e4100803b00a6063c139824d0376002c00b81aa807700f40318551099e06ca008c085011200f4177823f0082011c27985010a72162c16e814f09d603840738071011e0264005854504be00ec27c83d703da094c2d580dd09ca137422384570a12100c10782490a5e0b3c033801106bd00ee11f85450316155413a803a81c308fc0a1814100a6155427c83d703da16ac26e83590805011e0428089007a0bbc11f804109e6140429c834105ba053c275804703d2081410182010bc613e4006809907ae098c12985ab01ba181427284dd066e115c201824900ce0d7a023c23f046a011c0c5841a81130bbc19480c307a601041538085093202241de8201063e0cfc27984eb09f2098c2cd408985de01040428499047e0224070832901860f4c1538233046a097c0c584f309d6166c19f84410016006c0d942af85b60e9c2e5831e81130104042849905de0ca406183d3054e08fc04483bd040a080c100831f067e181419c84ea81130104042849905de0ca406183d3054e08fc11982350b76097c0be818b09e6140427d800b09d60964019813906720224073836100aa166c19f831f05b60be4241848b090e12dc2928427094204341aa82cd0c0e0e941ec8601055e0df2303c3df0c2a0e5426b4601874a0f641bc459b867204e429b83a70b3512661778329018608fc24c808f0132178c1e982350316002a24cc2ef0652030c1538601040a080c11f800b0066039c24c814100a6063c0d84605801613e401983d704c6039c09685368c03030c1e9823f046a011c2dd818b01ce00cc00545a58ab2014a042c0850b4a13f405185c48b4b021411e81f90c7a13ac2d2834105ba08542fdc07104f5169627f83d3047a07e410a821301ae17940a9828e810b0214279410f8402190c2d28232810b13b4087823109d614ec27e84fb0646021427f434f89f216ac28f863e8463096432541ef887e14241a7410f84b207bc11884ff0bf613e41eb826303da16ac272846308ae18fc124812d01e614ec194809d021d17ee29d85ef82320ca2118c1ef04b217bc29c85fb09f20f5c13181ed046117ee29c834104b208042fbc5190be7097c25f44ef887213ba28cc1e104fe146422d45ef85de0ca228cc45d0a4a10fc2b5851883df09640208641064613f42808201082a07840b285d504be09cc2e4863b00a6116c22e839900aa149421f8519042207bc0f8856b011617b61f583450809175610084be833318142d6415982b206620ebc273045e075c12644ef84b218ba0acc23902b2093212bc101021d048609c82570502048427745c984b2164e0f0827e833308e412681d7033110860f082868027004c10b428f813e171209bc137051d057e0af84208b030b2c23244c184d617ba258c3410c011086308820a82d315d42a1827f02d219121c2c3d109810bce21085428397072c13f42a5851a12b428482f30afd065609883508083010411e81f907a20a942758139070a14e429d834106720d4424e848d07ca02b40ca4385808208f40fc838509fa0eee0518214870b08f40fc83d105de0ca406181958bca065401fc09f0429004e027812301ce004c01f409f8122027c00542a58c7a010206ec3410b2614841f24041808212c41918327054a08fc0c883d1070a0eec06e82348a230d040a744b187a2044c11f8329007a1412240c3df08ea174c28885d6887714f42ba42ad85ba1374271850908e20ab2118c5ab09ca118c22384570c7e09fc2a1857500f2022c0e5404781b217da020c04109fe0d0427984ed008e13ac0a78327010a13ea114c2570a3e16aa042c3410272096c0f08165050e153422d845d08c20214292843f094a14641a9856b09020b5c2d6414f89e613f416e859a808f011c07180d70961011e279804109fe011c08c84f907ae07b412982630b56139423184570c7e) (q (ReplayFast.packedGroup 6 0x1c00081f9047e00dc01a8091042900d61e9803509fd00de003802f006e00040fc823f002200ec04880bf06c203aa01dc007005e000401981f9047e002c2a380d3011100e605182170c4e05dc0054035868207e411f861909fa18f4275821705ba17ea017c011000e000411f801b0c3206ca00dc091017e03b2000c02f0022001c000801b09fe0d0407083d103220e7c11f850501a600d2017c011000e00041e8801b03220e7c27f80ad017e00bc27e809d006b154c1c0402f868206441e8823f05ba0c3424884df0b5613e4100861b006e050c07883810132188a00dc3d102250006003801100360f4c154803509e6140427f84eb0b16038400084fb007a0b0a000c21d019600bc031800109f100d600d83d3076a001c0088599007213cc28084ff09fa0d6416e8041007a08fc01a822d036100e61e98007047e004406b84f2806b0edc20a80ef03ae132200dc011000e08fc01c803d0076006c04782a900ee02fc01a4077807a08fc2a380ed012602840054035810a1544005401b800e08fc0088039006a08fc01e80c30a8e03540d982c500360a5a01dc007007200f411f801100ee01fc01d80ab813a014e1738300807713cc11f803d00ee140427f84fd06b20b7401d804189f20f5c0f685bf0b5500ee11f82010c4a10540298143007500e60038011043a032c153803909e6010404784ff015602e2020c00700220a9c01c84f301b200441838289000e08fc28084fb09fe0d641c5829b068205c402085dc81b313cc11f80d78a0213ec27f84fd02e20c3a06ac0c305ca024c2d940b98a0213ec27c802f09d502ae28084fb09d6018c000c0ad0001023e27f834101c101fe11f80c3006a151c04c800a80ef02fc04780ec8083123431c804080cb0a0422d845d0a4a10fc2b5820a80c30f5c2e5403981860c6a003c0070022140401c804b83f208f41dd805509fe0d0427e863d09d604e419c8351093a14942d5804b09f1015611e81f9018603541c2809e809708f40fc83d1051e084c1b18155077e0ccc1284039800e140427680110096015427582ef007213fc0de852d0bcd00e61a084f304b604e406b845d087e00e421c825b03c2059428c84d30b5901561778011020a015408384f880ab00442ae8118809713b427980070a020154275804b00e2026404785e3001618ac12f825902ca152c2e4405589fa0364279404b89da13cc32084ed09e60044100804b09fe0d0412c85f68097080420a80c300fe1474029814304ad00e60af81f100ed00261658534800f00e40088007001213b427c826300aa027405084eb009608a427f405580c20044177811680970f4c06182e50bc604ac1194009800e0024051809d09da03e42794009802200e410080d509da001c10a811901ce13ca003c00700aa01c427e84f9001213fc1a085ab09ca138c22384a50a4e13ac04d854309e50026003803909f2098c276801107a6030c00481f90c7a179411984eb02fa012c25d813901de0784010828308be10cc1c68167034500262b484ec800f0154038803906e2004400384ff09fa0d0416e80090c7a09ec2754009868213b4279814f01ea13aa003c20107a6030c18d810f0c8608cc1538009000e064c0a9827500a60cf410980aa80ab00e402a84f300c307e410a405580720dc4008806109da13f427c805509fe00d606180b901aa03b401a85e280c3082401c801104020354030851109fd018627e80110072080406a84ed04b213ac27f84150682018405683e5092e123423180d7027e0192030c20101da03ac0eb806100a503561e980c301da03ac0308360807300e411e801109da13f407b84f907ae098c08d80d5013a13ac090845b0a4a16ac1f084ff037a0cfc2c58318823708f4008811789f2098c27e8107020a048422d85250b56156c27f410789fa13ac2ae84ff0b56139423185c281ef00e427e823d09e613b407b809d01f313ac09c825b09e601c42d740f7807213f4008855b007213f411e84f309da0464073c4eb0272035c22e84ad02d613ca03fc0b900fe175201cc03901aa01c411e801109da13cc07b84f907ae098c02a85b101ce13fc24584e507a60f8419f834b0aca0be207bc23d09e613b401c807101ea13ac09c825b0b5d03d6100807104b2059410883f708be17cc2e440e984020562073c25303da118c223845702d20a0203fc27504e6014c19e855e807308f403f834105ba00e4056822704560c34247849109be16ac27684f309f209340da84ee807301fc1a0823d05de00e4070c14f09d500e603f823d002213b4279805509f2080401c84be80ab094c2d584e508c6111c31f85d309820bcc2ba403989e613b413a827300a601540a180e9007213ec14d84b1091a0964032407f89fe08f4279807f046213b206cc13904b6192203fc0d900220dc405c80e7006a178c20a801106e202e407383d300fe0382073c011018603a40a0814307a6014c2768641040209cc11c817d025a05940f080d708be10cc1c681a081c300d406183d3067a178c0058193047209cc06cc64109d9035e12c8420818310ec31f40b981860f4c153831a810b00f411f82bf0365012e091814504ed010629280408023004402580848113186410b404b847e17142a0809e8083123425b830b074e0eac1f0820d06f50046020801109e6140427e853b064613ec27f829b0682) (ReplayFast.packedGroup 6 0x4e412e8280807b0d2c30183e0802f07541ba8040802300f400b801109e6028c0294041873611d426282d5081500fe2a482a3013100f6276801904ce021201dc451076500ae224848d005500e603c84d0806b14dc1a883a7090900ce0fd803f0426055c17583be80570e1c1ce84b080370b7c2ce401789da005c09c801904ce13f400d8341006600ac298401b802e004400c80cb0036099c028402b83be0ce413381390a4e14dc24e849f074e0f54292802b0a120f8c17b829108e900ce1a085268037118425284fd0a4e0d1419f813906720d5427f845d08b6099c0f0825d00361404050808880371174284845b0892099c2bb8631075e07dc29482f701760e5416483f4802f13ac27684fd0036024c104801904ce032c27f834105ba00d427284e308a611c41e680b5002e07a40fd85db044213e4006817f0c1e0184019401784ce000401a84e508c6026c00b81e1044900d62d584f904ce07ec01a80010136005a01ac1430202153a019c4e508a615dc15680408037006c276401f827e0794142401b803213f4049809b0022032c00d833f003e0dc41e7803309f60a8c04340338412099c1c8828d0066112c2278449089a01dc1fc840708b6137c1a58349006a0a140ce82ba80670a341c8833f0612099c05c821902ba00f4019825509ba13e4256806280670a341c8834504ce0784019845d086211ac14281a1027e0d340c082a0803f0d1419f84fd04ce14040c1838d06b200e4225844f095a10a41bd8299003e0da201cc359071a060c18485770c6207dc05680bb062e103c14c85e106f6145401c401f82ba00ea00dc26709fa0c2404d801b0a02023427d82a30122113426f83e107ae13e40fd81ad042a086406d853f003e0b02048c09109f209bc2b3817d015a15c2048c2a304ce026c0fd81ad042a02b406d81e10446024410f81f709ca118c1428131027e1824006853e811b14041e7826707220a34046844b089a12b426f83e100c60f5c27c408d851a0e4428083cf04ce023427284dd08c612b403184c309f1018e1758062811b0a341c8826707c215ac1f183a5074e0f5c1ea822109f206040fd82fb08c60784142839b011a131200dc26703060e341ac802b097212ac2c2829d08ce11a401c85e10aee113c2148379073202340f0801a807305b401c40a18a4a112405040b983d20ef42cf822281430a8c2d18099815a0242049c4ed0032099c04284f281230f3c10f822302fa15ac19f8388811f016c1aa4087862a0ee41bf403b84320edc30f401189da00040438323064e004427584f709f613fc09c826706820e44028845b08be1184224848d0a4a10cc25283430a06146c2b583e3026e0d4c165803b0562180c0b68628807f07ec01f4087810e13b2046c1310c65021e008801904ce13f427583390272023427f834105ba149c29b849d09520ea4224848d08c609ec1a18285010e079c01d408d802213ac00c832504ce014422e808989f613f419c839102ce0a92028c139004b07841424019800213da008c011013a0064028802509d901462c8821b03fa0c1400f817a804b0004008832309ee0094279834104ce0142012c2670049006604e832701ca045426c8019052901861ad8556804b0214278401189da0094008403783f60852012c001006d004600880010112026c0128539042a07ec03040258136086c27d821502ba13f40fd84f9004a095401e408989e6000427b808583d6096426685c880ff048c13c4077851a1424152857f05ee05840b682df00061034046406383f6018c10c835702ba0daa031c1fb077d014612c851880670a34256816704c20a941b58337074a0eb401983de802313b4000803700220c24194800104860394071853b09ee01440f481fb0bb613e400680dd0b5602dc272846308a600ec0f385fc80a3000400bc219002e05ec0aa805100c313e42d5851f09850146128824d01fa09e402885a880830884111817f016a0fac0018467081a0a7c04685f08077088411180b50c110046000803700220dc407280e30a7213f427d803b007b0e4414681e102ce09fc22d845d0a4a12b4152826106d60cdc1d284808077095412b84f880730a4c1b54035868a0a34256836b054a0e941ad833706960f7c23282850bae079c202401180221402019c18108e900460088001048613b401981e903f600d427b84f90aee148c2d54033800200442768243000200dc1a080e309ee00ac2558359071a187410c402b889214942f440118a02004429c84fa8023000412180df01c60aac19482a70056000412184ed00220edc0194011806607ec01a801108b6164a019c4f704ce00cc012403584ce098c27a402b800200d41db821902ba00dc2768025871e13f427b828d06b20dac25584b5089212dc29284370aee0f2c0d281f503ee15ac1cc8025005617b201ac4ed05560a9c01a81fb04aa13e201ac001006a00de13384f6806b00041c780cb09fa13dc1468359006a12ac0b3836a806b060c1ac8449096e14942bb863107960abc0fb856b07320d1405d840f08260bec2f08409086e079c0d3403382ba0862008c1e9089214942bb8010805f0bb407f401b83060a14289845f03d210cc2e3821880230ef40fd831f00c213d2003c1f9047e00cc00d8038800300040fc8007047e00440178035006700f401980a3042e05dc1748302806b)))) (q (q (ReplayFast.packedGroup 6 0x9bc2b683df03aa0e4c00f839b085e1312021c3d1032208e201ec23b07a2185a00fc1f307ae007c137403783f604d4022803700e208640ae81e2806f042407981c504a1004e09480128063098c1144027851a0e4401681e102ce161c2534025857a0fc4161401f848e05440c4401b83f208d403484e8801f1864276400d85de0064279801f02ba003c02b803d002e08640fd81e9048a086c11d85db09ee13e400683d70086012402c825508b6112422a8223044209240a580af07d9003e0138071003e015c01e8025027a13b427580950292150411d84f700a213fc02c845b08be00c42928419066e033406880af001e0fac1f7842b08ee0f541f083df067e0e5c00d864703e613e2018c13d0061009e01e8057004d009600f8057007a005c0ae819b048a01c40128337067200dc09e805908b6117c23084550a4a1064252857d011213aa012c037004a016624481bf0979015e00f805704ce0164276823b09ed01660b3801e80af098c0ae84f903f6084a00fc2ef003d01461a0810308b2013e290856a809309b4291827080870ce403e8263027a00c42c4403583f2085c0bc81770c32051c06282ed046e01bc0ed8126804f0ce40134031806a009623084a5027a00c40124037827a13540f38419040d00d622f84610832129404780d080630d1403c8537093e14242cb402586aa116c22e845f0a4a142420c80d105fa1704012401f803e098c12f805100620ce427c84eb0202184a018c03d003e098c133825f00a213dc27c8613006a13b40f08030806b07e411d803700d613a2018c61301e604f401a803104ba0a1c28b810a806b184c03e8031820213aa00fc01f09d60ce401e802780fa04f412e804108b6117422f84610a4a10942848419094a043417e80d100f20d541688045004b0acc042401f804a00f409e8051003e139423183fd0912095427c81fb000a040430c8251043217ac03885b7035d007e0288025003e00c419b803d027a005c01383e10a360cfc27f806108b6117422f846108aa10e420c84a50112079432384f904aa07240e1804300ae06e40db85cd01a100c61eb84f903f60014080861909d2184c128821904760764052827900fe013c0248110804f0cdc09e82ab051a0cbc01883e10a360cfc27f82eb092a00d422f8026806b02b420c80cf019a008c038807505e20d7402f83b100da031c0f4823b09d100c61d283a707ae13e40fd836d000a12cc30c83fb0bb2086200fc03d027a007c27284e308c61294031401f807a04f40128051010e0164254849f08c60ff42848489050a007c12a81dd09f200c40488291006900c609e80310a6e146c046403183360e9c1ea860305f211dc0388081080200dc018823b025e13da02cc13d00f20d441aa833f068201dc22e845f0872142420c84ff00b20b5416685c1010201d432384f907ae09541ef81c9038e07441f34059827a021402d805d00b203440678071015a00bc27c8255039100be0fd802f0c320862043c03d027a021c254849f08c61424244825509f2022c0488536810f00f403b845f051a021a048c341011b13fc19f864681170e9c14682f680ef04f4031c351068213fc030c33f004f122412a864709f10096276803d027a009c25484630049009e01e813d00c6116c22e845f08aa14942568419086601dc013833701121354040807500c10226044833f068213fc1758647066a13e407983d704aa092c1ef81b903a6135a044c35307c20b641ea858108fd009e01e806308b6149422f843300ee04f403c8355004e079c0448084804f00f4031845f027a0d441a084ff067e0d5403c845b0a4a1064219807709f602240428027027606a40cf80ad071a05f428083cf054615bc2b040898592021a042c2d908fe11f4232804d07aa173a03bc02d03c2129a031c03d027a0092028c01909e500f600b84e68077031c02f40398ac615ea015c45b08be112420c822101a205f401081ae8033005c27384fd00320ce412c8171027a16f427c84eb010608441fb845f0912097c13385d509ed006e1ea84490a4a08841ef83950311006600b84e709fa020c09e825903de117420b849f09821224143858306a2099c08e8341082202f40f8801a802f005c008803909e5005e12c803d0032099c015805109fe0d0401d80b700c604e4265847908b611842468525094a146c28183e306a60f5400b4063815613aa028c2e50aba13ac13384cb08ba10fc2858071060100f601580190646096427f832709f600f4133803b016e0d04028403d8032099c015832304b213fc01d80b5068207ac275809d00c600f427c406382e201dc03240518272132c23c845b08c21494252851b07c604dc1ea81d5001100f62d5806309ca05d4231844708ae00f2015c4fd0056004401cc241010900ae279801904ce00e427f803b016a02dc133802b00a100e600c80cb007101e61a28194807b0f5c129863f039615d201cc30904ce09640b8860d087a11141fb84490a4a0fec22f84c704fe0a04132808903ca077403c82df00720b3c01e408984fe09940f281dd09b602ea00dc0790035021e24384af0ac60bda042c541013e086c10a81ff0c3101de096825680c715d423985aa80c30bd41ae836c80a3096421e845b0a16183413f808b02c607940ee850e80570d041338449091a1494015849b09620f8c1ba85008083) (ReplayFast.packedGroup 5 0xf8c1e083c3078a16e419f8501037a1682004c2a30049001e05983410065001600084fb000a13cc00a800709f2098c1eb825303da04f4244845b08ba117c23084550a4a10fc20c84a5049215b413883df07c215e4009839303a60b4c1aa8009029a15d2004c3ed07de0cec23b4007800a13cc12c80010012003c09e8171000e13dc00d825f002200f419f801d8c8e13aa00dc2e504020f4c1df824d02b60d942f582390c420c4c1c1400f800a13cc27e8259001d004e03980670199003e27d8001010605c41468211088a110c1fd850d0071001600284f90026006c01384f7078e099c0cd84fb00020954024845b08be11b400f40058036004c00480010196001401384eb014e00ec01740058026006c01384f704ce010422f841908b614940fd80130036009c27b83c704ce066c00084fb027a0014007821900e202a406880cd0056002c010802300520ea40fa81af0b2a063430a85008037004c00484fd001a0f0c1e3801b0a0213dc0fd8191047608dc2744013801213ec00084ed005a04f41c8801d0026095412e825f09f213ac30983310c8d007e1eb852507be0f84224801f04de159c1c5861506ea0e540c280af00ad006e1e083c3078e140427b81910476006c01a404384c60152004c4ff00020114279813d069e13fc1a08001027a01142798009002309640b88064801313ec13384f70402097c004800101960114279824f0192010c280838b06b216e400c832d04b205c4008804a808b002427f85b9001a13f41a08001004e13dc13380b30067114420e804f0ae5009e0fc823b0089002627d800109da00b41c8813d001213cc12c801c8013000409e84fb09da00b400484f904c60142004c4ed000204f427d802701960cb41c8802d0012004e0f081670b19002600084ff0196097c133826b04d2184c27b80c9001217e404b8052801313b4000813d068213ec016850101d20a6c1bb83b50066004c1ca84a105ae0022013c4ed09f6000401384fc80af0b4c14582b480a3095402840558c1616aa028c1e104fa129a025c201049e093406485eb047101262448000808b14ac274401d82ce0072003c267000e122201ec13300f6152c1404033805a106423681250a660ada00ec1e10b1d005e00e85f480270d4c25182b88003139c00084f3002a005a008c3b5039d001e29e860c8003000427384f7078e005a000c2090026004427384fd09da001c19185b90001004610480130336139c27e80330a02012c19185b9002100ce1e18016802700341e083c3078e13cc27385b90a0213dc0618055064a07e411e803d070a1794119809f032e00cc0098276803f07cc22484550a4a)) (q (ReplayFast.packedGroup 4 0x1174256842504ba06f400b81490bfe0c040388289027a0db41b38173002202bc05883f300060fbc21180fb0216042419d81c108f60b8c1ca852880230f1c111821f0752003e1b9800e801b0f1c27f81bd007d002e000813d0012002c275800d09e605c406084f904020b9c1e484bf067e097c008400d801613ac00480050002003427c8255008613fc19085b4801b029c2ac82e700a60f2419083468017002c2798001026601ec2d884f904b6002400282ab02e208442a6803d088a07940ee825f04d6129400d804d09fe11f41a0835305960b62005c0010266002412e800b004e13b40f08167050e1174256802709da0b9c00b82ff0ba20a24280838d06dd002e12e80010266002400282ab064213fc2dc8341006213e401384ed03c2059c143845b08ba118429284250872129401b835305960b6423f846507aa070c1c983dc801313f400484f7078e0032004c00b09fa001400683c30b720024280400b89fa001400080cb0026096427981f9001a0cac1e1850105460e8c12e800b09d5004e00984f3002a0062009c4fd000a000406581f900260074275800d06560f0c28082a30746002e04a804704320afc005401d800204cc140845d0a12169c006401389fa0004065825f04c613e4309800d06560cc41d083db003a01f413d400f87be) (q (ReplayFast.packedGroup 2 0x400482ef000a001c27f81bd06420c0403880030c5a13ca001c009000a000400584f7078e099c00384ff064217fc17782890b6a13ac020845b08ba112429284ad001a14041ac836700060f5c007826e8007001400482ef001613dc0008267078e001c27f83210b6a13ac020845b08921494006850106b2) (ReplayFast.packedGroup 0 0x2c27b83c704ce)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok830123 : (runProg 5 (evenMask 217) (s830123,get4 s830123 0) p830123).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h58 h60 h118 h120 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u120 (R u118 Z2781 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2790 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2793 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2794 118) 120) 126)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u128 (R u120 (R u118 Z2887 118) 120) 128)
  have u116 := (R u128 (R u120 (R u118 Z2896 118) 120) 128)
  have u104 := (R u128 (R u120 (R u118 Z2899 118) 120) 128)
  have u88 := (R u128 (R u120 (R u118 Z2900 118) 120) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u125 := (R u128 (R u126 (R u118 Z3186 118) 126) 128)
  have u122 := (R u128 (R u126 (R u118 Z3195 118) 126) 128)
  have u110 := (R u128 (R u126 (R u118 Z3198 118) 126) 128)
  have u94 := (R u128 (R u126 (R u118 Z3199 118) 126) 128)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u22 := (R (R (R Z4014 u60 60) u86 86) u124 124)
  have u32 := (R (R (R Z4076 u60 60) u96 96) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u48 := (R (R (R Z4150 u60 60) u112 112) u124 124)
  have u50 := (R (R (R Z4155 u60 60) u114 114) u124 124)
  have u63 := (R (R (R Z4166 u60 60) u124 124) u127 127)
  have u109 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103) u117 117)
  have u45 := (R u109 Z2276 109)
  have good : Claims4 f s830123 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z1274 121),Z3353,(R u1 Z6 1)⟩,⟨Z455,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z3703,Z455⟩,⟨(R u109 Z635 109),(R (R Z2166 u110 110) u122 122),(R (R Z4159 u60 60) u124 124),(R u109 Z635 109)⟩,⟨Z922,(R (R Z2642 u116 116) u119 119),Z922,Z922⟩⟩,⟨⟨Z141,(R Z1363 u28 28),Z3445,Z141⟩,⟨Z481,(R (R (R Z1791 u3 3) u33 33) u39 39),Z3760,Z481⟩,⟨(R u71 Z736 71),Z2251,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z992 u28 28),(R u57 Z2921 57),(R Z992 u28 28),(R Z992 u28 28)⟩⟩,⟨⟨Z247,Z1434,Z3566,Z247⟩,⟨Z525,(R Z1868 u116 116),Z3820,Z525⟩,⟨Z785,(R u63 (R u48 Z2388 48) 63),Z785,Z785⟩,⟨(R u22 Z1088 22),Z2999,(R u22 Z1088 22),(R u22 Z1088 22)⟩⟩,⟨⟨(R u71 Z365 71),(R u32 Z1556 32),Z3618,(R u71 Z365 71)⟩,⟨Z587,(R u57 Z2080 57),Z3884,Z587⟩,⟨(R u50 Z868 50),(R u57 Z2503 57),(R u50 Z868 50),(R u50 Z868 50)⟩,⟨(R u32 (R u22 Z1193 22) 32),(R (R u63 Z3234 63) u64 64),(R u32 (R u22 Z1193 22) 32),(R u32 (R u22 Z1193 22) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1288,Z3386,(R u65 Z31 65)⟩,⟨Z459,Z1712,Z3713,Z459⟩,⟨Z673,Z2170,Z673,Z673⟩,⟨(R Z940 u3 3),(R Z2646 u119 119),(R Z940 u3 3),(R Z940 u3 3)⟩⟩,⟨⟨Z159,Z1372,Z3467,Z159⟩,⟨Z486,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3764,Z486⟩,⟨(R u71 Z748 71),(R (R Z2270 u112 112) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z996 u28 28),(R u57 Z2925 57),(R Z996 u28 28),(R Z996 u28 28)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),Z1470,Z3572,(R (R (R Z296 u69 69) u86 86) u102 102)⟩,⟨(R Z541 u67 67),(R u37 Z1906 37),Z3833,(R Z541 u67 67)⟩,⟨Z811,(R u48 Z2437 48),Z811,Z811⟩,⟨(R (R u22 Z1102 22) u54 54),(R u57 Z3013 57),(R (R u22 Z1102 22) u54 54),(R (R u22 Z1102 22) u54 54)⟩⟩,⟨⟨(R u65 Z415 65),(R u63 (R u32 Z1562 32) 63),Z3651,(R u65 Z415 65)⟩,⟨Z594,(R u121 Z2100 121),Z3964,Z594⟩,⟨Z878,(R (R (R u50 Z2563 50) u54 54) u58 58),Z878,Z878⟩,⟨Z1235,Z3318,Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1314 u28 28) u58 58),Z3425,(R u1 Z45 1)⟩,⟨Z469,(R u50 Z1729 50),Z3719,Z469⟩,⟨(R (R Z702 u94 94) u110 110),(R Z2195 u44 44),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z952,(R u50 Z2663 50),Z952,Z952⟩⟩,⟨⟨(R Z164 u3 3),Z1389,Z3509,(R Z164 u3 3)⟩,⟨Z499,Z1825,Z3780,Z499⟩,⟨(R u48 (R u32 Z768 32) 48),(R u109 (R u101 Z2317 101) 109),(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R u57 Z2929 57) u58 58),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1498 u94 94) u125 125),Z3578,(R u71 Z321 71)⟩,⟨(R (R Z572 u28 28) u44 44),(R u37 Z1912 37),Z3861,(R (R Z572 u28 28) u44 44)⟩,⟨(R u1 Z823 1),(R (R u48 (R Z2458 u44 44) 48) u64 64),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1139 7),(R u121 Z3040 121),(R u7 Z1139 7),(R u7 Z1139 7)⟩⟩,⟨⟨Z440,(R u63 Z1569 63),Z3658,Z440⟩,⟨Z598,Z2124,Z4026,Z598⟩,⟨(R u50 (R u22 Z882 22) 50),Z2594,(R u50 (R u22 Z882 22) 50),(R u50 (R u22 Z882 22) 50)⟩,⟨(R u57 Z1245 57),Z3323,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1339 u94 94) u122 122),Z3434,(R u65 Z68 65)⟩,⟨Z477,Z1765,Z3742,Z477⟩,⟨(R u7 Z707 7),Z2219,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z966 u67 67),(R u63 Z2824 63),(R Z966 u67 67),(R Z966 u67 67)⟩⟩,⟨⟨Z185,Z1393,Z3528,Z185⟩,⟨(R Z514 u3 3),(R Z1843 u44 44),Z3787,(R Z514 u3 3)⟩,⟨(R u48 (R u32 Z774 32) 48),(R u48 Z2342 48),(R u48 (R u32 Z774 32) 48),(R u48 (R u32 Z774 32) 48)⟩,⟨(R u22 Z1032 22),(R u121 Z2942 121),(R u22 Z1032 22),(R u22 Z1032 22)⟩⟩,⟨⟨(R u7 Z338 7),(R u32 (R u22 Z1511 22) 32),Z3613,(R u7 Z338 7)⟩,⟨Z579,(R (R Z2034 u39 39) u56 56),Z3880,Z579⟩,⟨(R u65 Z849 65),(R u57 (R u50 Z2490 50) 57),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z1169 71),(R u63 Z3225 63),(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨Z450,(R (R Z1604 u96 96) u127 127),Z3668,Z450⟩,⟨(R (R Z621 u5 5) u45 45),(R (R Z2140 u44 44) u58 58),(R (R Z4062 u60 60) u124 124),(R (R Z621 u5 5) u45 45)⟩,⟨Z904,Z2616,Z904,Z904⟩,⟨(R u121 Z1265 121),Z3335,(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u121 Z1276 121),Z3382,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z456,(R (R u32 Z1630 32) u64 64),Z3707,Z456⟩,⟨(R u109 Z644 109),(R Z2167 u122 122),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z926,(R (R Z2643 u116 116) u119 119),Z926,Z926⟩⟩,⟨⟨Z156,(R Z1364 u28 28),Z3446,Z156⟩,⟨Z482,Z1799,Z3761,Z482⟩,⟨(R u71 Z739 71),Z2253,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z993,(R u57 Z2922 57),Z993,Z993⟩⟩,⟨⟨(R u22 Z259 22),(R (R Z1442 u96 96) u124 124),Z3568,(R u22 Z259 22)⟩,⟨Z529,(R (R Z1869 u104 104) u116 116),Z3823,Z529⟩,⟨Z795,(R u48 Z2389 48),Z795,Z795⟩,⟨(R (R u22 Z1098 22) u54 54),(R u63 (R u57 Z3010 57) 63),(R (R u22 Z1098 22) u54 54),(R (R u22 Z1098 22) u54 54)⟩⟩,⟨⟨(R (R Z386 u88 88) u104 104),(R u63 (R u32 Z1557 32) 63),Z3619,(R (R Z386 u88 88) u104 104)⟩,⟨Z588,(R (R Z2086 u33 33) u45 45),Z3885,Z588⟩,⟨(R u22 Z869 22),(R u121 Z2529 121),(R u22 Z869 22),(R u22 Z869 22)⟩,⟨(R u22 Z1194 22),(R (R u63 Z3235 63) u64 64),(R u22 Z1194 22),(R u22 Z1194 22)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z1310 u28 28) u58 58),Z3390,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z460,(R u50 Z1724 50),Z3715,Z460⟩,⟨Z675,(R Z2191 u44 44),Z675,Z675⟩,⟨Z945,(R u50 Z2650 50),Z945,Z945⟩⟩,⟨⟨Z160,Z1373,Z3500,Z160⟩,⟨Z491,Z1818,Z3775,Z491⟩,⟨(R u71 Z751 71),(R (R Z2272 u112 112) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1017 u88 88),(R u57 Z2926 57),(R Z1017 u88 88),(R Z1017 u88 88)⟩⟩,⟨⟨(R u7 Z314 7),Z1471,Z3574,(R u7 Z314 7)⟩,⟨Z546,(R u37 Z1907 37),Z3835,Z546⟩,⟨(R u1 Z814 1),(R u48 Z2439 48),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1132 7),(R u57 Z3014 57),(R u7 Z1132 7),(R u7 Z1132 7)⟩⟩,⟨⟨(R u65 Z418 65),(R u63 (R u32 Z1563 32) 63),Z3653,(R u65 Z418 65)⟩,⟨Z595,(R u121 (R u109 Z2102 109) 121),(R (R Z3977 u60 60) u124 124),Z595⟩,⟨(R u50 Z879 50),(R (R u50 Z2565 50) u58 58),(R u50 Z879 50),(R u50 Z879 50)⟩,⟨(R u57 Z1239 57),Z3319,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1336 u94 94) u122 122),Z3427,(R u65 Z64 65)⟩,⟨Z470,(R u50 Z1732 50),Z3721,Z470⟩,⟨(R (R Z703 u94 94) u110 110),Z2205,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z954,(R u37 Z2716 37),Z954,Z954⟩⟩,⟨⟨Z181,Z1390,Z3510,Z181⟩,⟨Z503,Z1831,Z3782,Z503⟩,⟨(R u32 Z770 32),(R u109 (R u101 Z2320 101) 109),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R (R Z1022 u88 88) u116 116),(R u121 Z2936 121),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u32 Z1501 32),Z3579,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z574,(R u48 Z2022 48),Z3866,Z574⟩,⟨(R u65 Z840 65),(R (R u48 (R Z2460 u44 44) 48) u64 64),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1145 7),(R u121 Z3041 121),(R u7 Z1145 7),(R u7 Z1145 7)⟩⟩,⟨⟨Z443,Z1590,Z3661,Z443⟩,⟨Z599,Z2126,(R (R Z4031 u60 60) u124 124),Z599⟩,⟨(R u50 (R u22 Z883 22) 50),Z2601,(R u50 (R u22 Z883 22) 50),(R u50 (R u22 Z883 22) 50)⟩,⟨(R u57 Z1248 57),Z3327,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z1340 u94 94) u122 122),Z3437,(R u65 Z69 65)⟩,⟨Z478,Z1773,Z3756,Z478⟩,⟨(R u7 Z716 7),Z2220,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z970,(R (R Z2829 u39 39) u56 56),Z970,Z970⟩⟩,⟨⟨Z186,Z1422,Z3530,Z186⟩,⟨(R Z515 u3 3),(R Z1844 u44 44),Z3789,(R Z515 u3 3)⟩,⟨(R u48 Z776 48),(R u48 Z2344 48),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1060,(R u121 Z2943 121),Z1060,Z1060⟩⟩,⟨⟨(R u7 Z341 7),(R u32 Z1512 32),Z3614,(R u7 Z341 7)⟩,⟨Z580,Z2064,Z3881,Z580⟩,⟨(R u65 Z856 65),(R u57 (R u50 Z2493 50) 57),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z1172 71),(R u63 Z3230 63),(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨Z452,(R u32 Z1614 32),Z3670,Z452⟩,⟨(R (R Z625 u5 5) u45 45),(R (R Z2141 u44 44) u58 58),(R (R Z4111 u60 60) u124 124),(R (R Z625 u5 5) u45 45)⟩,⟨(R (R Z913 u86 86) u114 114),Z2618,(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨(R u121 Z1268 121),Z3337,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1277 121),Z3384,(R u65 Z21 65)⟩,⟨Z457,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z3708,Z457⟩,⟨Z652,(R (R Z2168 u110 110) u122 122),Z652,Z652⟩,⟨Z932,(R Z2644 u116 116),Z932,Z932⟩⟩,⟨⟨Z157,(R Z1366 u28 28),Z3452,Z157⟩,⟨Z483,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3762,Z483⟩,⟨(R u71 Z742 71),Z2258,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z994 u28 28),(R u57 Z2923 57),(R Z994 u28 28),(R Z994 u28 28)⟩⟩,⟨⟨(R u22 Z261 22),(R (R Z1445 u96 96) u124 124),Z3569,(R u22 Z261 22)⟩,⟨Z535,(R (R Z1870 u104 104) u116 116),Z3825,Z535⟩,⟨(R (R Z808 u96 96) u112 112),(R u63 (R u48 Z2392 48) 63),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R (R u22 Z1100 22) u54 54),(R u63 (R u57 Z3011 57) 63),(R (R u22 Z1100 22) u54 54),(R (R u22 Z1100 22) u54 54)⟩⟩,⟨⟨(R u1 Z395 1),(R u32 Z1559 32),Z3620,(R u1 Z395 1)⟩,⟨Z591,(R u121 Z2093 121),Z3886,Z591⟩,⟨(R u22 Z875 22),(R (R (R Z2537 u97 97) u114 114) u117 117),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u32 (R u22 Z1196 22) 32),(R (R u63 Z3236 63) u64 64),(R u32 (R u22 Z1196 22) 32),(R u32 (R u22 Z1196 22) 32)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1311 u28 28) u58 58),Z3417,Z35⟩,⟨Z461,(R u50 Z1726 50),Z3716,Z461⟩,⟨Z678,(R Z2193 u44 44),Z678,Z678⟩,⟨Z947,(R u50 Z2651 50),Z947,Z947⟩⟩,⟨⟨Z161,Z1387,Z3505,Z161⟩,⟨Z493,Z1819,Z3776,Z493⟩,⟨Z758,(R (R Z2274 u112 112) u124 124),Z758,Z758⟩,⟨(R (R Z1018 u88 88) u116 116),(R u57 Z2927 57),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z1495 u94 94) u125 125),Z3575,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R (R Z569 u28 28) u44 44),(R u37 Z1909 37),Z3837,(R (R Z569 u28 28) u44 44)⟩,⟨(R u1 Z817 1),(R u48 Z2444 48),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1135 7),(R u57 Z3015 57),(R u7 Z1135 7),(R u7 Z1135 7)⟩⟩,⟨⟨(R u65 Z424 65),Z1565,Z3654,(R u65 Z424 65)⟩,⟨Z596,(R u121 Z2106 121),(R (R Z3996 u60 60) u124 124),Z596⟩,⟨(R u50 Z880 50),(R (R (R u50 Z2566 50) u54 54) u58 58),(R u50 Z880 50),(R u50 Z880 50)⟩,⟨(R u57 Z1242 57),Z3321,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1337 u94 94) u122 122),Z3430,(R u65 Z65 65)⟩,⟨Z472,(R (R (R Z1761 u97 97) u102 102) u114 114),Z3722,Z472⟩,⟨(R (R Z704 u94 94) u110 110),Z2217,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z958,(R u63 Z2817 63),Z958,Z958⟩⟩,⟨⟨Z182,Z1391,Z3512,Z182⟩,⟨Z509,(R Z1839 u44 44),Z3783,Z509⟩,⟨(R u32 Z772 32),(R (R (R u109 Z2325 109) u110 110) u125 125),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1023,(R u121 Z2937 121),Z1023,Z1023⟩⟩,⟨⟨Z334,(R u32 (R u22 Z1502 22) 32),Z3589,Z334⟩,⟨Z575,(R u48 Z2026 48),Z3868,Z575⟩,⟨(R u65 Z843 65),(R (R u48 (R Z2461 u44 44) 48) u64 64),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1148 7),(R u63 (R u57 Z3116 57) 63),(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩,⟨⟨Z444,Z1591,Z3663,Z444⟩,⟨Z600,Z2135,Z4034,Z600⟩,⟨(R u50 Z884 50),Z2613,(R u50 Z884 50),(R u50 Z884 50)⟩,⟨(R u57 Z1250 57),Z3328,(R u57 Z1250 57),(R u57 Z1250 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1341,Z3439,(R u65 Z70 65)⟩,⟨Z479,(R (R (R Z1787 u3 3) u33 33) u39 39),Z3758,Z479⟩,⟨(R u7 Z725 7),Z2221,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z982,(R u57 Z2919 57),Z982,Z982⟩⟩,⟨⟨Z187,Z1423,Z3563,Z187⟩,⟨(R Z519 u3 3),(R (R Z1865 u104 104) u116 116),Z3791,(R Z519 u3 3)⟩,⟨(R u48 (R u32 Z777 32) 48),(R (R Z2354 u45 45) u62 62),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R (R (R Z1072 u69 69) u86 86) u117 117),(R u121 Z2944 121),(R (R (R Z1072 u69 69) u86 86) u117 117),(R (R (R Z1072 u69 69) u86 86) u117 117)⟩⟩,⟨⟨(R u7 Z344 7),(R u32 (R u22 Z1514 22) 32),Z3615,(R u7 Z344 7)⟩,⟨Z581,(R u57 Z2067 57),Z3882,Z581⟩,⟨Z864,(R u57 (R u50 Z2497 50) 57),Z864,Z864⟩,⟨(R u32 (R u22 Z1184 22) 32),(R (R u63 Z3232 63) u64 64),(R u32 (R u22 Z1184 22) 32),(R u32 (R u22 Z1184 22) 32)⟩⟩,⟨⟨Z453,(R u32 (R Z1627 u28 28) 32),Z3689,Z453⟩,⟨Z628,(R (R Z2143 u44 44) u58 58),(R (R Z4137 u60 60) u124 124),Z628⟩,⟨Z917,Z2620,Z917,Z917⟩,⟨(R u121 Z1270 121),Z3339,(R u121 Z1270 121),(R u121 Z1270 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z1280 121),Z3385,(R u65 Z22 65)⟩,⟨Z458,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z3710,Z458⟩,⟨Z659,(R (R Z2169 u110 110) u122 122),Z659,Z659⟩,⟨(R Z938 u3 3),(R (R Z2645 u116 116) u119 119),(R Z938 u3 3),(R Z938 u3 3)⟩⟩,⟨⟨Z158,Z1370,Z3458,Z158⟩,⟨Z485,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3763,Z485⟩,⟨(R u71 Z745 71),Z2264,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z995 u28 28),(R u57 Z2924 57),(R Z995 u28 28),(R Z995 u28 28)⟩⟩,⟨⟨Z284,Z1469,Z3570,Z284⟩,⟨(R Z540 u67 67),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39) u45 45),Z3830,(R Z540 u67 67)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R (R Z2433 u103 103) u112 112) u127 127),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R (R u22 Z1101 22) u54 54),(R u63 (R u57 Z3012 57) 63),(R (R u22 Z1101 22) u54 54),(R (R u22 Z1101 22) u54 54)⟩⟩,⟨⟨(R u1 Z398 1),(R u63 (R u32 Z1560 32) 63),Z3644,(R u1 Z398 1)⟩,⟨Z593,(R u121 (R u109 Z2096 109) 121),(R (R Z3957 u60 60) u124 124),Z593⟩,⟨(R u50 (R u22 Z877 22) 50),(R (R (R u50 Z2562 50) u54 54) u58 58),(R u50 (R u22 Z877 22) 50),(R u50 (R u22 Z877 22) 50)⟩,⟨(R u32 Z1199 32),Z3317,(R u32 Z1199 32),(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1313 u58 58),Z3424,(R u1 Z38 1)⟩,⟨Z467,(R u50 Z1728 50),Z3718,Z467⟩,⟨(R (R Z701 u94 94) u110 110),(R Z2194 u44 44),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z948,Z2657,Z948,Z948⟩⟩,⟨⟨(R Z162 u3 3),Z1388,Z3506,(R Z162 u3 3)⟩,⟨Z496,Z1824,Z3778,Z496⟩,⟨(R u48 Z765 48),(R (R Z2275 u112 112) u124 124),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R (R Z1019 u88 88) u116 116),(R u57 Z2928 57),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1496 u94 94) u125 125),Z3577,(R u71 Z320 71)⟩,⟨(R (R Z571 u28 28) u44 44),(R u37 Z1910 37),Z3854,(R (R Z571 u28 28) u44 44)⟩,⟨(R u1 Z821 1),(R (R u48 (R Z2456 u44 44) 48) u64 64),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u7 Z1137 7),(R u121 Z3039 121),(R u7 Z1137 7),(R u7 Z1137 7)⟩⟩,⟨⟨Z436,(R u63 Z1566 63),Z3656,Z436⟩,⟨Z597,Z2117,Z4018,Z597⟩,⟨(R u22 Z881 22),(R (R (R u50 Z2567 50) u54 54) u58 58),(R u22 Z881 22),(R u22 Z881 22)⟩,⟨(R u57 Z1244 57),Z3322,(R u57 Z1244 57),(R u57 Z1244 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1338 u122 122),Z3433,(R u65 Z67 65)⟩,⟨Z476,(R (R (R Z1763 u97 97) u102 102) u114 114),Z3724,Z476⟩,⟨Z705,Z2218,Z705,Z705⟩,⟨Z961,(R u63 Z2821 63),Z961,Z961⟩⟩,⟨⟨Z184,Z1392,Z3515,Z184⟩,⟨Z512,(R Z1842 u44 44),Z3784,Z512⟩,⟨(R u48 Z773 48),(R u48 Z2340 48),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u22 Z1028 22),(R u121 Z2938 121),(R u22 Z1028 22),(R u22 Z1028 22)⟩⟩,⟨⟨(R u7 Z335 7),(R u32 Z1503 32),Z3596,(R u7 Z335 7)⟩,⟨Z576,(R u48 Z2029 48),Z3875,Z576⟩,⟨(R u65 Z847 65),Z2488,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z1167 71),(R u63 (R u57 Z3118 57) 63),(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨Z446,(R (R Z1603 u96 96) u127 127),Z3665,Z446⟩,⟨Z602,(R (R Z2138 u44 44) u58 58),(R (R Z4047 u60 60) u124 124),Z602⟩,⟨Z892,Z2615,Z892,Z892⟩,⟨(R u57 Z1251 57),Z3333,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1362 u28 28),Z3443,(R u65 Z71 65)⟩,⟨Z480,(R (R (R Z1788 u3 3) u33 33) u39 39),Z3759,Z480⟩,⟨Z728,Z2222,Z728,Z728⟩,⟨(R Z991 u28 28),(R u57 Z2920 57),(R Z991 u28 28),(R Z991 u28 28)⟩⟩,⟨⟨(R Z190 u67 67),Z1428,Z3564,(R Z190 u67 67)⟩,⟨Z522,(R (R Z1867 u104 104) u116 116),Z3792,Z522⟩,⟨(R u48 (R u32 Z778 32) 48),Z2382,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u22 Z1087 22),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u22 Z1087 22),(R u22 Z1087 22)⟩⟩,⟨⟨(R u71 Z362 71),Z1553,Z3616,(R u71 Z362 71)⟩,⟨Z582,(R u57 Z2074 57),Z3883,Z582⟩,⟨Z866,(R u57 Z2499 57),Z866,Z866⟩,⟨(R u32 Z1187 32),(R (R u63 Z3233 63) u64 64),(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨Z454,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z3690,Z454⟩,⟨Z631,(R (R Z2164 u110 110) u122 122),(R (R Z4144 u60 60) u124 124),Z631⟩,⟨Z919,(R (R Z2641 u116 116) u119 119),Z919,Z919⟩,⟨(R u121 Z1271 121),Z3351,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p830123 ok830123)
