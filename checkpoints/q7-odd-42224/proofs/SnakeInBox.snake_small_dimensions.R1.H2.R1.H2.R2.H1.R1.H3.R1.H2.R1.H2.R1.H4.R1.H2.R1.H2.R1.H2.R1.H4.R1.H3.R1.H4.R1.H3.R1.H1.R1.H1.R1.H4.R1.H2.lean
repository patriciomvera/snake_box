import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2271985 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 13422878792) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2617548835) (lf 140200551866527) (lf 132507057873069)) (node (node (lf 95117487743109) (lf 131952670539816) (lf 95117487743109) (lf 95117487743109)) (lf 8560081976655523119240) (lf 8560226109437932765320) (lf 8523833435)) (node (node (lf 83572884127876) (lf 819267) (lf 83572884127876) (lf 83572884127876)) (lf 62125695688745) (lf 1531270608053633044) (lf 3522841)) (node (lf 88521223397525) (lf 1531963) (lf 53332690051105) (lf 3424599))) (node (node (node (lf 4630683653) (lf 17046757502) (lf 4630683653) (lf 4630683653)) (lf 6778331173) (lf 106115691389089) (lf 132507192058031)) (node (node (lf 1695889) (lf 139649520484396) (lf 1695889) (lf 1695889)) (lf 129205167055019) (lf 7315529805) (lf 17114710206)) (node (node (lf 118209782161559) (lf 139651399532616) (lf 118209782161559) (lf 118209782161559)) (lf 132503030833321) (lf 123709622509769) (lf 3309867)) (node (lf 8117414155484147122316) (lf 104466155389082) (lf 1013430876934635680) (lf 3408231))) (node (node (node (lf 581639) (lf 126454038577176) (lf 581639) (lf 581639)) (lf 56628540137507) (lf 46734412161093) (lf 132507192107185)) (node (node (lf 11879456905) (lf 13087752250) (lf 11879456905) (lf 11879456905)) (lf 130303739125901) (lf 647239) (lf 3252619)) (node (node (lf 119307817394327) (lf 819284) (lf 119307817394327) (lf 119307817394327)) (lf 3691405331) (lf 53332555817045) (lf 3359035)) (node (lf 12819095703) (lf 103916399599773) (lf 13208400238163494748198) (lf 3539315))) (node (node (node (lf 92918464454789) (lf 10469802012) (lf 92918464454789) (lf 92918464454789)) (lf 1333091880732508196) (lf 127008023060679) (lf 1007667)) (node (node (lf 46730922074131) (lf 12885590080) (lf 46730922074131) (lf 46730922074131)) (lf 4228243495) (lf 132505178546321) (lf 3244301)) (node (node (lf 120407194837147) (lf 131956831289446) (lf 120407194837147) (lf 120407194837147)) (lf 105015777091735) (lf 53332690034775) (lf 3490121)) (node (lf 123705863954589) (lf 69823216672815) (lf 7449976939) (lf 10201653272)))) (node (node (node (node (lf 1597573) (lf 1106004) (lf 1597573) (lf 1597573)) (lf 11476967587) (lf 9371810785588483047582) (lf 132507057627309)) (node (node (lf 95118293049477) (lf 105564659515436) (lf 95118293049477) (lf 95118293049477)) (lf 1400875) (lf 12175328519692063703106) (lf 1941725)) (node (node (lf 17044108140563) (lf 16107044931) (lf 17044108140563) (lf 17044108140563)) (lf 35737416572945) (lf 12618104422856248672326) (lf 3440925)) (node (lf 86322065875085) (lf 94905178124558541550665770) (lf 123710025212113) (lf 3440987))) (node (node (node (lf 11074084997) (lf 100065759117336) (lf 11074084997) (lf 11074084997)) (lf 55528357404677) (lf 869299194305118384) (lf 140203773452463)) (node (node (lf 1695903) (lf 109963377180726) (lf 1695903) (lf 1695903)) (lf 1053944579064430763) (lf 14027432133) (lf 1040497)) (node (node (lf 6715326495144419672198) (lf 15033172047) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106114751733905) (lf 123159866687688) (lf 3375413)) (node (lf 4228128799) (lf 35738222026781) (lf 7181492323) (lf 3359083))) (node (node (node (lf 1630343) (lf 94568469331996) (lf 1630343) (lf 1630343)) (lf 100616656707747) (lf 55531042086981) (lf 132507057856689)) (node (node (lf 14027202705) (lf 12482936890) (lf 14027202705) (lf 14027202705)) (lf 6936768500368374268044) (lf 1695943) (lf 3326211)) (node (node (lf 7969822190145161576596) (lf 123159664394326) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 169328817618980) (lf 51132995575837) (lf 3309885)) (node (lf 1318945) (lf 12953559213) (lf 1071984270166769830) (lf 3424633))) (node (node (node (lf 92919001391241) (lf 94569274638376) (lf 92919001391241) (lf 92919001391241)) (lf 97318121824421) (lf 1646665) (lf 13651140118577370775602)) (node (node (lf 1946361877) (lf 126456722931776) (lf 1946361877) (lf 1946361877)) (lf 11879702695) (lf 8855378520966094717072) (lf 3260687)) (node (lf 102815008776339) (lf 104465954168982) (lf 140202833862875) (lf 3260747)) (node (lf 88521223381137) (lf 106115691405487) (lf 16040960235) (lf 11275395112)))) (node (node (node (node (lf 1597587) (lf 15033491552) (lf 1597587) (lf 1597587)) (lf 24741763391523) (lf 4362592305) (lf 62129856929895)) (node (node (lf 918828892453732493) (lf 11543371820) (lf 918828892453732493) (lf 918828892453732493)) (lf 10994736874783114616866) (lf 1925325) (lf 2089087)) (node (node (lf 47832446984211) (lf 13422420040) (lf 47832446984211) (lf 47832446984211)) (lf 97318524526761) (lf 122610110881991) (lf 3211559)) (node (lf 121506840682637) (lf 105016045559979) (lf 123709890961617) (lf 3490145))) (node (node (node (lf 11074183301) (lf 13087473688) (lf 11074183301) (lf 11074183301)) (lf 94569275629730) (lf 869298094524989600) (lf 9372022478413690945710)) (node (node (lf 2214731785) (lf 117659958689846) (lf 2214731785) (lf 2214731785)) (lf 59927477755949) (lf 14832738501) (lf 925793)) (node (node (lf 7896026205551422750854) (lf 15435874383) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 7084346957107568115856) (lf 6376104027) (lf 3506485)) (node (lf 6375858207) (lf 4362575917) (lf 59930162274341) (lf 3244399))) (node (node (node (lf 40134925950981) (lf 10469531676) (lf 40134925950981) (lf 40134925950981)) (lf 127005875314855) (lf 97926681079912863791333380) (lf 1085498367919390896)) (node (node (lf 1812127763) (lf 126456320278586) (lf 1812127763) (lf 1812127763)) (lf 8707709974640019669132) (lf 101553901350691461298487312) (lf 3482023)) (node (node (lf 1269787) (lf 139652339056726) (lf 1269787) (lf 1269787)) (lf 169328817504276) (lf 123709890977949) (lf 3547567)) (node (lf 35736342732825) (lf 1564735) (lf 132506789404873) (lf 3539321))) (node (node (node (lf 7379382255801213173892) (lf 13087604776) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 97318121824393) (lf 1477220814650114056) (lf 974903)) (node (node (lf 5704458261) (lf 13423370312) (lf 5704458261) (lf 5704458261)) (lf 12819226795) (lf 5704933395) (lf 3490067)) (node (lf 981871590655615122) (lf 106115288719529) (lf 140202833862815) (lf 3342673)) (node (lf 123705863938193) (lf 106115691372703) (lf 1941613) (lf 12214919222)))) (node (node (node (node (lf 1409359877) (lf 15436144742) (lf 1409359877) (lf 1409359877)) (lf 6778298403) (lf 106115691421881) (lf 132507192090855)) (node (node (lf 9961593105864873607174) (lf 123156845821996) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102815948431523) (lf 1925315) (lf 69827243663423)) (node (node (lf 100615582834835) (lf 123158724870216) (lf 100615582834835) (lf 100615582834835)) (lf 132503030849705) (lf 122060287959190) (lf 3408169)) (node (lf 6936696433977169445004) (lf 104466222637226) (lf 8302034753247350751392) (lf 3457381))) (node (node (node (lf 1105927) (lf 10201235480) (lf 1105927) (lf 1105927)) (lf 1368103) (lf 811075) (lf 7584194609)) (node (node (lf 10805715085) (lf 131953610063926) (lf 10805715085) (lf 10805715085)) (lf 90673421238059478307602444) (lf 14832738445) (lf 3187075)) (node (node (lf 1261025489527668744) (lf 17046683727) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 417827) (lf 14832853147) (lf 3424567)) (node (lf 14966595743) (lf 11658630518499585654812) (lf 1603340847750348836) (lf 3457393))) (node (node (node (lf 79790579942186610048679940) (lf 13892812828) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8486285992611741450374) (lf 1630279) (lf 974931)) (node (node (lf 10403111059) (lf 13087801408) (lf 10403111059) (lf 10403111059)) (lf 4228259887) (lf 123709085556881) (lf 3178761)) (node (node (lf 10404368998033204142098) (lf 139653010145376) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638307581975) (lf 15101304989) (lf 3227975)) (node (lf 87046201075363972919820304) (lf 69823350956087) (lf 131957033582792) (lf 3359103))) (node (node (node (lf 24740957888517) (lf 117659019165736) (lf 24740957888517) (lf 24740957888517)) (lf 128104984289445) (lf 128107668906181) (lf 7986798647)) (node (node (lf 83418980732527781374738436) (lf 14362001475) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040583343) (lf 46734814781461) (lf 3326231)) (node (lf 51131384569883) (lf 105565532897448) (lf 8265145767599913156766) (lf 3490133)) (node (lf 123708011454617) (lf 105015911309487) (lf 62129722662957) (lf 12886007872))))) (node (node (node (node (node (lf 1106053) (lf 1105999) (lf 1106053) (lf 1106053)) (lf 2886000675) (lf 140200551833775) (lf 15906726061)) (node (node (lf 95118293082253) (lf 139649252048936) (lf 95118293082253) (lf 95118293082253)) (lf 8560118005452542083208) (lf 8560262138234951729288) (lf 8523833403)) (node (node (lf 85771907383428) (lf 1597540) (lf 85771907383428) (lf 85771907383428)) (lf 35737416605737) (lf 1531274456545656852) (lf 3244315)) (node (lf 88521223397517) (lf 67624059232299) (lf 6510321745) (lf 3473751))) (node (node (node (lf 4630814725) (lf 85772107743256) (lf 4630814725) (lf 4630814725)) (lf 55528088969221) (lf 106115557171361) (lf 140203907735727)) (node (node (lf 1302663) (lf 102266795671606) (lf 1302663) (lf 1302663)) (lf 129205167022243) (lf 6241755205) (lf 17114579134)) (node (node (lf 100615985488019) (lf 688207) (lf 100615985488019) (lf 100615985488019)) (lf 106114751766673) (lf 123709622509721) (lf 3440941)) (node (lf 8117414157133615890572) (lf 1548349) (lf 6913040483) (lf 3424615))) (node (node (node (lf 1122439) (lf 131951596797976) (lf 1122439) (lf 1122439)) (lf 56628540203047) (lf 55530505183301) (lf 132507192074449)) (node (node (lf 14026940553) (lf 109963645616186) (lf 14026940553) (lf 14026940553)) (lf 130304007577741) (lf 778319) (lf 3260675)) (node (node (lf 119309428007061) (lf 15435874388) (lf 119309428007061) (lf 119309428007061)) (lf 3959840803) (lf 51133398294557) (lf 3440955)) (node (lf 14966579351) (lf 12685107373) (lf 13208400242012120989734) (lf 3252619))) (node (node (node (lf 110510650499205) (lf 126454307012636) (lf 110510650499205) (lf 110510650499205)) (lf 1333088032240467976) (lf 7896134315035445444742) (lf 811091)) (node (node (lf 46731190509587) (lf 117660629778496) (lf 46731190509587) (lf 46731190509587)) (lf 7449468967) (lf 132506252353681) (lf 3162383)) (node (node (lf 102814874558611) (lf 139653412798566) (lf 102814874558611) (lf 102814874558611)) (lf 105015642742935) (lf 69825498701911) (lf 3162443)) (node (lf 106113677910169) (lf 69823216672799) (lf 8255283307) (lf 10469212167)))) (node (node (node (node (lf 1204359) (lf 14362001415) (lf 1204359) (lf 1204359)) (lf 11476983971) (lf 9371806279240076607646) (lf 15906480301)) (node (node (lf 112711552966797) (lf 11543273516) (lf 112711552966797) (lf 112711552966797)) (lf 32438747504683) (lf 1695949) (lf 1941693)) (node (node (lf 30238247673875) (lf 16107724912) (lf 30238247673875) (lf 30238247673875)) (lf 62126769446953) (lf 12618104422856248672278) (lf 3522845)) (node (lf 121506572230805) (lf 94905178124558541550665754) (lf 123710025212065) (lf 3244381))) (node (node (node (lf 10000375941) (lf 102264782405656) (lf 10000375941) (lf 10000375941)) (lf 6778298373) (lf 869299194305118368) (lf 9372026984762366017742)) (node (node (lf 1695919) (lf 12214460470) (lf 1695919) (lf 1695919)) (lf 1053944578930204834) (lf 14832771277) (lf 1040481)) (node (node (lf 7895918115861830975622) (lf 15034081376) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 132504104607913) (lf 119311374549144) (lf 3391797)) (node (lf 2080595991) (lf 4094124077) (lf 6913024035) (lf 3178861))) (node (node (node (lf 1122313) (lf 100066027552796) (lf 1122313) (lf 1122313)) (lf 127004935774371) (lf 46734412128261) (lf 132507057660081)) (node (node (lf 7674638256168252833928) (lf 117660227125306) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488486564) (lf 1827023) (lf 3350935)) (node (node (lf 7969822186296669536392) (lf 14362116182) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 169328817618964) (lf 12839366271999406604316) (lf 3277119)) (node (lf 18144022470681) (lf 12953559197) (lf 127558852591782) (lf 3449251))) (node (node (node (lf 110511187435657) (lf 100066832859176) (lf 110511187435657) (lf 110511187435657)) (lf 92919941079177) (lf 40136939708425) (lf 1040503)) (node (node (lf 46731190542357) (lf 131954281152576) (lf 46731190542357) (lf 46731190542357)) (lf 12819243183) (lf 8855446076609906966672) (lf 3293455)) (node (lf 120409073901723) (lf 101167352037526) (lf 123710025195679) (lf 3342667)) (node (lf 106113677893785) (lf 106115691405471) (lf 15906726059) (lf 11543085063)))) (node (node (node (node (lf 1597603) (lf 819207) (lf 1597603) (lf 1597603)) (lf 55528088969251) (lf 4362592289) (lf 69826572574823)) (node (node (lf 918828892453707908) (lf 13892943916) (lf 918828892453707908) (lf 918828892453707908)) (lf 10994736881380318609451) (lf 1794255) (lf 8523735135)) (node (node (lf 47832447049751) (lf 13893173320) (lf 47832447049751) (lf 47832447049751)) (lf 106114751783085) (lf 122609976533143) (lf 3227943)) (node (lf 103914386137229) (lf 105016045559963) (lf 123709890896033) (lf 3514795))) (node (node (node (lf 13221666949) (lf 109961363914776) (lf 13221666949) (lf 13221666949)) (lf 92370051022980) (lf 565315) (lf 1974385)) (node (node (lf 3288473609) (lf 123157516910646) (lf 3288473609) (lf 3288473609)) (lf 59927477723173) (lf 15906480325) (lf 925761)) (node (node (lf 1253401) (lf 15436734566) (lf 1253401) (lf 1253401)) (lf 8855234388183685070992) (lf 6241869851) (lf 3522869)) (node (lf 10805829787) (lf 4362575901) (lf 1603340847750594628) (lf 3285391))) (node (node (node (lf 22541666230281) (lf 13087506460) (lf 22541666230281) (lf 22541666230281)) (lf 127005875298467) (lf 112163609419970) (lf 1085498367650955440)) (node (node (lf 82814444134824463330082835) (lf 131953878499386) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8707709976289488437388) (lf 123709085556937) (lf 3514795)) (node (node (lf 32437673631771) (lf 15033204832) (lf 32437673631771) (lf 32437673631771)) (lf 1499191) (lf 14832853149) (lf 3178821)) (node (lf 53328528777241) (lf 35738356244535) (lf 132506789404841) (lf 3187075))) (node (node (node (lf 7379454317793767399558) (lf 109962437656616) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 128104984289447) (lf 1477224663142137864) (lf 8523800679)) (node (node (lf 46731190509573) (lf 1597519) (lf 46731190509573) (lf 46731190509573)) (lf 16040452267) (lf 6107619411) (lf 3178773)) (node (lf 981886983952629915) (lf 106115288719513) (lf 140202699612375) (lf 3375445)) (node (lf 123708011454621) (lf 140200686117047) (lf 62129722712165) (lf 12482723847)))) (node (node (node (node (lf 2483101701) (lf 16107044871) (lf 2483101701) (lf 2483101701)) (lf 3020234789) (lf 106115691421873) (lf 140203907735787)) (node (node (lf 1187975) (lf 11543543852) (lf 1187975) (lf 1187975)) (lf 129204227498147) (lf 1925339) (lf 115457101795695841518534718)) (node (node (lf 118207768879251) (lf 13422592072) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607919) (lf 118761685827734) (lf 3457321)) (node (lf 8117288054694580748428) (lf 104466222637210) (lf 1013431976714764448) (lf 3506533))) (node (node (node (lf 73735) (lf 117657945423896) (lf 73735) (lf 73735)) (lf 30239321546787) (lf 1614019) (lf 13577312605488510795824)) (node (node (lf 11879456909) (lf 139650191573046) (lf 11879456909) (lf 11879456909)) (lf 103915728511147) (lf 15906480269) (lf 3195139)) (node (node (lf 101715094462613) (lf 17047347326) (lf 101715094462613) (lf 101715094462613)) (lf 417811) (lf 14967070875) (lf 3473719)) (node (lf 10671579287) (lf 106115557187757) (lf 1892455) (lf 3482023))) (node (node (node (lf 79791760533807327459983364) (lf 10469670940) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8486322024707295297670) (lf 56630687899719) (lf 974899)) (node (node (lf 84672462880915) (lf 109964048269376) (lf 84672462880915) (lf 84672462880915)) (lf 7449485359) (lf 132505178579089) (lf 3211529)) (node (node (lf 10404369013426501156891) (lf 15435874404) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 11437512784544503578662) (lf 14832738461) (lf 3342663)) (node (lf 87046201075363972919787536) (lf 34638576148527) (lf 128108541313192) (lf 3383707))) (node (node (node (lf 42334217805837) (lf 123156577386536) (lf 42334217805837) (lf 42334217805837)) (lf 128105521160357) (lf 128107668971721) (lf 7986667575)) (node (node (lf 86321931657363) (lf 14362894422) (lf 86321931657363) (lf 86321931657363)) (lf 8781505959783715651750) (lf 51132995510293) (lf 3375385)) (node (lf 51131384602653) (lf 105565532897432) (lf 9371954918371161129118) (lf 3539285)) (node (lf 123708011454609) (lf 105015911309471) (lf 59930162339885) (lf 1105987))))) (node (node (node (node (node (lf 1204357) (lf 1695879) (lf 1204357) (lf 1204357)) (lf 87650737709102135901454371) (lf 140200551833759) (lf 16175177933)) (node (node (lf 112710479126669) (lf 100067101294636) (lf 112710479126669) (lf 112710479126669)) (lf 8560118009301034123400) (lf 8560262142083443769480) (lf 8255266875)) (node (node (lf 85772108734596) (lf 15435874371) (lf 85772108734596) (lf 85772108734596)) (lf 26941055115281) (lf 1761367) (lf 3277083)) (node (lf 103914654638235) (lf 67624059232283) (lf 12986944728738600452128) (lf 3490135))) (node (node (node (lf 9463472261) (lf 92369177608216) (lf 9463472261) (lf 9463472261)) (lf 3020201989) (lf 106115557105825) (lf 140203773485287)) (node (node (lf 1433735) (lf 105565330604086) (lf 1433735) (lf 1433735)) (lf 837765199746654370) (lf 7315497029) (lf 140203706269886)) (node (node (lf 118209782145171) (lf 1695828) (lf 118209782145171) (lf 118209782145171)) (lf 132504104607917) (lf 119311441666201) (lf 3457325)) (node (lf 2214846491) (lf 4362575931) (lf 7181475939) (lf 3457383))) (node (node (node (lf 1237127) (lf 139648178307096) (lf 1237127) (lf 1237127)) (lf 88859811084653856798556166) (lf 55531042054213) (lf 132507192074417)) (node (node (lf 11879587985) (lf 12482895930) (lf 11879587985) (lf 11879587985)) (lf 103915460010125) (lf 909391) (lf 3285391)) (node (node (lf 6789122479188201341064) (lf 16107044948) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4093943829) (lf 53332555767885) (lf 3522875)) (node (lf 14966841503) (lf 12685107357) (lf 130857454854342) (lf 3375481))) (node (node (node (lf 92919001325701) (lf 131951865233436) (lf 92919001325701) (lf 92919001325701)) (lf 1333091880732508168) (lf 8486430125394151096454) (lf 811059)) (node (node (lf 5704425491) (lf 123158187999296) (lf 5704425491) (lf 5704425491)) (lf 7449600047) (lf 8855446076609906966728) (lf 3211535)) (node (node (lf 120407060603027) (lf 139654083887216) (lf 120407060603027) (lf 120407060603027)) (lf 855785096552431766) (lf 69825364451415) (lf 3195211)) (node (lf 123705863954585) (lf 96114251522628260181950494) (lf 7449960547) (lf 10470088732)))) (node (node (node (node (lf 1335431) (lf 14362402902) (lf 1335431) (lf 1335431)) (lf 93469629776035) (lf 1581121) (lf 1080994218401956012)) (node (node (lf 918820095555379332) (lf 13087637548) (lf 918820095555379332) (lf 918820095555379332)) (lf 32438613270563) (lf 1679555) (lf 1810621)) (node (node (lf 30238650343447) (lf 17046683715) (lf 30238650343447) (lf 30238650343447)) (lf 62125695639569) (lf 12618104419007622332438) (lf 3178785)) (node (lf 121506572230797) (lf 94905178124558541550600218) (lf 123710025179345) (lf 3277149))) (node (node (node (lf 11074117765) (lf 105563317338136) (lf 11074117765) (lf 11074117765)) (lf 95119098552483) (lf 869299194305052832) (lf 8855513644349823500462)) (node (node (lf 927837191354318982) (lf 13893025846) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053944579064422562) (lf 15906513101) (lf 1040449)) (node (node (lf 7896026202252887867526) (lf 819279) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 132503030800529) (lf 123159866572952) (lf 3424565)) (node (lf 4228112407) (lf 4094124061) (lf 59930162520133) (lf 3195245))) (node (node (node (lf 22541666164741) (lf 102265050841116) (lf 22541666164741) (lf 22541666164741)) (lf 100617059377319) (lf 55531042021381) (lf 1085498367919587536)) (node (node (lf 1204243) (lf 123157785346106) (lf 1204243) (lf 1204243)) (lf 8707655931444491223180) (lf 1958095) (lf 3416479)) (node (node (lf 7969822190145161576584) (lf 126458199326806) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 169328146415636) (lf 12839366271999003951132) (lf 3350935)) (node (lf 35736342749209) (lf 12684992669) (lf 1071984270166769830) (lf 3473785))) (node (node (node (lf 110512261177481) (lf 102265856147496) (lf 110512261177481) (lf 110512261177481)) (lf 128104447402149) (lf 44535120437257) (lf 974951)) (node (node (lf 1677893637) (lf 139650862661696) (lf 1677893637) (lf 1677893637)) (lf 16040468655) (lf 5839167571) (lf 3326223)) (node (lf 120409073868947) (lf 855785096552431766) (lf 140202833862871) (lf 3178833)) (node (lf 123705863938201) (lf 140200686117051) (lf 16040943787) (lf 11543830572)))) (node (node (node (node (lf 873787397950718084) (lf 1106020) (lf 873787397950718084) (lf 873787397950718084)) (lf 3020202019) (lf 4362575905) (lf 110620845065368920025317422)) (node (node (lf 253969) (lf 11543412780) (lf 253969) (lf 253969)) (lf 102816082665643) (lf 1925327) (lf 8523735103)) (node (node (lf 84022336846697872777953286) (lf 13422461000) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 132503030849709) (lf 122060287959238) (lf 3309863)) (node (lf 121506572181645) (lf 105015911211163) (lf 123709622460577) (lf 3375461))) (node (node (node (lf 13221798021) (lf 10201194520) (lf 13221798021) (lf 13221798021)) (lf 94569074278532) (lf 581699) (lf 62129856946257)) (node (node (lf 5435957257) (lf 12214632502) (lf 5435957257) (lf 5435957257)) (lf 90673421238059478307651620) (lf 13758931085) (lf 794689)) (node (node (lf 1261025489527685140) (lf 16107044943) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 450611) (lf 104576584825608357357961242) (lf 3359031)) (node (lf 10805829783) (lf 35738221912093) (lf 1603340847750594596) (lf 3309935))) (node (node (node (lf 40134926016521) (lf 109961632350236) (lf 40134926016521) (lf 40134926016521)) (lf 127005875364007) (lf 109964384813188) (lf 1085497268139327664)) (node (node (lf 10134659219) (lf 139650460008506) (lf 10134659219) (lf 10134659219)) (lf 1433647) (lf 132505178579145) (lf 3547567)) (node (node (lf 32437539397651) (lf 126458870415456) (lf 32437539397651) (lf 32437539397651)) (lf 34638307680279) (lf 15101305037) (lf 3342661)) (node (lf 53328528744465) (lf 35738356211759) (lf 128108608430249) (lf 3219847))) (node (node (node (lf 1155085) (lf 13892911144) (lf 1155085) (lf 1155085)) (lf 101716168335497) (lf 128107668906183) (lf 8523800631)) (node (node (lf 5704491029) (lf 688195) (lf 5704491029) (lf 5704491029)) (lf 12819226791) (lf 5839151123) (lf 3211543)) (node (lf 981886983952621714) (lf 101717107875993) (lf 140202699612319) (lf 3391829)) (node (lf 106113677861009) (lf 140200686117039) (lf 59930565189677) (lf 12483354682)))) (node (node (node (node (lf 4630585349) (lf 16107233392) (lf 4630585349) (lf 4630585349)) (lf 24741763391493) (lf 106115691421857) (lf 132507192090799)) (node (node (lf 1302673) (lf 126455380754476) (lf 1302673) (lf 1302673)) (lf 129205167038635) (lf 1053962173398220994) (lf 140203773386943)) (node (node (lf 100615985504407) (lf 126457259802696) (lf 100615985504407) (lf 100615985504407)) (lf 106114751766697) (lf 999917878962077846) (lf 3522857)) (node (lf 8117414157133615939732) (lf 855787295844155546) (lf 1013431976714698912) (lf 3539301))) (node (node (node (lf 188423) (lf 123155503644696) (lf 188423) (lf 188423)) (lf 30239724216359) (lf 1630403) (lf 132507192107241)) (node (node (lf 14026940557) (lf 105565599039546) (lf 14026940557) (lf 14026940557)) (lf 97318390292621) (lf 8707854109071898083468) (lf 3219847)) (node (node (lf 119307280507029) (lf 14362001492) (lf 119307280507029) (lf 119307280507029)) (lf 3959873587) (lf 122060556427418) (lf 3506487)) (node (lf 12819095707) (lf 106115557187741) (lf 13208400242012121219142) (lf 3359091))) (node (node (node (lf 79791760605864921497911300) (lf 117658213859356) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1384489) (lf 98530627489893313900199942) (lf 1007715)) (node (node (lf 1220629) (lf 12885549120) (lf 1220629) (lf 1220629)) (lf 3154468903) (lf 132506252353737) (lf 3227913)) (node (node (lf 87421711769747) (lf 16107044964) (lf 87421711769747) (lf 87421711769747)) (lf 11437512784544503578646) (lf 1008927827197264028) (lf 3375433)) (node (lf 88521357631641) (lf 34638576148511) (lf 131957033337000) (lf 3441023))) (node (node (node (lf 9887797121270329483268) (lf 11275108392) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 6789194545579406164104) (lf 8560262142083443769540) (lf 3080310)) (node (node (lf 86321931657349) (lf 15033172035) (lf 86321931657349) (lf 86321931657349)) (lf 1450033) (lf 1531274456545771588) (lf 3408153)) (node (lf 85837127663781805736280084) (lf 101717040758936) (lf 9371950412022486253726) (lf 3359063)) (node (lf 7084274890716363292816) (lf 140200551866551) (lf 13429734148749316948012) (lf 1597575))))) (node (node (node (node (node (lf 1335429) (lf 688135) (lf 1335429) (lf 1335429)) (lf 11208532131) (lf 7084410014100092207262) (lf 16175177901)) (node (node (lf 112711552868493) (lf 102266124582956) (lf 112711552868493) (lf 112711552868493)) (lf 8560118009301034107016) (lf 8560262142083443753096) (lf 8255135803)) (node (node (lf 1237015) (lf 15436636262) (lf 1237015) (lf 1237015)) (lf 62125695672361) (lf 47834326425623) (lf 3326235)) (node (lf 121506840682651) (lf 94902964506261946789871642) (lf 123710025212121) (lf 3539287))) (node (node (node (lf 10000343173) (lf 94568200896536) (lf 10000343173) (lf 10000343173)) (lf 6778363941) (lf 7121298999747529801888) (lf 140203773485231)) (node (node (lf 1433759) (lf 13087719478) (lf 1433759) (lf 1433759)) (lf 1053937981860438178) (lf 7315628109) (lf 140203706269886)) (node (node (lf 118209782210711) (lf 14362001487) (lf 118209782210711) (lf 118209782210711)) (lf 132503030833297) (lf 123709622395033) (lf 3244337)) (node (lf 2214846487) (lf 35738222026797) (lf 6778806307) (lf 3539303))) (node (node (node (lf 1368199) (lf 92369446043676) (lf 1368199) (lf 1368199)) (lf 88859811120685952352403462) (lf 55530236715013) (lf 132507057856721)) (node (node (lf 14027071633) (lf 13893058618) (lf 14027071633) (lf 14027071633)) (lf 130303739076749) (lf 1712335) (lf 3293443)) (node (node (lf 7969714099905612644488) (lf 17046683732) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1387141673934684180) (lf 53332555767837) (lf 3244349)) (node (lf 8191210140627843104918) (lf 106115557073053) (lf 130857454854310) (lf 3408249))) (node (node (node (lf 110511187370117) (lf 139648446742556) (lf 110511187370117) (lf 110511187370117)) (lf 1333091880732491784) (lf 8486466157489704943750) (lf 679987)) (node (node (lf 15944596496389) (lf 12885721152) (lf 15944596496389) (lf 15944596496389)) (lf 11879702699) (lf 8265082710607389065360) (lf 3244303)) (node (lf 120409073885339) (lf 104465954168998) (lf 123710025195735) (lf 3244363)) (node (lf 123708011454623) (lf 106115691405495) (lf 109412288176133265261609002) (lf 11274616839)))) (node (node (node (node (lf 1335443) (lf 15033171975) (lf 1335443) (lf 1335443)) (lf 1351717) (lf 4362592317) (lf 1957999)) (node (node (lf 918828891648401540) (lf 109962706092076) (lf 918828891648401540) (lf 918828891648401540)) (lf 58827831877675) (lf 1794253) (lf 15839494332)) (node (node (lf 47832447000599) (lf 17047249022) (lf 47832447000599) (lf 47832447000599)) (lf 91882494582086001678942224) (lf 12618104422856248573974) (lf 3359011)) (node (lf 121506840682645) (lf 94905178124557991190806554) (lf 123710025179297) (lf 3318163))) (node (node (node (lf 13221601413) (lf 10201096216) (lf 13221601413) (lf 13221601413)) (lf 95119098552453) (lf 869299194036617376) (lf 9372026984762365821102)) (node (node (lf 1187857) (lf 12214501430) (lf 1187857) (lf 1187857)) (lf 1417261) (lf 14027432077) (lf 8523751489)) (node (node (lf 7896026205551489900678) (lf 1695844) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 132504104607889) (lf 1794139) (lf 3473717)) (node (lf 6375596055) (lf 33539064438813) (lf 55531981545509) (lf 3244397))) (node (node (node (lf 40133852209157) (lf 105563585773596) (lf 40133852209157) (lf 40133852209157)) (lf 127005338443943) (lf 97926090784102505085681668) (lf 1085498367919587504)) (node (node (lf 1543675923) (lf 12483067962) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488486540) (lf 1712209) (lf 3449251)) (node (node (lf 7969822190145161560200) (lf 131955757547606) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1387141673934684180) (lf 15101305051) (lf 3440961)) (node (lf 18143888220177) (lf 864795044787617948) (lf 130857387475110) (lf 3506553))) (node (node (node (lf 110512261243017) (lf 105564391079976) (lf 110512261243017) (lf 110512261243017)) (lf 101716705222823) (lf 1477224663142154308) (lf 974935)) (node (node (lf 46730922074117) (lf 13422362691) (lf 46730922074117) (lf 46730922074117)) (lf 11745452199) (lf 6107603027) (lf 3358995)) (node (lf 837756402579759250) (lf 104465886920854) (lf 123710025162911) (lf 3244369)) (node (lf 106113677893777) (lf 106115691372719) (lf 130857723322538) (lf 12214255623)))) (node (node (node (node (lf 1089541) (lf 15435874311) (lf 1089541) (lf 1089541)) (lf 55528357404707) (lf 11806208975238779502624) (lf 110621361578709332567638062)) (node (node (lf 385055) (lf 117659287601196) (lf 385055) (lf 385055)) (lf 129204361732267) (lf 1794243) (lf 8523604031)) (node (node (lf 84023517438318590189256710) (lf 117661166649416) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106114751783081) (lf 999917878962077846) (lf 3375401)) (node (lf 121508719730837) (lf 855787295844155546) (lf 1013431976714764496) (lf 3391845))) (node (node (node (lf 7231862348606289805445) (lf 13892780056) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 94569275629700) (lf 680003) (lf 62129856946225)) (node (node (lf 9731940489) (lf 126456051843126) (lf 9731940489) (lf 9731940489)) (lf 90673421238057828838834188) (lf 15906611405) (lf 3162371)) (node (node (lf 1261021641035644936) (lf 16107823216) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 483379) (lf 14967087323) (lf 3408183)) (node (lf 12819112095) (lf 4094009373) (lf 1603336999258325028) (lf 3342703))) (node (node (node (lf 40134926082057) (lf 10469629980) (lf 40134926082057) (lf 40134926082057)) (lf 6715398561535624495238) (lf 112163408068740) (lf 974947)) (node (node (lf 10403094675) (lf 12885450816) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 132506252353741) (lf 3383707)) (node (node (lf 50031738724379) (lf 131956428636256) (lf 50031738724379) (lf 50031738724379)) (lf 30239992635415) (lf 123709890863261) (lf 3211591)) (node (lf 53330676293657) (lf 35738356211743) (lf 132506789159081) (lf 3416479))) (node (node (node (lf 24740957921293) (lf 11274977320) (lf 24740957921293) (lf 24740957921293)) (lf 128105521160359) (lf 128107132035269) (lf 7986798679)) (node (node (lf 5704425477) (lf 1597524) (lf 5704425477) (lf 5704425477)) (lf 16040452263) (lf 51132995625029) (lf 3277079)) (node (lf 1286173) (lf 106115288604825) (lf 140202699579551) (lf 3473749)) (node (lf 123705863905425) (lf 140200686117023) (lf 62129722662989) (lf 12885426183)))) (node (node (node (node (lf 2483200005) (lf 17046683655) (lf 2483200005) (lf 2483200005)) (lf 55528357437477) (lf 106115691389105) (lf 140203907735783)) (node (node (lf 1433745) (lf 131952938975276) (lf 1433745) (lf 1433745)) (lf 102816082649251) (lf 1679437) (lf 17114710238)) (node (node (lf 118208171548823) (lf 131954818023496) (lf 118208171548823) (lf 118208171548823)) (lf 97318390276241) (lf 122060220711062) (lf 3195179)) (node (lf 8117414157133615939724) (lf 103366643761306) (lf 1013431976446263456) (lf 3359079))) (node (node (node (lf 319495) (lf 10201366552) (lf 319495) (lf 319495)) (lf 56628540153895) (lf 1613893) (lf 132507192107217)) (node (node (lf 10805715081) (lf 12482797626) (lf 10805715081) (lf 10805715081)) (lf 130303739125925) (lf 663631) (lf 3227907)) (node (node (lf 88520954929289) (lf 15033172052) (lf 88520954929289) (lf 88520954929289)) (lf 3691405347) (lf 1810525) (lf 3522871)) (node (lf 14966579355) (lf 12953559227) (lf 13208400242012121219110) (lf 3391859))) (node (node (node (lf 84122371432581) (lf 123155772080156) (lf 84122371432581) (lf 84122371432581)) (lf 22542605918217) (lf 98531217785703672605851654) (lf 1007699)) (node (node (lf 1677893651) (lf 13893107776) (lf 1677893651) (lf 1677893651)) (lf 4228243499) (lf 123709085524113) (lf 3326217)) (node (node (lf 102815008792731) (lf 17046683748) (lf 102815008792731) (lf 102815008792731)) (lf 11437512780695877238806) (lf 1826911) (lf 3457353)) (node (lf 106113677910173) (lf 69823216705591) (lf 1925227) (lf 10200743943))) (node (node (node (lf 86321394720901) (lf 126455112319016) (lf 86321394720901) (lf 86321394720901)) (lf 8560118009301034123428) (lf 7969930299079227113608) (lf 8523833451)) (node (node (lf 85772108734610) (lf 15033983072) (lf 85772108734610) (lf 85772108734610)) (lf 26941189365801) (lf 1531274456545771540) (lf 3490073)) (node (lf 85837127663781805736230924) (lf 105565532782744) (lf 1843297) (lf 3408215)) (node (lf 8264866511433774596240) (lf 140200551866543) (lf 16175177963) (lf 13422362631))))))
set_option maxRecDepth 524288 in
private def p2271985 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1402570c44513712b7e222850295bb04841b44adb83a6015c09c4ad98cda258a56bc12115ab0dd41b44ad381e21402568c9f114dd2b3e336867c959b0f2c0f5868f159712ec0d14ac9827e09f2563c5d70ca928c62938a30958b19b4338896314e222ea561c24906cd1da610e82668d8b122436287689583022c1694abf847a0f6c1ad4abd85de082c1564abb837605d255cc135156f1f3c37fc7930dfd2ad61d58ab485a30f0c14e82d0956b0cdc4cc49a583ca2692559c12106d52ac633c823f06b52abe338867c93230f1c214843107ee2642556c03d007e0d7a555c23f04c12aa611f8262954f25c41a44aa581e20d423bec7db0ef908de1f3839a846308c400382369547035c550c53902e11d2e0fa832906ee10ba1f2c09907ca1ba43d9874a953f06e4379c0c5015903e600080f90d6e1f4c3794a9d823e146254dc61b152d2a662ff86190c992a5e2ff864c952b1aa44334a938ace1452548c11d01592a3e2b4869e951b083c1a44a8b863202b2544c2510b952a1e35a884e950b11842e24a839502212a53bc67d0cd619b4338886710c6212c53b885f0d6a1ac4427886515030fcc5054a778cfa19bc42e866d10c619ac4338a770ada219430f869e94ff00ac01781470a2611fa53ec32f063602b253dc4e1015929e6271859e94ef1aa4433866f0ce22174425856d0d66213c53ac3f30d4529ce09085188ec7031417680ac8d731ae43b1848894e304845024a6f866e0e941a44a6d8b4616d2535c7d50d7529a623385d508c5299e2f4862f05f20bcc1cc4a658bc217942d94a6389da142a05ac471016a11ba530c0f114bf0d2c52ec6670a01296e341838894b3020c5264a578b6e29564c0834894a707ac0f688e494a319d41ef835c949f07e42184a3b8a4e28ea526ca47015a292e0af83fb0735291e14a8a4694930bd41424a4787f20e620e3c15f038d291645183ab1109290e1ff8401015929062b686a2947f0f7c4764a3d85320e7a51dc1ed028d27b61f489ec94730a541f48398946f06cc508c39b073e06dc5084a358c461a82519c3ff073128c626985a0945f19bc49e4a2d8ab207b4515c4dd0a4e1682514c6b50d66255a513c3b1074a221a512c42b14470fd41fb80ac94430a141038286943f09340564a1d934e140250dc3c5073528661fe8368942f0c641424a15934e0d3a509c3d10735284617880ac8f970c843e54a0f880a0da2506c3c31199282e30f86a0941306e43514a078da21f32502c4610a3526264c485b694070fcc1b44a0184920daa4ffc33513fb26341a649fb866a0d324fcc5a30b6d27de1f986a093eb00544f9c43b087a120a4f8c9810b6d27be19a835a93db0fac05647998f321eec3bb49eb849a27924f4c2eb13cf06dc05649e587de0d924f1c317049a0a124f0c6d10e5d1c2e36a870a8e4b1eec392497392e61e5a4efc317015927763eb879693b727344e149d9850e0a14103823493af0fb41cd49d587da1a8a4e9c485090612a422b49d18ada14624e7c53f0d1d1f2e30386548e5b11842e547238e5a1f2c39149cd937e19f24e5c9cb063a0c8447549cb91120cac44f49c98b4616dc4e3c7970d9a27163e3867c9387151c281471f8faa1c7a4e0c501137f25e43e348f791ee00524dec4ed0cd126ee4048925015926e62768500918323043fa8014936f239c0fc8952936b149c0fc814c936705fc38b49b1837e05c239ac1350e6a1f6c37d47658132122437287d50ec91e463c987908f471f2c3d1473f8daa1cfa3ecc7db0fb11f263e587c8935f1e7c3e247dd8376036409447398fba1f2c39c47818f961e024d6c23f0b7d26ae36a8732935304dc395c72b0fae1bf24d3c6d30e6126960fb80ac93471ef433449a18656078c21746d98132017437187d30db1267e0af839a933b19e42df866506bd1bb604182d28d97026436586ec933705440e3499984360d224cbc0830195265611383489327082c12d499183de02b24c7c1e703f602b24c6c7330cfa1b543e8497d887e14023bcc22106911b4e369877892cf0cdc1a548ef85a60b3c10482ac8fff138c2ce46bd8d3e187c48e86231002244c3518915123619b435e88a907e60ff420288db118602b419b83a50cfa1f1c366872b06920d2c107897d0442089c07a8873111e21541968083079a0b4a35ec6a312361a7c30f891d0cda0f4448a8801122623c4232861b0c4618cc19a86bd122e147c36bc1070d8319f41ae86bf82fe1f1235ec3350cda168c1e8891311e223bc3ff84ed0cfa1f143e386d70d9a1cd43de872b0eea1e5c1ae835b0cd20444089824304821af42f885e30d7e0d241a683a301ea1a3c4b388548d7f089c11585b1000213f435b84a70d721eac2fe46bd9002244c48888ef0ffe16d42d9822b0892000435d86bf0d7a1b043728767013202bc056840111861a143438488931719e42d1821f047e16d42df89898f2a1e7e3ed879e82ff1f6c39a417d82fe05f403c815502a6261e00080990d761f5437246e1866e0cd446183fd115101f60bf817d00fa055437089858002260e36086be93031cbc4bfc7bb0f3125f6303888f044e246a4bdc335069525e63eb877492ef11244bac00109121afc3e187668d9f1b3c39649738fae1f1a4b8c7c712df1f5c395496d83e20784056496b8ba609441424969888a13f224cc4990029259e2a9855b0939) (ReplayFast.packedGroup 6 0x243c00a478f90e200523c4c88d00291e1647880148e9b23cc00a4497892e005221ec43d002912362468014887710ec00a46c98e9a1b22383c74d0e0d1b7e3a686de81331e3c04c40018f1e0002361c7b30d851c4e3e187128eb31f0c3ac46bb8faa1aea3a8c7d50f591b8e3e986e28e3b1d4438e46eb8fae1baa373c7930dcd1d863c987848ebf1e4c3b0470f8f761ee2378c7bb0f491bbe3dd875e8bcf1f6c2f342058fb60812069c7db01a519a63e086688dd71efc33445e78f52179a29ac7890a690816387820481a71bbc06946e78de2034a04cc6eb01311b8e37180988d8f1b9c04c40018d8e0002361c6c300011b26364800082fb0ebc0be4a598782296250fc375143d2c5e5a98b6294ff00f458b4025804a29fa562c0f11689299e2668a66946f19ac56249f3815228da4e9c9f313a51b6601d86d8959b156c56649a186ee26825a8c3e716a12cfe2eb8b3e968f07e451542d18c060b42534c43d14d1294619e8a5093c70dc44f14247807e091a08ac03d0229091601f82448c2f131430b44518866114230ac4c50c29113e219844e80bb00ec02e405b8076016a02cc03b00b1117e020845e88bb010422e44d1897e134208bc03d022d2d062e98b408d4f0ff43534763899a1d8a54fc4cb153d01c6021807080e7010c03944e9898e13a2273c4c709cd13ae26384ea89cb131c272412b808a04aa098c045026104a60228128825f0114097499385de264a12cc04704b118b6266862c84af011c12b425b808e096a2bdc4cb0af5114e21d845288ab10ec22a462b899a18aa317c4cd0c5d15f6265857c8af3132c2bc4467887a119a231c43d08c518c6266863088cb10f4232412d808a04b2551c2f3168d062e0c58aa28fbb01143ee4bf589be02b25f9c5a30b7d2fc61f9842e97df15b42cd4b1b89da043c2854a6b88c22c6a3dbc6f70dd31ba404c46f5800229ac37a46f98df21d343db46bb8d7600025f6c06104f92fae14d82ca97d3157c3534be78f9a25fc2dc47458ea21d124f4c38b13d20d225f2c38b13d31ca43a0c7db0e81031606289e897c719942da4be1824a0da25efc5690d452f762da866506992f6e26e85210b2d268e3ed89a297b30c9c18a80ac97af0a641cc499780d6265a5eac43f09f92f4e14d820c9307056400089830e052f460348b55029e12e40158092979f049c1b449e186ce09344c747758a6e1a8a399c7d10f8e1d443eb87330eea27841a54bcd896e12e41674bcb808a011c1b74bc98a4614625e3c6230ca12f160908516978702b45e0c045008e0d925a4c8c716912efe037814e977b0f045ddc29d07312ee630d86a0976f083c1654bb5904a088441f4bb3830e10b25d8c4ab096e19425d7c22112b92eb62f486a097530ef45d48b8a975713e427e4ba987da0ef45d3c99f14f92e9630f864e9747026437187d30e192e86307864e973f027c04e840a973b03c44224b9b8c4a1a825ccc4cb098e167a5acc7f516b2232a28ec4610a391ba63d986e8972f0c940f7899695e719ac5794b95841e0a025c9c22111352e4619a8ab0971f14e41cd4b758cde19c4458499789c2265a5b1cb6316e9115e21d8456971b0eec5c5c3ed08592e262e8861f0ca52e1e30d86010ca12d662908b58970b0ddc2184b83866a19c41108aa69703288c056831308592dfe230851496fb0d3438d826096f7070406d4b7987a20e6227cc66309f216da5bbc4ed09fd287e1b48367023a287a5bac6530caa12dc2f4849c96e700c40814b71838202b256cc66b15b12dbe1f883ef01592db61f3886c96b315b42cf84df16b12dae1de884a96d3089c10d887c96cf0cd44cc4b658ce222da5b1c43b087a11f25b0c0f51045277e19489de96bf100c20280ac96bb137c2cf4b5b824205325acca230d452d5e3be87c496ab01a40654b53899a131c3294b51877a0e6a5a7c4ed0a192d3632d865916552d2e02280490a3d2d263fa80ac968f17b41534b45888a1b325a1c22d04960a641064b41849e18842e34b3f865a2cf60368284967713cc2b085089673020c59c4a59949a296459cc1e903451ade3e986b700012cde0378284966b041c2864b33821604da36ec7c30db92cc630f85c493d70dc44f54b2f863a10a2596c79f0e2d2cae1a589a709fd023625c808c8ed7219c1d988ec89131dac2444b298442099a593c5a315562bbc2da4b2582721cac1a54b23866e0e941a54b21866a0d7a4f3c36b06d20bd44f34b1f81d204e258ec0f102712c6e03784829633197c27f4b17821a042c4c34b15844227ea589c23906d526f622289bc96230d344f0c66709fd1c6e4f0871a961f08844af4b0d821e19ec1ae439782be0e5a585c45b0b811c06191831301591b5636a87008dcb1b9404c4347866e08841a38b098e5604e2583c5a30b792c164c0834e954f2a9c33e4b0381ae05d2580c98d06952bfe199842c95fb06fc0ba4a07940e1c6a368c6d10e352b063058ac095f71afc33e4af984a20d9a57bc6630b6926fe337879789da19f44df84fe8d9b1e5c36687c70cfa195c32c85b70f32140257ac12506d52bce33888ba8ecf1d9c2444af18d6625923cbc7750f2e2b8a577c9dd0e3126f62d185b28f7b168c27686770a0226f43b987db0f792bb6090851a8b03160409a4aeb888a16e255dc0d915752ba607a8ae78a8e2b7a572c5a30bf216d2571c5b70cc6)) (q (ReplayFast.packedGroup 6 0x16dc0258cbc99e3041c28b4cef821e2c34333850a99db1e7c2de4ceb8caa1934176863099d303a456d4ce7844229b2082c5a30209339619a80f10b02302a671c6c90ea91de619a87788f070fd431641058efe1e0c4ee86ef0de216dc238825f0b8103fe07f8005020933860f78cdf865210c266ec9790efd336e17c862c99b303c44874cd78f3213f266ac27b046501e6078807899a71f4436a8ada99a3142c6178134999f074c09a4cad995a1a7a666c35f06b61b0c0d68ccb8dee045a664c9a70695331e32c84ed09e21704662c6bb0eae117225ec4d5097932fe1778cbe997303b465c81390dfa25bc4bc834d00462b4a661c22b069932e600d801d197133060b1839a8e7b2c3439e87d6997f082c1534a8b865a2a2a4f0c9e1085d29864b7897914c132f621f847e997731d42d94079844201e43328663197328741a64079844201e265bc23f1562170c65ac6f10e752fd61b98121196a26d2073c59b0b4215c45fa404d809a039c09c4c9b81d20eb41a54a9186e62dbc1b3836904aa2a4227ac5f5193513ce27984f512e932d61b981f900d62dbc2174cb3843e0c1c2fc8b26867f0cfc1a086ba99630ff45dc4caf8c4e1a82656c60f0b7932ae1928761878e10b239ec7610e7932a651186a3194f15c45c04ca58b3a11ec2cd43dd87ba0f6c3634ca392b224844a88ca189ba14842d04c9f923211844a446ed86461bb264ec4f10a01326e2d28c38993318743284c9785c60b6c1304c958b4a16ca55fc33d157d31de19e810d18ed324e30d869e99231d9c2d3898498f715b463d4c8f8ba2323612985c6991727744bc844d04462b8a644c2970bdd321e19e8ab0990b0f7c1c74c83903624243b24c81886e10cc27e4c53835a06ac1c7445198a61142109c5a7042531fe61f8c4f0ec925f606e897c98fb0fcc5204c7b8a42166a308c6110b791da6026876898f3197c342868718a2122263bc3dd06b931d62fb85f30b62122436484f101c2140203dc92500f531ce11088ce98e31a3c0788bdc98df303430288ea98db135c2ce4c6b84c6041c5894c698c0e182c633c937002600240088014982325744978605002600246084c658c0e2572631c66f14c5318626e859c98bf0cdc6054c5d87a21a8262dc3070616222262cc3e307c21b925eec5f1119e08845ee4213842616d2298c53109fe1b1662886c498af098400d826498ab015c131474980021d22629c04d0046099a628c4ff09461402362c6c50f1a152a627c43708661402626c2fd04c114c6277853109fd2e8e0788b2283b32e8c0ec4c4b8686084c2d384f913451e3e43a878e989317dc3b3478f8012004c008878e98870f246214c478c821a82622c0d7020120c62f985a50b690ae6277854109fd042613082390b8d01ee004883080f316dc3ce879b13561b4c1a6866715a501de10d8aa50e5e1c94398807705720ad403d80790211310e218842b07e21c02373c239020e0dba084c0f1066e0a34145828f0ece12244c286cb09e2055408486e6981b237c6064c4183a22192601c00918052e4e10d8b92987f00f401d8136987b269c6164c3b8de21cba61cc21f0b6930de0838136986b17a43164c3381aa04aa0ebc1d703a2217a618c8ad0026002400887ba985f1df437d4c2d81d6151c27f4c2b9296087c44b4c2985da18b2613c4450b6d30962a085450911308e363875908bd308633c823f183d160608784ed0e521cc43be86ff0da6160260fc5a30b8116063eb858109fd30160048c04983b06f40e2853c98370f2460cc6070d1d305e485834c83ab014c0ea8138982b015c13340d389e2042c0694077860a01dc15c4c139126227c3028c078012301a608c0110f49303e27884fe981b004c00880090f71302e078834a981317e4575472180021c841484c078022004c3c44c05802600444604c03802600443d44831802620c2600cb0d0fae0f442af86a297ff0a2c4c34bfd8e7a1d842864211847608441314bfb843e2b921d4c3a910920e9c42643a987520ed44434bf9813a0cca5fbc21f04cd2f0e33a835a96c718942e24b598782020c1644b5391fa24a440789869637138c32a4a6987821bb2526c6250bdd28de18f83111785109e1f383bb06e6109c380811d06d127ce192842c93272eec008490f866a22341a5890b92de1cda1d0c3fd0741241e03584e10195240e0b38b5091ff0ce419d898491f705ac11b48f790e20e6a479c3fd073123c603080ca872f0eec1898323072d23662d289a2872f27b41cb80ac914f211c1108860911b0cd41ae487182da125a429c92505320a74004883180221f52404c2cf059218040098009046520164638b58804b149401247fd878229323f2c525146d1f6e05189f28faf19ec58d4015903a00523e0c8110f811efe3f087be8f771fc43dd47b98ff21ee23eac80911ed1ece40687b28f5b20643d647a98fca1ea23d2c8150f491e4e41087928f1f1fa43c747898fda1e223c2c8010f091f4e2648a68893b201424e474d90061d3221ec04908791f0e023899288cf132423344638992118a232c4c908c9117e260845e88bb130422e445f886a117a22ec43508b912763fe849c8027004c24e400980121272008c0110939005648580148f8323fc00a47bf906200523ddc8a700291ee646c80148f6723ec00a47ad920e00523d4c85300291e9648180148f27) (ReplayFast.packedGroup 6 0x327c41e893f10f6356e68489528467001400782329a97126c2f6839f01b205c26a2c0f501d220e2601c0e90695216642c8c029a871ac469fc6a912b11bce0d986f28b9b175423085cc841b0bc417a820c9a3b0044009843d0f6615b428f85150a4604a2681c21b10d531d619a8671154d2fae26684cb0d3d2f7607a89be977318045f54ba59a3a0d7a52fc2210676037c1a649f38a02198c2d948bf8b6231d427785008ea7196c33286fb93e619f20bdca5f117a1d4c0bd88cd0d62234c1958ba511a219b445f85d70cfa232407a854717ba1ccc11383a31772221c30386fa917f2e94468866d02f6233446188bf0cf92e9652f88bd0ea605ec46686b111a60cac35588d50ba6187c5d289f70c0e228c4438cfb8ce2324619a83b71a892b16128836a93c304641b548bf8f8e25e457488c8827b04f41b547f58b4a32423f9c37706520c5c5b780ad06db04741b6417b94be22f40bd8d3f0cf905ee3f9817b10551fce52f88bd0fa226ac3a9858b110e0edc1138d4a8b170ddc1e4831d149d05ee52f88bd0f8e25e43e889ab0ea6231c3fa80e917ba089c10c822b110e0c7446487f302f60d2c19a88a306e2278462183ef131d05ee52f88bd119203a43e3897902f6162c46547f3918e1fcc45f88c50a7e15542a784ff0a06301427884ef0892340a2c5ca5f117a0f2446487c713ba25e43e2879f118e1fcc45f88c50d1e306c305860311a630145628567118614842c58a9311aa11642308cfb11a12f763e389dd12f21f444d58351069a0e8c3328667119216d427f88058be2273a3a9ca5f117a21b41108753105603a440288cd1a7e19f43e887c7135625e44ee8351069a0e8c33388c917ba273c27f4d3f8cde19c433588cb114631f446a48058d62234c402867d0cda34fc468480581d21f443e389ab12f20d343338c2d11911d4e4368753118620144644ca784c228ae503867c900b088407a8b448ea7088452f88bd118e1fd440288cd0d621aac46988d514562a64468866d0ea619f25fac61b13ed2a666958a0b14fa0fd453d4a2b900a350c466475391921f1c4bc87d1135603d458846b78d6e1d4c22749f392e616d2402c52714be22f40fc88c70fea2a641d183b7110e232407a88050b4228ac2cd84df11a6329c35488d4900b232429381f9118e1fd429f85550a9e26fc60288cb100a180c46a86a911a613744f983250b3e07143288bf50c3a102a54cca5f117a231c6ad88d11aba234c2e884dd168e15542a78a989abb356c468852714be22f40fc82210d5223546ae872f12fe357c2da86650cae2a9a6b0c62907ea1a826afca5f117a17c42fc888711920f2407a868f0a7e26fc4024d5d83f2088446387f506a21de406e88a306e62a445f880c1029d356e464866d044203d44c6835094bf0ecc52f88c901ea1ad446686b311a6357426e85d70f96221c1138d5a9abb21b41108d5b86a225bc3e38d3c9ab30dd408e814c9aaf0dd44b54a5f94be0ecc69e87d11356352e6a583509a7b34f46a6c6b311a5297e4618d4d14be2322389c7130d8d297e1d98acf01ea11143e887c7135625e452f4d5585b60b5c2df4d4d844e221c110886d1a9a23426a9c5d3166135461288d4f86ea2aca6a6c6b30d5a234c46a85d30c0e0c845d24a99953230126a5c0f5119135261a486650b6d34f633e866d0cde234469e88ca9a8f08644c24d45844e2a9a6a1c5471191350607a8ae09a7f19f4355867111aa2a044514d3d8d5a1ad446a88cd1a77187c6964b8983de2e2269cc619150934de30c85c69a6b18643274d3388b233ca638c227119d2e260ef80ac94f72e246958a7a8df71a3c699865482f713b433783a3118e1fd45bb8c2d0a7e05ec466867d0fa21f1c4d586d513ba31c409a886d020e043c18e88a306e227ac4c784308b17231c3fa83a3076e162c443859d09be32a22c5c8c70fea07244c781f90b160fd441588a31482232c08780e9026a1bec0bf877d066a30044644bb997720e8c54d85ff11aa1a3c32a86ad0d5622f446683250ab2221c1db884c9773231c3fa84dd09c2233435586b511aa22f45118bb89a67231c3fa84d509ba138460288cd0d56235451187749a63175c5d04d2f83d62e122c5c7f5074627dc685837110da0dcc41583f30d46231c0dc87630b16233435888d30c3e188c30d88d1015a19b40f780b90cfa21343e887c7076e03a44d589dd110e2f74477458b8746231c3fa85690b1607cc4c7868f109a189c1db8c050c16221a685c3f3085610a468587628f0714dc3ba87830d3d34b62b6869e9a57187c34f81c50d4134a60b0853c9a4f2ac411f86650b7d34964e38a6c9a47116c56789af0b85348619a83489a3f0c8432749a9821e0cd407889a91815261e11e823b130d347612f81369a37070c0944d198ada145268bc13701c203bc35d4d15867e0d7a689c679047e2aa423585c09a231bc43bb4cad8abe32b2687c0e903a22c2658483509a1b2f8c1a44d0b836a0da265dc1ef03be2dbc65d4d09888a01e2683c30b1a0b08841304d038bbe25d2680c04b050933fe117808905a633f616485eb05590456067811499f719cc3098b0699f3094c1b74cf78c3e173a65dc70108512b162228ac504322b4c33184ef19751cd639a888c99eb12c422b47658cfe1d92679c4ed0a11312623785bd0f3e1d722f9c5f318911d963408764997b))) (q (q (ReplayFast.packedGroup 6 0xe7c0de87fd0812083417c82c70bdd2d6614c800d078208b45ac839f041a06f40564dcf8c16180c0094809859e18244044dab833a068405c808e97870f7c5e14a3d8782059c51e4d9d8ea60d3245fc0f1198622fc1a64a8d81e213fa4c8c0ef19151c460708c0e848f1c4412347bb87da0e621cec3e90739063e45687bb03de1fc40c78a23117607cc6ed418f8f762a344c881eb115a1fc45c4818f1b56221452288a3066e0df434785f1116a089c1a4872f168236726d5c18f183526463dd899103de1fc44568a109b3f194c256864e9323063c4c8868e951b1eec3f888ad03be29f4214499182ce372c3028c308f77063c60d818f0fe222b43dd8991034606740428a8d11762ea445188bb110a063c34787b50be230c445a853b044e291419b869f0692187c3978d9d916e33564bf8a6c951b1eec0c78991034602140ce832f0d221ed42168c3102ce2e7a4c8c0dd110a063c3f888ad0d1e17c445a8227115e264445d8ba9148a0d44398872f0da625fc53688b7153222a44f4c44513e526460c787b50d1e181461887bb065e10c42168691173e36746cf81670202067c0a180bd0b42376a3ddc885031e1fc4456899101ba2a3445187bb07a2288c45d86830d1e181445a8a45066e089c1a687290e820e2c0a8819f0056023a3ddc18f0fe222b42168a7d0f76001c34787b50c0a30c40478161033d1eee195899113d233543dd80fd06f9335607d837c951b1fc445689ed15192e9e0b3819e951b1fc44568ba7085927a621888ad0fe226440c78a7d085606f40cf802b13d2023a4c8c18f034626444f4c4bb1b2526460c7819d02a2068c44287f1115a023c4c88a7d085a0f4451189ed1176228c6d58683116a089c19b89e89323063c0ce816118621ed62ff868e8d9f02643da42a187d20a841cc4209886210ac1978a22831f1fc445685591166063c5c48d6d1ba1063e2ac855b1b9e154c618818f1b5622cc3f888ad0d5622ec30d8d6d0d3e2ea42f786a1038a291414d8a2314fa26443768cd50c9d063e2ac88b30aa6156c6188dcf031e37443f888ad0c3635b434f85ef0d422e2414483d1038a0fb45118a7d1146194419b80bd033205440ba8387001e1d0c15286cf151a0b4a0c7c53f0fe222b406e818f041237745d48a45115e37865a68ddf8e6619f26eec8bb0ab2376e35588b29bb31f443e389ab1bab25e45884dcf896e373a104c6071baa0c940c78195059e0b4c10487bb01f6154c2ad843118620df42f68dd784f6193a6eac325032a00c430382d29ba7059c1cd4dcb8bd60e626d5c3a31b3a36ac3038a449b570e8c6ce80050fe222b43478d930aa630c4522832501120b3c169829700622e240cc8cab037a05d26cec0070fe222b46e58d9d0d1e15644598dd303de36aa6e9c7f1115a2ea46e8c6ab1175367630285ff1862059c6ce839a9b9f154c6e6c5ff1861372e3038325183602246c98553059e0a746184b71808610c421582eb01822dc24e3c5a3138e30e26e4c37306d1371e2b685230b3537161e886a29a2708842d183350cf208fc1af87370e76277436886f11a2616da6e1c3c1073537062d18679047e2c5461d85c09b7f0a7430086190bdd36f62a380f509da2caa6ddc1670a7936e62f886070b6a36de11388a0998f0ddc03481448a63313c2984437886e331a069c0e101a523de00588f69b6b011c02485c89b67132426685c880ef0edc03b4531898614c2663c663198d36a633b8da89b0f0dc41b54d278866361a3c1c49b0f0532ee1e38cba930f00fc4c34cef8cf633ba65bc6791a4d2e6633c8cb681cf2e640734d9786e2365a35bc4330d6d33fe0038cfe9a1f0ecc68744f3886e13ca641c9351905279e6be89e694e314945384d9586e2365264dc3371935034e1a080d29b3f002c6cf4bed863e2fb2376c3c70dd9304e6348c128fb702743ed4d398ba234e2634c60318d13196632889a980f224c6034c05918e30123e9c0490fa5119e024846688cb01242324db18782068c0ce808902c61e4a6d1c93b0012368a308c4ef09e21b243ad848908ba18426d7c30b04c1305e19a80f1182e0d7a334cb0d0e7e19a26d6c5370af91dae0fc81ed0ed536ae0c38a109a23168c276845b088a170468885009b53116c27685a3088a16dc3ca879b0efa1d7c369850d08e21404083804b01ba052a6d3c29d073d3696223822b0b6d368e49d801300221e4a6d0c3cd0c061a3a6b9c3e9073e082415348f782da003c002849b11ee35cc1cf4d9f82da003c002849b077e23dc6cec39f07d20a9a6cdc3e706cd2fb61178bec88eb147c23a85189b330944396c5d50e59365e6c78ce116dd22fe10c88be9b2b278c12683171b2a00a413f44638092118a6cac09f00e2278a1fcc24d07f20d9a6c9c3cb1b23156c3474ae5844e2b92597c3c9165d363e214842b062e2e226c6c0eb15cd362e092851e9b13168c5854d878886111c4ba4d8586d607041b34d8387fa1a826c0c43108520fd45c44d75892235d2582c5f9044e2c14536407f80fe06626bfc6a10d3e07142bc4d7d808a011c1b54d7b83760e826bcc24d08060d9a6bbc31f00c208bc14341bb81b206ea6bac49b0ab935ce17882a69ae30f9c2144d6f847234026b6c3f5146935ae2f486309ad301bc1434d6780da0a1a0ddc1bb025535962e384750b9d358e30c85ce9abf0524013814c9abb) (ReplayFast.packedGroup 6 0x15b45e1869f0c3e35ca28ec079189a1acc6ae8c4d0a4201e42b68a2f01e219b432c865b14821a7c17c851d09ba187c2cb853f0ab22cac1d988628a3b313429080790ada04cc1bf8a2f0d6603c4338866d12c222e44ae8b5908c2147420286cd008a10fc0568c6b09be388e025847e9abb19bc3368b75129a253c2e8861f09ba323454b869f1ab615a4302801100121eca517c6b3189a01e43368a2f0ada1a7c4a1861f1289346629084611a31356e30f85d10c99313603c8e2311ca24fc0788671116619b44aa887b0cde04cc32d89531ab635741108919069a28a4397861f0ba2282c3688db50b92100c53d82391899388e03c86b511c221bc33788e30cda23a44738d091c43236c70fc6b111d6387630f85d11509341e11c8d069c37004c3c24c6f91d617fc6374e198c0a13543264b318ba22cc203cc66b1106385c703866b11da251c335866f12a2148456c84610d6625945f3843f00f2257a70bc66b11da385635a89589c270114024851a9c232d7c35186a10aee383e31180ac9c1b119428a4e0b92ba2c4448f4d5b9ab624fa703ce071241342e68589f69c13057c2bc4e079106257c68489469c0b25642ac88669c07187c2e34deb96d22e4c4344d1b9a361452050c0a11bd52dc60508b7093bf02844ef4d8181423602104c0a10411102605084088de7028437947f381421fca6c7c0a11b1d34760508d1c9b2f02846cb4cbb814232ea53dc0a114f52e260508b889533028454c4ca9814232a2548c0a115212a2e0508a8a98870284621400981420022008c0a10021264e05089928e0302843804a37814228da1cbc0a1072d004e0508012884f02842134b6f81422dba062c0a101892d7e0508b5e970302845c04a438142290a511c0a114452ea60508ba8943f028450f4bd981422f624f3c0a113cd29660508a5894fb028453e49a5814226924c7c0a1131d28460508a10944b028451247fd81421ff24f6c0a113d902b605080ac92db02844b64e01914a19e44744dff838a070428c4dfd8332068c29c81749beb022c1648bcd0062068a6f9cc0b1bdf269c5884b279356302a56dcb2715b531ae32d834d0e621cbc37f86d118d604da6d9c917127a34244a54d7392b6342448e4bc392ba2f0c48f4cd58cae17e461c4beb939e2a32577caef0b6d2f9e2e884dd08f92f0e6848944964f1cac1a64b11888a2b4a49dc0f5164524de1db897a92671b243ad492f877e0e62495c3bf0735237e3ee851e915b0dc41b34893821e336243ac45b0a1119ce6b9839a899b03d458a40a19bde0282265c2211b39131e2d38204892b082c12b449384360d42050cdfd0141122e2ac83c50d1d02a602d86dd0d8d02860508937098e133446f80a910ea0cac32840a991be028449b84c7099a02a445686731256194419288930926125426384cb091637d442c892f124b0edc5c14913867a2f0a283c5070b8120de0dd836e8153237c054892b0ce72fac355893a884b0d4429f83a30d1d02a649b84c7014213343288325112602a4339883709261254265848b0cfa1f443e389ab12f237d442c84250a7e2494075821b1621109626384cb0d1e10942ce4673815219f43e889ab126e131c05084cd0ca20c9444982fd01520dcc24984950916086c55a8ca71be23012055c3e7085502860508dfe815319ac59340a1925e24dc05080a90be2124c24a8c13043e3354055893b0cd619cc49985d117ce244a339c0ab0ce53356497821f115a19c466a89130ba2271c4994cd58ce224bc5f3c925118f11145f3867c8157132c26688c6814302a449b80a1125e17c426384cd0ca60c94449821f015624cc264c66d1a4902ae26484cd0b890286054825d126e124c05580a1098e13343298c690661295611082628153124c63480a8918f0fcc35242a9819e0d7a054c875112602a42f88937098e13346fe88df0656194c49785d312660aa44638227066e0eac52a8a6c8d4f335439742a98be21a2c11385a30926125426384cb091613342da879d13560aa446f8df312761aac4958df510b20e6449283e701ea27ec45642a98b46089c1d885b50f3a26ac69088ad0d5a23cc49d40a98be224dc24980ab092a31a46098c1105520a9c65f86a710ea36cc49984cb099a02a41df839111be1a94356893a815302a46ffc8df1bfb1ab4593cbeb127502a600784930152125426384cb091613346f9893b044e1aac536892b0f3a37d44d5885902e20edc11b8d2111591a9e26484cd0d4e173c49946a7843e37f446f830309961334356893b164e1a9c4564dfd899613346f98673927619cc4e34db38ba636ca15ac30304360ad26fdc34102160d7a6fcc53f0b2d37de1108a5519cd37d60f985590b3937ce1f686a49bdf2fac6f74df18472366a6f7c6a9127537b6572822714a937ae1de8ce113da363a6f4c1ad0269379e4a080f1107d3796003800f027604024d9c9b31555378e110895a9bbb2aac4574dcf8e5604d251ec9dd19cd2026332865706b51bd664080e50d7510262048299001a28f41e088090dea1ac43598dcf0d1e0b3c2ac839711c91bd61e08c690d1e0b3c2ac8397145223aa08ac0f701ca1bd408a4409878210245eb4ddb92e20d425d7c97313f12d665d7888090130a641e08399073e06f4204800d147a2f645ac88089ba30cd458644098532003451e83c10116020c00989ed1486)) (q (ReplayFast.packedGroup 6 0x25a603580ac915b19644b4483786ea2b12396c0651abe052c062803104f9136632b8c2680f32a0c396866d0ce220dc03c8c4d18fa22da03cc13300f22a0c3968671106e22b426c856d14ea346445486590cb622bc6f988b489b315b453a83a30fe21a7c5208d610c4a187c1f68a23114613641d6884a915b22b45ba48378cd620dc4a34b4d8ace368a41bc66b00f21cb4579837115b209446cd88d50cde25446cc883712be248432c865b1be520de41083a3075a365c433472d9506196432d88370e5a313456c866d11d2256c4a180f118162d34398853f0da62c4448e85210ada165c26e8be78d662582396c837150601e432c865b0e5a2bcc3388b75115e302c39886d315a610fc45a8b11115214842ea846115262d8c23e84d318611f4e2e787d30b8d2d2e2e9861f0b911cb603c8251106e2a0c32c865b16962f9c2b6869f0c3e1cb471d8c0b0e621b4c7058db511b5382e32d8c0b0e621b4c03c8a8304a215b4396869f0c3e19643598e0a9c77238471cc6b312892f9e337807911c62f9c71bc6b3129d359635988e2987b18946b24b658c4a173a5a5c66b0cde254403c88370cb2196c4a38c0b0e621b4c6cc895f1622248241bc837169619b45b24b4b906e2b646268a830cda23a41d288d107fa290241bcb4b15e62a0c03c81330ce220dc452856d07660ec41d2869f1096221445186250ab2122c3058dbb18612d2e1d18a8300f219ac0998c3d106e15b4520869f07fa189430f8e291696100c1fe84d916bd38a67148e3587660e9442644d98ab225b4347859d09b2032405e860d0346067c67f8c44987b0e8c2bf882111da0ecc1d883a510ce381445088d516861ff40f8831f0106067c0b381630f2608bc47882d109b2368a541c079150619b43388c3d1c6a250c45b895501e20fcc1b88ac31c6e38e45a6854710c60f2c6854e3987e60dc45618e370746342a71bc00b00061eb271acc3d0ce22a0c03c8e35115a22ca71acc3d0ce238d471c88af01e22d342a3884b079638da71ccc3d150622b403c4e358ce201e45418c3d115a0e8c71a83ed11460eb44258e37831e38ca71ac671141638ce35888b8915b09441f988ac987b19c43368a8300f230f44728955116609445148e2f8ba6380a61ec66d187a38ae35a88e8987b30f432d8e2b18161ad439886d31c6638bc46d4e338cb236d2717ce2f0cde1ad471988e29c5f19c47174e2b8d6a238261ec6710cda2a0c03c83a3187a23a445b83b307620e94431889d11a210241fe8bbb19822f2c1cd87ad0ffa059c117831f1582002261ec6711c5e38ac54183fd187a002c001800d0f72389e1d288c0987b2a0c03c8251026620dc71385d30c3e34dc61e4e339b3201e2718c8e1074a2322717c6b5114938b62a9855b186138ae5418a0b1c4d38a645e83ad109d389e35a8e078d6223aa6dacb1111cd20de337883711c535ce1e58d96991b02b40af8a1a989b19b4337894c987b3234708869f065a15cc329864f1b3e030c3038009046a0a025f3c5d30c3e36d45ba825114161724695840308c62a2c53d48378cde19b45ba894d04a220da5e1c3fd06dd20de1d983a510ba232c1fe883714352a3612680ac950701e43358af315b219bc12889511c2e0dc46cc8921128e03c45418d4312c92a0e2e9832b04fe083c5a2895e868f1ad447640798cd601e41a388830cde19c443c886b07e629041a3887b0cd6220c03c867110d60fcc336887f14161ac44404347868e01e45468671150615b452083f307ee0fd445a88af0fe234244c780ad1152137c290859e950719bc33686570cb625344a58bc315b608842aa893d01e20d34397897f19aa16d45418896951b01e41a3866b0cb2195c32d8ad912be19bc1108951128e381c07886cd08c214841a6843f0e621cbc5f386d312fe25945468cd50b6a14fc54188a0978719bc3368b75129a0fcc4fb8bdf0c4a2c3e004801100261eca1a3cc4d01e219c433680790cb2195c32d8b0f068e2554459895307e60884505834d12ae1cc439786d312fe2a3466a85b50a7e2264541c5f107921a3a1a3c66d189a2f0c61e8b0f0ce22a0c3588346987b03c432c865b1bc630f44314a83961e2f0c62680f10ce201e432c865b1ae638743588b59150630f661e834c9b73004400480130f812c3e5e18c4d01e219ac32c865b12b2219c616877b13562c3c1a64bc39c4e01e46268db91c5619c471483cb0d622f0c540818e9c4f313407880790cb2195c32d8953079608847134e2b81e219b432c86570cb6256c6f183cb1c4d38a66dc8c4d01e201e432c86570cb60f2c3588adb1c3a25745ac8e27869a1cc439786d312fe2a3440285b49b73313407880790cd6196432b865b0796257c110834d1a861cc439789650da625fc6dc8bea989b3134338866d00f224fc4a188af15023896358894495b719bc5ba8a81129d0d1e03c8a8301d2074c56d861f141627dc1f688b51152228c02b83ad068d2b6e074865b123e2d6456d4a83950621926d9c011002600243d64d738cde2dd41f98a0b0d62253a626c66b128d14764b985b680f3147462680790cde21e42b6866d10fe21bc34f861f0d66220228ecc4d00f21474470866f11c615b433688e90d3e18946b988db1a12239a6b9c4610a422a4c606855509a6165a635c4dd1ab528be2908b7e8a3b313451786b30cde19b403c851d1b66) (ReplayFast.packedGroup 6 0x259e45e8e2912cd387625286b69c2f08b413e8311063e02b270ac3b310b9382e00180651aba0c441178df3849a09f26d7c0fd01f61f026aec06501fa35440a281dd0159354603481e902892f060ee8df2951b2f04546836499af168c2228cd70b6d353e2ad8db8820b11140824d3d8a8e2f72611c55b1b452f266118bc89a0f116c42a42b587620ad24b4c04312d1308e1b7820b07312fbe1d9884897ab154c0ce4bcf9bfa06f40cc4bc986de0e6417782588ac7158c6314bab8a8e03d45bb4b7f82f6233a579caf311ca1aac4764af38d6a1ab44ac4adb8442254a56cc4c11845202e01e8041169e202a539c2e107c929ae11c8ca694af11144ee897917562b7a456c2510ba6172a41bc0fb01fa1eca280c0fb01fa1f5203cc3b306a100a601480350901017e03c866d0ce2017c6268ad9108222dc2808a5712a9140602f8c4d0cda19c445b80791082048456c850107e63722280c05f0cda38aa02fc67100f2140402f883714d62dd4414886b0ada148c4568d3b117229cc1bb81f917de167c25584e906521a342184a738ce229ac35988a494d729ac1288a731a9e140441b8a730ada29d469d8079108601e4540c6b3105929ce53585010cde01e441d8a81129e29cc562c3f315071d2c6134a8184a2187c3e94a738cde3592535c83700be14043378079104a21e452bc121179126060b180da88e311c405a8058906f017c2808671106e2dd443588b3130238ca4d2ce450d4526063f8861f0ba634ac5458d9f1c76373432748ad8a4a118403785d514d62d8c24284a9186215cc28a48378a02017c3388079115a20dc54183f31502048472388810d6221ea41bc05f0cde160c090883710de1ad443d48ad907a295c35a882c8cb7089c44c405f80be1404456867100f2196c5ba88290ada148c0fc869f0b3e166c31284ab0a9e30c232dc05f115a140433780790cb60fcc5408a41129e20ec4a5837303f21dac1108bc118860e8c1a48981112d22b602f85010ce201e452b8a73150622b445986b1117238744d24a838cde2b6c358894894e70e8c3b588b30d6222e4505818f07da212c1d688a294af20a441e8a8113a31ac442148ad8a02390402f476b87e60dcc5e08d0a89b300240098e0a80bf140403c805f0ed61364291882d1a761f96359884289b31f943b5805f00f220b429288db11c2239428086b111d6187c71d8c6f11ce088454184d907461e6c34786d31c791f963f2876b00be1ad445649a5916a22a454188ae915b01e441e89530a4a24fc54189188fcb0e9428086710d6a28a445989e511991dae02f85010cde01e4471883b0ed6149c49e89170fca2a0c4a547e587660ec41d287e48ed719bc2c1c76b11c5017e28086710cde160c02f89a511c622b445249a580be160c280867114ae15b434f86250c5227440228121134a371c2a785551861295e2c1805f14e61404337893d1296088452b8445122e1acc6ae4a738a0219c41d983b1074a1f942b6869f0c4a18a445687f1109638b44d2859a915b15b453947e58cde2dd442e8897119615646d083fd09162f7c3058b0e80bf017c473822111ca19bc47185010fca295c47084451c411f9602f88e70442239433788e30a020e8c47087e511b613643cd86d3115a1ac429f88eb0d1e187c71d8c6e8fcb017c472866f11c6387c280405f958a1f942c1867100be1ad4459405f8a0219bc02f86b512a6088452b84451232327c5988a2880bf048428083a307620e9457986b5113223341fe84091796330402f87c095e70ecc12e8e3514ee229c1fe8bc30fa2282c11c871d1b5e2192562c6b5127d27961fe8a0a8fcb19bc3b5c6b51291195e29f8bd480bf1ff407e805f03d2051a2c1c079107201e4337883b0a02195c2b6883f04ba2ed42c1879d09b22dfc419465780f220b435a883c8b0701e4338882904ba0dfc416850113561c74537882b07fa282c1b38d0710851406337866b00f22bcc4228951024239243358af300f22114410866f12a20484280858306e638fc12a89e48b0714043358079108a19bc4a88e170ed6257c1108a57128e11143f245018cd601e4422866f12a22bcc090865706e6140456288828a0319ac03c88450cde25445e7852312b21494490894715e6195c1b9812112be088422284d90f361b4c280858311592f3e579866b00f2211432b83730cde25440908821029a2f3c4418e4700d22dba5e7c66b00f22114579865706e619bc4a881210292251c06e814d0096208432d8bcf12be08841a6872f0da225fc13184d9047224844f28968979f0dcc1f88bce8caf19ac337895100f2211457988ed1aa2220c32b85231c29195e335895f0442385c2bf88ed00f22114337895115e6048432b89471c96111426c8a5715a225fc3e686cd07660ec469e80dd10ce38144508db1881236c2725c66b0cde254450289209c9320dc4414e4786ea09441b247e58fca24823f9c2510fe533560418dfc9303260466a4e458aee02b2721c2510fe60a12720c3f302423722280c6590ebe1b4c2398501009603740a24e3f83ea078c0564e3d8a7e22b268fc5d31a3d38ee2b9869e9c1700443df4df383d202b26dac0090022004c3d24a4d853a293268ec0091a393666545896a984f0dd46134997864e07a44cb4bc98ada2f2263ec64d0192193a613cd7d16be287a541c221088a295e32b865b14ad)))) (q (q (q (ReplayFast.packedGroup 6 0x103c1ea84ed01e2017c1e8840d02663b4435a86b314e61a8c350855f19a2041c26a8a2904ea0e8658d88d284eb15c45ef85051da628645e1827708ce25841bf82750472093431684910bda17a41d0848b02e2001422b895d0b06344448f44d581e213b402f86a30abe33440838505081a04cc76484d50ad2233458dc98d17451356099840d0a0a03c4276805f0d46157c66881071d92282c350861b163623344aa8db91746181439483d70efa135473d891896372f2c1b4836f04ee383c1bf826f163618146098c11180a3b861138edf866e2a9a764c6a10d462f0c5e58edf0a763b241cd4edf94320dfc5e1826f04ee1a8430d86a31dbe0f5c77085791b7206fc32c8ec987420f0c7644ee19636383a76fc6071d921a2c4794a7394e622ca6f4c22715731d4c5534a7387a222e450588b70fe222ac078805f09da37a440586ad0d42383c30780af116a168c33e87c50fa21e7c4d585bf174629ca13bc36906de09dc1bf45838902163424143d58826103c1ea80f100be0f4420681331dba22c42c186b30d422f7c4a7861b161e181426b83d7020e2ae433e4edd80be3b6e4c68e8887ab1ad41ea83d114822044078840d026628a435186a11c2215cc30d8db90c0a136c5a98135020e0f5a5a9c05f0dfe1f3c33e43d786d20dbc1bf827704de19521eac3d1148222cc20783d707aa0f44520881114521a8c3508a0b0aee183c3118955015a02bc5a94ed986fe0da276bc40f01e23a242098dce9dab17b4179862c9d4313bc27f43e583520f92391c4db064e3a8215ac21b056a1c8c5524c2f89863b2a405c505101630bc61f4ed39d360dfc50c4de983623b4a0d4c1a91bd132e65708cdd1cf52d4e74487310dfe1ca43cf833501e2017c09a8359021616fc33185ab19722d4a769c1a9035a3342768c0f11d123b3e0878dce9d9b25b42ab87fe9d97130467989269c1f1a8c35085711c1d0216042819a9d832a2c76049b18a7626c2764c5ed197d112e077844a85270a4c2634ec790ce217c43288631a762172762c7f50b6d31c6469884d1cce2a946388886851b0d0c1468a5a9d872da45524ec180da032a75fc1a1033a020c50847ad88121eb275ec54f162d3aee2d984a709f93ae62228eb7918e0d144f94eb5939e13f203cc0f500f13ace2eb86529d63002c00187be8a3b199428e4ced99da1f12757c35b06ba090c1208a7e9d5b08841a84eab913a102472987ac9bdf037c0688134963f13b46f78ba28bd717ac1cf41d783ae2c7c42f4ea9844229ba584c0e916113a9e65f836e9d4b147c3ee853c8edb1b8c3b684d09d4703a44874ea18c121952741c5d71516288201ac0350875399e3038e8280a301447334dcd8c0a373274fc77912162e4274ec041007e170274dc25106dd3a6629084649d2f25a423f444b8896140a73ac0f5076625ea728c3c507862122308c4ed0c2133c633c8cf08deb03dc37a49c78cda271a725c6791ca1196625584ad0d1d184632c8610807700ec7254e478cf6391a334c67b0cd135f66be8e749c870dc472147f588721fd2396c0030e591cd602f8734921f017c4874aa780be2a9a664c33b199135760018d5c9c9f19ec7274e17801a385a449c67b1125344633b8d10982f017c60b4cd980be33625aec1f716b92e9e1e28ba69cdb0f0c7364e7b8cee39ea56cc04115b138860368e209b1319dc6c44e538782394a663c1f5198d223602f888c93df017c4f7449585de125274ac06904f93a4e072833b0695049e022812701590cfe19f835c9d23074407581349d1f041c5a74e8d8cfe1a04362c65f0d892cd62a88dba962713b4570877308b61df459a8b129d1725bc4bc88be9d130cd46054e1b8022002470d4e878aaa182c3474e858c1630c2741c559079a1a3a101c20304893a0602b8264965b010401d803f165a099213fc6530caa17fc318415d8bae2a2c6b3824d04fd048e091815d01b5359e2eb8a8b1ace02b260fc069029d2c4e3cf8b13183d2d762938b5c9cff112427e4e7d8a462f1221ac435087216f273dc4ed10e939e62d18c38824b049428c4e778ba618c25e6cbcd09722ec417988ee8d8b1b1458c4e759b0a2a2c13e4e738e8a1dea738c6050d1d1dc63058c0c8dbf1b7c3b84a698e8e0ee24bbc21912ed1ff63fe832714d139be02582808a9713bc27881588a673144299854a85a310244088db91ca60b4404484989cdb180c14e82ca974f154c5d34e6b8892140a734c55b0aa613626eac96f1ba9392e333833906762c4435d86db00b9128e2518e4a999303946648c9c9ccf01544c349b393662ac2732c22d04960a02731c1670aa614f2730c2010489287607b844d143a397a4d3c0f7089a397c4d385029cbf03dc6614c9d81ca32725eac3c517a939761d889989cb30e6472c839e981f03946074e5b8ee613f260cc3cd183139660de81709caf047c28b4e558bfe01ea729c1631b4e0042678c23f0b86267422c8cf09ca308fc5f94e45847e244a111c2231c89260607d89809c9f08fc6c44e4d81ea25ea4c0c11b130124ce499845e9c97129c2dc4bd582ce2f52724c4bb011d391e1ad835d0222261a722c44d0b6d390644d8445111d38f637586990b7d2ebe5678445175d38ee22289f89c6736a44af4e2d844e0d42710c5d71c4138ae22282270d992cb659685c29c4313842424e1f8242052c0a480bf13cd) (ReplayFast.packedGroup 6 0x385a58fcb570cf92c6e02f84450cfa1b343e380e501ee27742a08a569617239c444821f10dd29862e585cf0c3e1772517c3d3190d267e0da812a92db06bc446480d83ee38fc579480b8cde2c2a367c66d135e362230bc4c50d9e185a391c09f063e33fa382cdcf12f51bfe1288b4a8a8b089c69045339d9e25ea03bc6b50a6500ee356807700761ad41d888a10766219c299cbdb12b103661158d4680ef00ec206807701b238a220ac5751a51036635980770076036435a83a5119903665138e67074a234a03bc07700760e8c1fe8bcb081a04cc2a286e701b21acc29942779d0e2f7c35189931361036652383fd07361a8c29d81bf136202b44c980d904ee1c8a03bc03b082a01dc01d854507661ad442f45338766219203bc6b30076151403b83b31096219429980f10e691b9e1d88bee8a8b00ec35a86b30a8a1b9c4ab86071832156c2a98db9053a186c2f746e789161b9c63445458a8a0ec444c454589161b9c1d883d68a67041c087885d1a7614ca2a0c5450a8213ec76246bf8cfa1afc58646e78ad22cd22a5c51f101914ce2b687048343068405c819c89ab267c05643d798d2304c2ff889e8743043c39a427581e225e44ee8e8b13e5075e2b9851880c30184117803680771ab401d895f01e209d444181d715e109d602f898d1d59075e356803b00be1ad4093c95912be073449084dd0bae1f2c09341cd80be111433e8a610f8d049e4508227010b2634552403b810a28a404286e700be00ec1fe8b1b1a9900ee09386e700be03c401d80850d461a8435983a10abe13b4206813304ea041c0dd8cd114363102042c03b00be1ad43738085039a075c4aa861f14161a7c1fe855f0a962e8c58f87290dfe24620ebc1cd010a00ec276805f0dce168c33e87c50fa2075c4d583fd1746152a0e6c05f16361b9c04281cd07fa18cc02f817b131a3b4a0e6c3d7010a18cc02f80f10076202c35a86e7024e01dc206813317961a8c7078a0b09aa157c0578905126207440e688631cce22741138aa50e521cc43a0877d0da614cc53188d1020e3b221ebc0850c6600ec276805f0dce168c33e87c50fa2075c4d583fd174605ec63840858d6a254c02f86e7010a0ff458d88ce810b1b9c40a878d09c60274319803b0d6a049c206813317be1a8426a8cb50c3607240e883d71b6a21840dd8c330aaa021201dc1271c6e017c33e812712961ad44a4880d0dce1e3405788f901e2103409987d10f8e26ac36a897918162a945d18ead0456232c01d83fd186e3b2237fcb310efa34ca373c12700ee1b9c3598d908dcf049c5ba867d0dce01dc37f88930fe222d4206813306f603c43e887c7135625e46058aa51d5a2b8445186e1041e21ac1ff84011acd1b9e0938b750dce01dc37f88930fe222d4206813306f603c435186a11416383c2af860f116e32e42d188a90cfa1f143e8879f135616fc7568239167e21aa37fc12716ea3b6c45846e78d6a01dc76641d78d461a842af860f0efa1e7c28586e70b7d049e0eb8a2903ae0ad4078805f0ada290434f860f05f225b42908a2f0a321bfc093867d09be37e4399496d80be19f43e887c7135625e4605866716221b8237fc0f100ee1c1408380450382243c05688b7015e3a9215ac6b312b9075e02f86b5056a254c40888fd01e22d4c37f8e110cfa02bc3e887c70e6626ac4bc853f1d5a302c552822b044e00ec44c8c1903ad1bfe02f8edb11650f560568a4314690ad6319850500ee1ab42bf856d1a7634b435187050c1e188c0e08107008a02b405780f1121e0f5415a83fd1d4a23445d187310dfe3a4409a8ec7039225b2752c0f100be19f43e287d10f8e1e7c4d586d512f210d47568c0b154a04dc115803a856b017c31180ad056a3a9433e8ab71d210f562b68d3b0e0a041c3518c93116a0ff41ea88cf1d221cac5d1496d8ab21ffa1eacd2d0c4615b4430881512da38441ea87ff0aa236d24d7c9af0cf93b3676688b29daf13845634e99815a2d7c31486a08f1b2d7c70747058e0a147a23ac51f08ea1192382ce990a31152e35a88cc8a670cdc362838907160a2c37487050f1a152c2998b2a8d8b1a1434386c49da72e8c6384ecd91262522575c22715d539ae2a28e6a9d4b212c744897114ed364645c8893129d347617c840691470cd419b88a29a1f15cc7524cb5982217fc4ae4c6d836e101a5a6c06d0901160e057805c8aaf2ac465a8c2088230ff41b343d58aae31b215ac96d0ffe1544766861b1a3901de20786ad07aa257c5a686ad07aa0ad445d895f07a217c42c184110d66259430385ff0c0a228403b8da28b071ab41ea868b056a22ec2c1850500be0f4409988671a1e2c6c46a4d0f9ba60e6c1cc8dcb0376368c1b7860b197d0ad62c1810f1dad01de113852f154a01dc398872f11061bfc4bf8e9114da0ad22c1c3d50d5a25441e8858307460ecc1d883a510ce228446a8bbd1ba6368c3058d908b070f5435680f100be257c35a8959169a1a242c14bdb8d66399c4b24b4d81e2017c5a6868f0a7e377a5a6c3d50d5a29cc5528ba3044e23541e188a094e7017c4c643e5844e2a9a15ac963020e3a6a03bc0f10d5a0f544868939103e086c03b82b5154a343c16f873100a61bfc1f245838d5a0f542c186b312ca17fc5a685f112be2f6c49089cd12e719f44b989e88b071814578441382ce182c6d143d58826)) (q (ReplayFast.packedGroup 6 0x17e45f14cd986fe0df4646c3e707312e5e0348c2696b707ac1bb806f0a4a053a541c3ed186d050671f814113d5269606c87468f5b14945ad418183020e7226ac0fb01fa1eb2153c3c713da28e426a407592b601d443f8221054e234419b89a510c628261d68aa6934b01d443f895b054e234419b82210d6a23a402f89311032205c4a18b1b123a19f455387d1075626ac44e834d01e221040f589971956288c74a4601877a0acc0f78b8913da34d2159c42b056610c2153c6b511d20a9c1de8a0905421ad4474881900ea0a9c30089a513da0ef4504831b08520a9c03a86b511d20df44818db30c0a364a504c6b511d20a9c1de881900ea18044d289ed015a057c5c4842b046e0df24d2c3bd065e07bc218842d0fb70f9c1be46018d6a23a4153881903d62ea474a42b793da3232159c32f13d90a9e35a88e9077e1ad44748819054e0cbc35583d512c50a9e74a80750d6a23a42bf83ed085a20641ea87bb07361f6c6b686a10d4602e42f6853b136215e40078233054e180416940758d6a23a42bf8819065601d41d182b3123a175c4d288d1056e218c1db889d1836181c6ba8ed70c9e28e41ea8630856f206435a88e900ea0e8c19589a511a20acc48e80a1056e10b45d48d6b13d92696159891d0bae1ad4474807506560eb41d58863113a306430385530ab6193c6d9861b1d290ace35a88e9150601d41d188b70656256c55787c712f20acc46883ad0756218c44e8d2f1832210429f894301e22b7a159c8190d6a23a45418075074622dc4ad8aaf0f8e27744bc832b1262241440b83810e4a21044d2894301e2111458d89e9193a0acc06c8a68934b206435a88e9065601d41d1872510822a0c45b895b155e1f1c4bc8d8d12851c961bb8bfe856f1ad447483770bae01d4195857f08420adc604872511a20eac44e8c190c0e154c2ad864f0c3a36ca392c6b511d201d41d1832b1ba60e6415082f31b3e36ca15bc8190d6a23a403a83a306562e2443183b7075a227446886071dae1f6c0564075950622dc19a86b511d2256c03a83c907ca22720ffca23134901d676388410d56258c54188b70d6a23a4195895b00be07fc21683ed11a201d44318203931a326a03ac81912c60cac2168a23015e0fb446883f707a20cd412e8931102e250c0e68c0b19b22474394872f021a01b42708ed71d8205fc3928b970be201d44f7889d044e0adc145820283ff360476386ab12c61ad4474857f1032108476681ff10c628d45c441ff82ee28240ff4ecd9d8e210454188b70d6a23a402f81ef1d99360676388410d56258c54188b70d6a23a4195805f10323604766c86301d23b264c6897a9d8f1aac4b186b511d20cac40c83771d8e10a421881f514453b1e54188b712b61ad447483bf0792234444e8ec596ea3ab64b787c7155d32ee1e58d2e95071ad447483710656256c65d842f08620f9c1d188d1066e2a0c5538863044e0f1c44e4cbb8d6a23a44ad8cbb10c62a0e54188410d6a23a41b8832b00be19f43e889ab19363aae75288d099770dc440c80a11976365c468889d07463b826b5c4e1013e175c3298d6b1dad2a0e35a88e915060fcc74a4a838d6a23a45418e949d4b0efc6b84e958d56258a0c1cb89073a0a540c182ce9b8f0ff41e28a1b0d46374c6e3812115ae2f223b4c3070ed1383e3dd83ed0bda1a926e3c1bf0af1302604f80a703fd072e08681cb02691e0e2b6881903f22d746e3859f14461e0c2558e0f1b6515962b28c089a6b0c6c2144cfd886210ac1f889de8e270dd41248e95184d18261ba81191aa2309a300c6010c1236cc2b986a284071c4c1014b098e0202b40418cfd0dd92bf60b38eaa95e70f0456cc39d033d143e56c850e9527074c58444b58ba234d2141c06f0baa0a0a170c515152615cc579425f828604ec28d41a98a762bf204cc02f096a115a00dc10f01e20cd402f87730ef605fc3be89ab0daa37441af8b4f069a04dc09a81a905c22e9400d80b10db2026422d871504bd3a8e02f83370d06268a08dc11b0a352ffe218842903ea27b20aac6830716296c0a9815517fd3a4625584e69cc3242c4bd4e2382ce3afa704c3c507da275c6e98e090d45385e1af835b035a045a073c98f01cd383e3518caf0b12039a6fcc10f1d45373e1d88e2c8ee31dc4444425f84be39826c8c3a306920d4419b80e9117a0f144274d4d843609826a3c6a11a770bc42f74aef8b4611145778aa88ee3180c3b84d338fa21c743e2879f047e308413184591c4534b607889fe9a53043c338822119b619f406f80ed0f8a1f1c0bf877d13ba0d7c11d823f0d761d5c22f850d0cc616d4690ce1d0b6d345e08784ed0f8a1df428687d70fa21b540bf835f161a08ec11f823d03622b6422f80531a2e1d5a66dc671131a2c5234cc69913450f5652183d50d4606fc1cd4c8787be243a638c7290efa33ca620cb150e5e25fc36882210b463704554846b0b6d27c64f8834e986f0e6476a86a0986713843294bdf951e336c5ef4bef904a0e8c1e4882717b70cdc5d1c21b154d2dd619b822707560d225abc9ed1b952d4e14e8397059d0e761e08b89052a0e725a5c367167e2d7a499c0f111c11e661c882f105491d9e31b8aaa8eb3123c24d860c8acb1e64570411189da14242b2876712ea1d64088845f0a1914262768c630a12044449947ff8ad2153c3ff4b358492) (ReplayFast.packedGroup 6 0x89c4fd42c38aa6156c24e428f8092011c67b40438ab2026c006800300160a3c02182d50586123c1e087930ad2166c2ce848b09d2149c080448b98320b521e0c6a91cce2072161c3c105aa0b0c743849c8783368416ac2c30d1e17c4006800300160b5446087ed075637a440a42d58fda0b0c1478043035619c4051809b001a000c005868f0be21f540808815044e231c4008a2d1462149c40e808f0c1a384c2cd86b3174e372c16a857c85870f140d5800d0006002c460828f0086037433883cb0f722634591428f814a028c04d800d0006002c0f681f31d620a3c3dc40438146026c001800b0086124424d8da1011e068c0cd83c502e9010e245887f0ff20f1c0ce80a300160f040d4859d1bfa06ac1a9809b008e010c0228e670d1e12bc16182c714763294218828106f921fe3598c191039122e0d5800d0006002c3f6848b118221fc3dc83a7102a22761138c7490ff122c051809b0006002c1e5868f1c9237f2431c04700860cac1bb827c9033187c547477b843631d2245c09b00061dec3fc83bd0346023c25d848a8ef71acc40e8bd50916181424e43c187821dea40bc42d08560c741be47f1814a028c04d80f513751e361d68e4c895f12bc274454b80920114276854a8f070d4c1bc477b8346067404581670939135602b8aa881db03b466142d587da1fe20d5c00d0016000c3ea87f105aa13543dc803b0fc21e4c0d5838101360cdc7138c27102a1fa437cc221154d1356006800300161e4c1f98bca85ab1fc402380450d5a1fe416a87e106e60daa16ac7f10d5a1fe433581ab008e011416a8d870fd10b56006800b00061f540788337102a08844fe41ab8fe20294051809b03562d22147c03b137506ae022804717862084006800b00060dbc1f386ad0f71039e00982ac80eb035c0d4402580ea255426a88e9004a22741e48e8701ce306c34789610c06303a073c4d511d2205c03a8955004a22742c5887f12b6250c1e4853f0ab2218c07a8bdd129a039c4b186a912c20c94527837319b622da073c81700ea255429184d511d2009444e83c903f22064654856d16ba3832012c025128603d443180dd00ea255440b84d511d207e44ad80e70a460f2c2ac8acd0d1e166c2b38db30bfe1e0a073c95b044e00944a180f510c6037403a8955102e135447481f900be0f2c2ac8acd0d1e06740d185f101ce149c65840e780ea255440b84d511d207e440c85a10b3602f429d81bf015a36cc2be83f5195d03461e8890e804b00944a6894312b6089c26a88e9102e01d44aa80d101ce2d1c48e8ae115fa1dec1bb8a79065626ac6c0834e81cf00944a680e712850346012894d1286256c11389610aca247406880e78a7e26fa068c07512aa205c29389610d52258c26a88e903f2206451880e717be0fd46578db2804b250c40b807512aa148c4ad822709aa23a40fc8783004a03442cd859f0ab213744318465076e39f45f340d180ea255440b84d511d207e440c856f14fa10bc216837306ee0e8c45b8b8310fd00964ad878314821a44319881700ea25542918505055e135447481f910321e342af856f14fa034404f84e30b4209fc2aa8559004a176c1bb8bd0804b241c012809281a30f444ad822709aa23a440b813300be20645b789ed015a22dc45188d105aa27ec1d586830e52243c3a087d907160e2434d80d103560a3c30a86f9022d1e36113807512aa205c26a88e903f220642cd878d0ab22dbc43188b7076e31d2520c81700ea255429184d511d220644b1856d14821e345114783902e01d44aa8523044e1354474805f12c217e435489630f0632c6463891c97cf31d445b4afd80be21fc10d867d137e1f4429f89ab06a20e8c02f868f0be2378c463895a94f3205c26a88e906ee0e8c03a895503f22064218842b13be0c741f5889d07562342498c377077e2ffc215832913d902ae1b980aa8fff1a8435187ff15460e623ffc00f13620e6a3c6c1f714f11356498878d09aa218c1d987fe89ab22741e1881700ea25540f6855909aa068c0ce808b01122bf23ffc94312621e3444e83c300ea255435989611cce181c42088630d1e03d429f87328f1b2f9c1d889430d5a258c4988d9f10c61e3474a88b68f1b01d44aa8d9f10c603d440b88190f1a32c40fb87ff1b661554518895b1c5624726cfc07512aa367c2454e9580be3a364c68e4c9b3f17c440b807512aa017c516895b123a089c4634d8d94e62dd2498c8d11262256c11383a51dbd2f7e24d8bde92632f9c03a8955113a399c431894301ea29cc59149058f8e210602f867c902f205c4a1463185f218c240bc81714e6210401d88e901e2256c4828931183622741138aa507461a3c2f88d9c9263256c539807512aa210401d88e901e2017c4b0867d0f8e2774498868f0be23674113889d1d0e303e6d98bdf0d52258a0bcc97909ee1bac33f8e8d12ea05e4069490592b6205c5398841007623a4078805f0cfa1f1c4ee890512c224c434785f10c063674113889c92630e8c1e48be3113924165398841007623a460d87b5113a0e8c1138aa4902f01d44aa884101e2017c4988905102e14fc2aa854f1b66177c4ad89c512ef25e46ea85031d42303c11589769b030cd419b8eab116d2bde57b850a9aeb01bc09087ad13d638fa69ac3c9084e291c71f407580ea1ac44b04d2f9c7e109a5f1c995044e))) (q (q (ReplayFast.packedGroup 6 0x97e4698a7104bd000e0018cfc9693000c6b94931800624c25a3c0031ae92d0e0018d348283000c0a0418180060602153c003054d180600186008567000c15942b780060ada392c0030e4907fe00181fe8307000c0c14b0980062c22579c00315e52036001880c9683000c5a943d580060f52598c00316ad2cae0018e22873b000c1ce4afd80062f0257cc003169500d6001803495c3000c5ff494d8006253256cc0031d7d2b2e0018e82953f000c6b3415d800605723fec0030ff91fce00187f294b3000c52c4a99800638fa40ac00310292a460018d0a951f000c70847ed80061fb2050c0030141277e00189de8413000c10446f380061bca545c0031b1d2a260018d968c5b000c3164a8580062e222edc0030bb5176600185d89507000c5454a7d8006310a438c00310e11c0600187008877000c21d44978006125a4fac00313e912660018498872f000c1cb448d80061232213c003084d29ee0018b6e818b000c0624a7980062d7a530c0031701290e0018a429447000c5114a4f80062ea250fc003143d28960018bd88ec7000c3b14a11800629f24f6c003153d263e001898e8f77000c50842f380062892177c00313d902b600180ac84bf251447583ed05de293c432800307da330445c8671128a17c45d68a61113e29ec53c895d0c1a003411384bb0f7625ac55188c705e6001c48f8b8908c210ac0d1825f020129ee25b855318cd29e600183ed175a382430681f309761964215842d034616842ce81430ae2277c1be4a6180062f5c634801502ce154c0448ad8949f23ac1f682ef117205dc07a8e95076e227c6328a79129e336c44089cb165e293c2a389571472298253cc3ed13aa1ffc2b98c6894e3234c1df88ea85df23ac1df88eb1b9608dc17782af14ea14ec6094a618006263c5c642ef800608dc4798dcb197e2f0c17781bb1b3627544b586a10ffe15cc3c4868915462e246338de515950bbe00183730822372c4798cbf05de34ba0aac3af02a9293e49a881b06ee210c075801b16ed124e1db8492831f2294425818f117129360748cce948300ec3ea4a3b8bae13845a648199a36146a318c62307ea1a92012c819004916ee2dd8630946316ec5414a2d8b7635aa505c5bb1b8d28162dd8c2893cb16ec76a44b5896a00924ebc9e5004926ee6a9802492d716ec61b496394c20092141c28300492586717802492b7380c01249558b7630d223ac5bb08e9253674c80248dff1bfc01249439aae009213fc5bb04fd247674d802491d32be401248d19cca0092456c8ad004922de2dd8bc88fe71fcc012487f8b763132431cd19004920865268024903b347c01248159b320092408cb9b0049200e6ad8024900331ac01247fb987a00923fccb3100491fc62dd8e008fdb390c01247d38fa600923f4cdbf00491f865a180248f8729c401245cd8b9a00923d4cd6300491e266b080248d4f16ec675462d94f60092315ca85004918a667c80248c4b34e401246219a6e009230fca0b0049186669580248bb72a6401245d9952200922eacc9f0049174e64780248213042401245d196c600922e7cb410049172e54480248b932814012425584aa0092127c24f0049092e125802484a7094c012446188c200922e3c6210049171631480248a97189401244e98c320092128c251004913362e98024893b1754012448b8b76176a233c5d1004911962dd87c284b316ec12c43c18b7618b212dc5bb04b50b0e2e78024851f172401242778b8e00920d5c5cb004902962e28024813716ec31540498c3e0092023c5bb08cd01162dd85d8808716ec232403992d60092006c3ed0d41002e19a8995044e1a9a001c0030016003402187a903560124023809b066a011440e86a90f262d9401280390c061fb440a83b71bd900e605287f900721a3c1e482c2808b02943fc80390089029601c86b3051e2072051c4ed066a0ecc07a8b2a8073003400580030faa14fc04d85df00861ea40d586710ff6200c01c87f10cfa1f1c4bb881481370034001800b04ee028c3e086b50d621fe404d881c8147153c2aa849c81370f0424e800d0016000c13b87d50a6e153c3e086ab0f26152c0518043154214fc3d481ab014a026c19a80f516560e8c1d689d716910f06006800b000609dc3ea853f095612dc2aa87c10782122c3f485d7102a200422280030016003402187a9035619c433e89db0f8e03ac52b87e1041e218a245c0030016003402187a9035619c433e87d11356133440a43c18caa0c94161427784ee208435486ad103a01143fc42c38fda000c005800d00861ea40d58cfb102909de001800b001a010c3d481ab0ce20294051809b051e207435986b10ff220443ea867d0fa226ac72683a3075a0edc5a4878907da09dc4eb428f8006002c00680430f5201143dc83b3035619c474687d4808b2054001800b001a010c3d481ab0ce2306c64887ec808706ac338800d0006002c02187c10d6a1ac435587f9103a1e4c1e5828f004a0f043f0867d0f8e277402282c318361a3c3f688150be2089c5364045814a026c024800d008a126c2ff87b50c3617bc3508d7f07da146c29282a51d220c945c343c1801a000c00580430f821ad43fc87d50d6220740d586710ff6200c01c867d0fa21f1c4d583c10a7e0b0c2ef881501e225da1e0c00d0016000c3ea81ab18361fb440a82d581e2) (ReplayFast.packedGroup 6 0x17c449f805f0d5a25641138b75118e1ca439789190efa25fc536849d1452012430f86190d3e2a0c2af862d05ea0a3c22c8cf30ba90b9e09f893f05ce037407b80f510be179c466893f11ca254c11086270be228a430388990ddb0ec455c462792a608841e2805f11ca1ab44ac803b107a203c494868f0aa6156c6dc867d0f8a1f443e3817f13561c744ee807f12ae2b6444c8821177a38ec05483fd116501fe1ea861b03d21a846bf85ef13020e54151807f0f81179e4728337074a1be44a942e795b624fc09f88e50d5a256401d883d10821f444d589fb164601e41a888b3119a217c1d183b107fa23cc6c188991ba617b46a787b684eb1a8434f864f18fa071452182eb14f2101a09fc27510f604fc49f80f100be19f43e889ab0bce0b9c21245e784ea2b6c43d44258fa226ac3e384251ba90b9e2f884cb12a509d609f893f00be09d419582e711662d241b8885f1d4a080c46642e781e2017c173867c8b0704a40e081b50859142e65f839e869f0bbc1cd42e78656203c47e89290f8a1f443e389ab12f227ec4bd820f0746254c11388991836181c29f82cb12ee140c58c82890b4a11142d889191a62179a13ac13f127e017c4ab82e71166350c1a783d107ee288c1fa83ed1db6233405789df066a03c402f880f11fa24a41d183ab075a226442f89530cfa1f143e887c702fe26ac13a89fb1cbe11141078eaf12322c2424e806d11a10d3e02f834f12921a8c2af8b1f0fad0d3e078805f131a25ec1d189fb041e097409986a10d4615dc2b989df069e10b43138c091b722b045a6434f866a03c402f880f11fa24a41d1842d0392254c33e87d10f8e26ac36a897913ba3a2c4fd8e5f163a04d475c8219021e042c4a486bb03fe1b6c2c142e792ae04fc49f82e71a860fcc1a7837100be10a41d1898d18150d3e1b8895713be350c53a81c3141d0b9e1b88337119a088e1df83e7073208dc0018d7105ce1bca09fc83d0dda21ec1bb822312ae04fc4ef834f116604745078d3e869f04fc18e889913be078c49888cd07560ca41118377127e017c1a782f307963a3442f413f8446255c1bb893f19762e0442f88cd15c20cdc09f88b31c9a1ca4397817f12fe0d3c2858b2f085e226454c878915ca254a285c37700be0f441ad8239144601a413e820f154d0d3e6a18956827f2e04466833706ee32ec42f8ae1127e03d41118957027e10bc1f98d42827f0ddc02f8a9913d609340838121027e09f44a4820f09da0d3c394877d0a16157c53a8d4284470ddc49f832b16ae2d7c45982230e96268421788e9151a02b40a08121027e09344a489e304fa175c10789531b522462111c37706562e1c5c088cd066e32ec42f80f514f601a44a18a2d1232254c2d1844504452e1e5b1842907de2a625c0c3bf0e492df6474806914f52d9653d842e96bf0ddc1958cbb10be2b8474a893e95c30e8c1d68ae111992d5e49f832b1976217c1bb805f158a22cc6b68a990412294e1d18e8c920f0edc71646ed907a24fc02f880f12521bb44ab8adb14a6241c4a484ed12a62d5c33e84690bb61f143e8817f0e3a2d945af88b310be0f2c3b54b65866a2874054490792a635b454c81ff065e2dbc4598adb127e2d5c2ed8525120e138404c8b6496df0dcc5f84b6580be34cc33e4a5380be294c33e4b6386e610ac218832f14f5294e4a98959127e1f1c4ee87d113562b6c5ab880f11fa24a45af885f14a617c42ff8605042616e42da8d9d1b72008422485a501ca14bc4ba4b5f8fa226ac3e38adb01ea124c6ea88990a7e306a529c7c713ba1f444d587c515b60f2c6c9868f0a7e154c6ea8db901ee13e452988cd16ea3a8c44c85a3064a12d2529c3cb1b261a3c2a98db9107a103452987d10e3a1f140bf846915b6203c49482b305420dcc15b88b3065e02a425a4b5780be246422288c70cfa1b342f887c701ea25e44ee885f09f20f2c75a46ed95b618cc41e893f00be1aa44ac86ed0fa219f2376c40d13561c745ab88cd066e2ad41a683491132037407a83a310be1dac5298acd11661bb46dc8553033a2ce40b08a608ddb09743018b5d1446020c3768233179d2d76216881105fa2aaa5abc40d07da0efc3b588b313f6037407a885f14a62b345ea8db9146220425a9c3071a992d3644c822712a52bf61e8810711192bbe1ba88e895b30ec45f1428386ea094414147b7881236bc59c8ad91486057c1cc829501591d466ae865b823a02b2172c3750c1235e46138afd013a3352111c3a30792196c4f8405b875a0d3a02ac9ab16e9014e5ac8881126a206c02a8d0900a5015644085a316b224d440d805513f63104394872f02fe1b444bf8223015101564408b59126a206c072805500b61de439482e50e5d015611f85a3066a017c689844515de16dc02a87950f3a05fc3cf871d1722393c55581ad05b21edc70b405b81ee220411f85a316b22d34368897f0de22aac52a8ce70b6e392c15880b30bc2129402d86db0ea217f25a6c05f0ecb1f3433e40a9847e0cd402f835f172206b45558a5505b202cc05442e5910205fc5c8879f1c960b9411f833500be0d7c0d685a316b224d440d89090da225fc5558a5519ce16dc27c80b30bc212944d187650c2d014e11f85a3066a017c0788c1713f637045be810f021a1ca4397845d0f3e1b443ad8d5514aa014c3654b4b86522d52538c1bb1d4d)) (q (ReplayFast.packedGroup 6 0x943624541804a15024bac02512e91db6012876c91bb009446e4051804a01423fac0250fe92b260128e468c23009430848bf804a22fa560c0251a4d2af60128c24930f00944c344f3804a13ca554c02518f10f7601283dc83b300940ec4a97804a3162546c02518fd1ae601286b88913009424446cb804a1b2a374c0250dd11b9601286e48dc7009437146c7804a1b1a53fc02514fd1b6601286d882fb00940be49fd81e227f2527c4d70b2128a61a4835114170cdc5054a0d8cd62bec7224a0b919203d442649c190b6302c41140a7814e2fe24dac6ad181923de0758cd30cf9203e4078b628bd7137c23f4189831200ac25d810111ee17ac00849a1904e00ec444498f8aaa148c28a498183ce02b24bbc4df03f601fa4abc4610a4211f249cc4e3144524d62ca80c70b2524b62aa8c929253134c347492789ba1952254c5551789120e242848309520022491c5550d3d24660568a110b8e194a488c52703f21642172c3af05c9142633d850891bb19e475748cd8cee2c4a25fc4bf1635224633b895690af17e46f4483586ee24a2410c3771231203e1b98820901b0dcc5c348018cee21d23a6c6770cf917462fc8aea872f175c1cb45a186ee23322cfc525101d16760fa8b4a8b370dcc5a3400386e2000a2a2c3b10a8915fe04f880c8a5315fc294452d8afe14b22aec57f0ab9139e2bf84e689d715fc27544e58afe13922bdc57f0af515e62bf857880ff167c03f45998b3201fa2cbc59d00fd16562cd807e8b27165c03f45918b4201fa0fbc1f700fd07ee0fd807e83c3078403f41e583ca01fa0f3c1e700fd159e2b3807e8aa3154403f454f8a9e01fa0fcc1f900fd163e2c7807e8a47148c03f45218a4201fa293c52700fd16362c6807e8b13164c03f45878b2201fa2b8c59500fd138e271807e89bf137c03f44dd89ba01fa2b7c58900fd15b62b7807e8ad715c403f45698ad601fa2acc56900fd15562b6807e89af135c03f44d38aaa01fa262c4d300fd07b60f6807e83e307c403f44c38ab201fa260c58700fd07ce0f9807e8847293c6b68a84804b248c25f8911098a017c260807f004a23742118467126a1aa449c8789131e1d3429f85550a9e156426188570a962f7434f856d124d0096260807f0d5a1acc49c8935100200942ff86050985108e26284bf1222130403f892300be108c49a86a912721e244c7874d0a7e15542ac885717ba249c2a784c308c217423a6cc7b1069108e26284bf1222130403f89230846017c26e858b0e9a171c4c78891098615543028d931836215c6f588c581ea22ae212867c9123153c6508835963e30ba3a6c4dd0ca61934508860503ce130c2a7856b18c1162e2748a968987004c00880090e99130635a84c311b9108e211807f0b161302382c3bf06561c922c5c42300fe131425f891109871ac449a85db0d5624e2260c6b511b9108e26084230d5a2372211c4c1097e2444261805f0b1620d438288ab08460cd429089271246043c078873d09da0f441ef8cd10d5223140e48935077e1fb6195842c8e0b12fc48884c510be1fb2211c4c10b1620d426284bf1222127445584230d5224d426e832b1d7a1682211c335098a12fc488849d0392079c4c781f313be093c42b80e91246108c38283b7075a224451c88c48e0b12fc48884c50e0a3b4408385c9124d108e0e483a30846340459247ed8d5224d22c5c4c5097e244424e852700de0ddc0fc858b0fda22ac4da814f1262224408380dd118a0eac643486388c206aa260c4bf1222248c49c84c50986017c33e87c50efa218c76544bf80be19f43e7875f098212fc496846f088a248a4acc7791876392a262c4c50b4624b24abcb1f10e91c6e38d8b52898b017c4d784c492a70edc4ca439786560e5a262c4c1098a16f24a4c1671b85250e554846b184124fe18f8311015924a654c824d159227aa48ccb7d00711eee6b681fe834306843dd819c91fb0ff44b548e986ea239608c8a1891a3175c6b442cd957a0b32466c1f5183d22ce0fa8a22913312743f6c06f0fd921ee1ba86ff102a01bc231485f84a20dc459f8a7b11d120f66b680ac872f0ddc59b42bd872e1c0415e815f15e520865c381e31421203e230811a8f83270433e462d80921a7a2f3c4cd051d088e1b882228bab13a42f742e7899a0cac2ff84e90c9d0b96146815485a32a640a6413f827204dc0e78a7e80ff04fc47282e710f601fc16882e5145217c430388991bd2254a172c13f05ce21ec03f82d1127e239401d883d07660e941d8885f119a22642048daf0bcd0b4649f88e5007620f42ea868f0a7e26fc4a482e507660e941d8885f119a0b4444c45d5927e017c47289530cfa1f4421289ab044e2c8c506889885cb24fc02f88e50d5a256401d883d16020cd419b88b3119a0ff456b42d1878610242a9855b13020b94168407f85ce21ec49f813f11ca1ab44ac803b107a037407a885f0baa18b41e6868f0aa6156c6dc807f14510b9611787c080ff186c649807f0d4217bc0e282e505e2101a316c93f01ea217c02f88e50d5a256401d883d1132254c31687b7131a089c1d88a6f0a8a233450588b28f6f012426682748c5b089c1d889570bf22ae22eac93f01ea217c06e82e710f604fc47289530baa23342f388990be2189e1d88de88bcf0f14301860b1b721a2459545d58baa22643038a288bab) (q (ReplayFast.packedGroup 6 0x19c4251823f1562141c2d188608947097453b87c713ba25e43e8871d13561f143be83350fc621443388861114e2c5464b885b09da287407285e50d3217842518e7e8d3305fc11d85a70d320d6a2f0c6710222261446387b10d5217822f2c67f0bca1baa5dbc6ad109d2e7618b8a9896830674015819e96430efc6f5832514722a6421645e18bc21852283c35f0a0e38f2579c86d105622f4469884d065632ea256cb7f109912060fc842e88270dc40018bc103ce277c214439d86e20cac5e08428857b0dc41288d9a830702f405b8480830311244ba408b85de10b2013c3bb0812009c248849b1ca61e4c04486031681009e1dd8b57057a060c0c080271b46059c5798083069d009e204808b033e058c0af8793006237d401382d3052a12b406580ac83072d5c15e83bb1b620e7420981829437017c59042a78c66207c153805f143601dc47683cb128e1a3c29f84c312be12fc33e8221044e1f1c44189cb12f232ec5ce8ade94370a9c2f8860712be2284113805f118e251a153cbf9128e257c02f82a71142089c50d888316920cac65d88bb1a5a211250dca1b0bfe0f2c4af82a71142089c02f89470f6a130c24d84910cfa1f143e8842502fe26ac38e80f716ea302c46a832f16bd0a9e4908a1b0bfe0f2c4af832517fe251c29f805f0cfa1f143e8817f0f3e1c7460784e1054e235419b89a71816220c2eb8cbb0c9e21142f68bb713f9302e4908a1b0bfe0f2c4af84b50c66207c1108ae10152302a607ca1b0bfe0c9425a83cb12be18cc56386511106183c5708e4b1817211440688ba97ff286c3da83cb17f301dc4764bf189ba2e9e0f685270b21286e5ab8c1911422e9c4418bf914360f147388da2974f2d5c60c88a112be089c5f88b5700be257c1e2868f0be218146d1867d03421f4406e89ab0995286e5ab88a117f20f1403b81670d1e23b450d87050c0206842108189174d2fe64af822717e323545f3c33707562a9a5abc55318452bc61e88b9080ef01dc5784b1793be0ca40af834e8c6b116c2d184450f8a1f1c3e7877d0f3e27743af8e7b169e36242de89bd016a11bc0d782e314ca18d430b4a178f5a04842bf89e693d3093c50b4997888a16cc4f485b9192a198c2d3801f01c613f436485430a921222366c97913ba13f428184ef09e203cc27c821712e9048e08c80fb1aa2048c0564487804600841a8432781fa03ec3c9407792be0c9c44186b5128e00ec42280771242149c24340778d6a251c02f84450cfa1f443e389ab12f2277436686ed1142181c03b868f10ce0f0c07a8b2302f51bb611383b11a911b3629f8e0501ea140a243c94709ba175c03787cb090e228421f82270d9a164403f84d30a9e2c5c22b8a830066070c0a346cd83da219c07a86cc864f257c110890512de3aa446a832700f2251a193c6b510ce38141e280770d1e22842f886ec841317c44a2894717ce097445783a3064e232471883ad075635b442d8895150a32ac1048b5714460df463e899709150c9e1d1868f07aa0c9c47083ed16ae1a82193c3a307620ecc44a885b064e156c2a9808310a60b3a5f3c8af128e256474f860f18b9135611c8276817f232405f84d480ab01543e844d589aa38e25f1c6ab128d135635a83a5066e1354356894689ab13545f18876817f23241d28337017e22541f28940817f2f9c35689470d6a38e4190860717e202fc32886a109c629e205fc9470c0e0c844938043122a017c30786230c362f5c4a085a317f21f2c604893d151e2c7c2aa8475013a165c6c5812106c20d8c05f8839166a2fb45204bf19c72181c5f386b50642249c48a86ad128e103402f8bf10c1e188c30d8bd71282168c5fc8bff0aaa24f4604c74d08b633b25ffc6a318da165a5fcc4d709c601ec05685590a7a06f43514bf19c72181c5f386b506421ab44a3840d0ca2135c34f86a10ab215ac03d8c89080d2f9e4648877074a0cdc5f1c6f912812f7e08e814483e307c40564bcf8a422f3a5ecc2ef0731194e0ef83eb08591356266861f0c5a18642ac8653150613525ebc54f09a601ea5e8c1e70ada01fa5e7c4dd0aaa25dc318898100fd2f2e1968a2c97930bac65742678fa21f1c38e89dd197a099a255c0af11b9076e2ca84ab00fd05f60ed817c978329ec0fd8002977b118c0524bad880a2ea62b586a2958f0c845634b9b85a60b2c05c8b25836e2c925c4c5210b252e1e512865096fb079c0fd80ac96c7181472a4b5f877e1ed42ae82a1056d2d5e4a0866d0c1e26bc725448589ba12125a6c5f10c0e39e444a44d589ae138c056807b0c3a17fc327421d89c601fa108c23f00ae13547408211043a0bfc1828a7e96970ef45a3c1f308592cfe271857116c92cde271865096570eac464455183e615442cb4b2585e202b2493c5d7124d2c7e2aa86a2963b01b414046538ad61a7454186528343059c0d04b1b8a9e134c4da4b1382420dcc0fc814d00d629ec56e4b098a7615ea48cc1fb03ce2462575c4a10bf92b864a388ab92ca2b84450860712be017c078822111552b86078821b00be19f44fe87c7084a199456dc9dd0be230e44af49a98536180c16542e58c063a120ecc05f066e0d2c394817f18ee16045868ed113520f6c05881d8804b0094172413f804a04fa054c025015105e6012817882230094088401b804a006a2f9c0250be5055601281548d8b) (ReplayFast.packedGroup 6 0x47423b809908ae167424784b1184e15f42cc4279802e09ac2cd85d7008e149c23f84df184e05544a342718062251435881f907b109ae00a826d04f2005c1ba826b04e200c40168045158a251c35581f90902053c53d8b3f16a909c600a826d04f2005c1ba87d5045a2acc0228ac5128e1aac0fc848114f62d24271880b0b3909ae1ba811915ea27ac1b28a031532251c0a686ab0056055210ec3f306ea1a8c217857903f1064e0fc8481043a29ea0bec9eb05a1054e1ba89eb1532051202dc33700b500ae53d8329002a27ac54c837500560514018839d167e2d541628193101500ae00a837504d601a453d8364802b054c015801502fa1aa44a7417d82a6196c410837504e2055e0a686ab0a450556354894482a700ac00a865b10420dd4138814d158a25444b286b10a4500ae32d882106ea09c40a280dd00060e8c5628017065610bc46883e70056248446a895f066e168c4a3844513e229f46db402b8d560dd4562865b00061fcc124882104e205340a28015065610bc53d8523167e20dc5aa802b02f9005632d882106ea09c40a280dd0fe608e45628017106a22640aa8015124234444af4015802a28b41ba865b104220d444c836907ce055c4698153123d05f63a283c90125055e55d8015945a196c00183750fe620841388145029a20d41b4841b14f609241268d5d032603ec2ce8b3f0029054e3f9823902aa005c32d882106ea09c40a280dd1a22218434180170fe608e41ba88210cb609c40018145106a0da40aa84ed0d261c243a180dd145a29ec05783d107461034099828d0cca10e42d585a91576296c1c5815702a605f414583c9113d05f640d86e50dc6320c38f870d0a9205f4148469388b619dc3c087a310021a4c2e14abb84e20dd432d8003158a20840a2814d106a0da420d8a7b0a0a2cfc5aa802b14fa202e0498745897211aa146c4ed0cee202c3d083370dd5055613883750cb6000c00b8ac50fe620840a2883511320da453d80af07ce0f441248239074624544a388f5100e1404464885b12820cdc2d18d890f4e1e8453e874513ba22546d2828d02a928b61ba865b104220d444c82710006005c1b4841b050e2536319804484e31fcc32d837500d209c45b2489980de149c0a64835802e196c0018ac506ea20d444c842f0656302a44cca7b083628b460548358a0a208432d8375106a29ec0348529029920d656a88218fe61f4e12687d28fe7196c0018375129a277c20d836c8fa704741b1874b0159196e5ce88348bb30dd42178d5913bd159654c83750b42196c0a444e580d229ec50f436b8a6e15e2012c3ab1609005e1ba82510fe6005c012827c802f005c012c0690bb1005e2ec80af041e09441ba8aef15660f441f98017045a1fcc41082bd11320dac48f88d312ba253c4a2889f066e0eac65d802510ca03dc50a8d4086d732ec2b2401784a20dd45598aef07e60dac08c83d10bb207d404f80af041e1fcc41082bd1132308c00b8031005a08bc478814f0fa618bc248849b09ca2aec2c3819b004a159661286a910ce24844a88947114203d42b240259036242448f88d312ba253c4b28945113e219419b8d411ce600923e9c2510fa53096354895e9847126431787d298171ac45dfc6ab12c925361ba827d106a01a45b246ed83ee079405646998a462c7c34f8935177e1652313c2af079d141e02f881b0d5a1ad44b2895d1816251401d86271086149c291891f129e111433e84ed0fa21f1c31a87c1135625e44ee80dd01ea13f437688650a7e227c28381ed1672067434788b9129a05841eb46278c4e21941d980f51846141c45c8c0b0d5a259402f867d0fa21ccc4d5853f16461a3c46983d707fa1a62611c62710ca03d44ae805f131a373a60fc65909be183405685e90ad61a7a313cc0b12ba1ab44b286b509862514347803b0be2210c0f685950ab2189c1eb4c0f89be02b2605cc0b181e219407a8944981f0e8c4ae83cd078a227c77088d29817257402f898d1646373c46983c3113d2ffe49a859517831a7c3518bbf94f2290c17c8c6c976f134c2a78c66974b15545798a79163d2bce0fb84df00fd2b4e26f859090c705fc5c846998d5a259435a85590d31141e756889f06a61ab435a8965128a39d443283cd09861a3c2838559082a36ec3568965081a1a6468e869e8d331ab435189648497092c43145e58a4614622f0c5210b91141e65a854507ad128e2cb859509ba14aa235c48f09ae165c0e2857c80470444411810f14ee1f143e887c702fe1df44d586d512f222341f183e110b60cd4087867109da2b4c0788b4f13f604dc09a8023174a11ac05886d887b3149c5df41118222211c53b87d1135604cc35586a910ca2edc20681f90e0a0ddc1958af308620f244248b7510c1044608886a910c9044653b87c502fe0f644f7823b1722216c25186ab02222edc53b87c502fe223408984ed04ba1f444d5833510a207e460d8861114e21243bc8a1d16ea0e8c564884d015e0bbc283842c822313b453b87c712f21f143be87e310a21aac338853f09a6153c5bb84fd10b203dc2ef8861088a112408843d990b6097453b87d10e3a1f143be86ab07a20f641ef884f109a07e41df842d05fa1aa44328b210d2e318c1ac82608a0f0bf453b87d1077e1c743e2879f0d1e218432086491c960422251ca770f8a1e7c0bf87c7066a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ee457a8be11c3e09341288525008600aa016c12106ea01940a2802d013e279a016c00306ea04846ae884f000604841ba80650296238407a8525028a00945598add13ce0944062857f0172286445e833711c2236c47385a3088a27c41078227006e222401c845280570dd470f85230242048c06d8d8b037a14ec5848a1902e50096012812100060dd401588bd15ae28641fc83fb11da02b4034857f02ad00ae0128375024228040018381075638a444480451c161ee2012c3a506ea04845008025144e38d40228e0b118100961d9837502422b5c1fd83f9015a01a450c857f028a00943568866804b0dd40908a010d5a0c9a00ac00311c600541d8819706ea000c4718015074a232c50c811d004a23a43d98c2707fa0e8c44b8bbb146e02041178e1505a620dc4a48a59096e2c3a012c015032e000c47183750492104414388cb074e225a00ac1970006238c1ba894b002a10fc0128249172e1044465802b0b4600b404d8d7c805b252c0158375032e0094124841111960a1c44b828b129d00ae0128249032e0dd46c2800311c621ec71b4025802a065c00188e306ea00944f08b97006a35f471b4025802a009421d802f032e2e5c128802b055e309c030802d04e625344a781970006238c0a9828d10ba07b427180ca80c3065c613809d002a009401a837502ba09e2012c25100560abc00a819706ea001408c88e5043a283c030893d08aa0574012894e80c3001401582af046900ae00a843f1296065c00188e306ea225c01588e513c2309c4658251063e168c03080390137083c5684061800a115a01cc4910966021c166402b802a00d444b8197172e09e41ba8321007223441684015832e0dd4134826b129e13342eb82c5112e026c00a826d045e27843d94015832e026c0cb86910006238c1ba801502a62e5c3d9885d005620dc0448061040d0b460cb809b06421a4400188e306ea181c00a8153172e1ecc42e802b0ffa0f3467f409b845a026a162c26904d6253c2eb894b099a0aae48b822705232ebc49e428b866e37b2143c19706ea27845cb8c271b0a2fb459a87b2843b08740cb4269832e1a4400188e306ea09a4613809d00d20a2c0168b351aee00543d9402d832e309c0168197184e0274135894f150601a41ba89d8805b01a404e800311c60dd4359894f15060a1c016828d80061ad4471428b88c6172a134c26904f3253c135c0031ac909a60cb8375184e2be451d804704a1087641b8608840f0dd43a841978006238c356895082a7010c0a986b502fb148c254415382fa0ecc0a980f5127905f633683750cca0cdc4658411047205f42df879f03271f14567417d8c1e360a0a9c34b028325bc049c7c7159d005600a8c2700ed01161ba8ab3049a048a00ac11906ea01a403b88e5002a2b3c3e889ab01ba03ec59184ac802f000c1ba88db002e0464022888f0d5a1ad43598077123e309c303832109c60da4328869d0d79011600b81190006236c1ba891b0d5a24841b486e1008900ae1888df2802f000c46d80170d66247a00bc00311b600ac0498785002e026e389832d184d024e015800311b6246c00b837500ca024c447832104fa0934336867d0fa226ac0a089170472168c3e2879f0b7e183c3be8915049a026c083836317d2298a04dc00311b60dd404d41418006236c1ba8121122a026e6ae8a1910aa24ec46140938006236c3368375008a1b8456e8369122e041c48a867d0f8a1df4631855f0d79011611383b1154d00ae00188db0056083c13680930f0a08bc0224093841e000c46d822d008b223c1d8801706ea0d9c3708aa680570dd400188db005601a4196828714421e1435a802d865a07dc271802c8057000c46d8c27002f1ab44904015828a1ad40fb400389ca0dd40a98ab302a60dd414589df002a024c0be81190006050400b803104f1005e0498375029e07ac015800302fa041c0a98017002a083c0228397158a064a022c0930b420dd40a781eb0aca00540be8119028200d40018017008e054c14589df050a011423f84eb091e12442468171045e08741f7809b05f60aac1df834e8283054c1ba828b13be0a140a085d704d2000a0a0c15306ea0a2c4ef8015002e2b140158003012605f408c8107041e05040a781eb0327064c35589508327064c3558e328327248442a856319ba2eaa0a0ccbb16e5000e049815306ea0a2c4ef8285002e07e40018045158a064c240857d0a6e29ec271859080070dd400a809303f2053c0be811916e60dd40fc814f0bb2000c53d819715a5024e103814102a60dd414589df002a001c116826b072e2b142948481167e29ec5aa87451976024a135c15306ea0a2c4ef8285002e0114293826995860fcc6054025919621744a5889701ea0092103c14102a60dd414589df050a005c00a820716ca00b423d852909c60112103c14106ea005453e823482a71f4c0a9402d805a23c20a9c375049a2a6453e8153002a0dd4018826904da2762015c37504d6278c54c8207051a1f5408c814d140600ac14883648057251c35489450d56148c0154291802a09a41ba842e851b09ac4f1801506ea00c40a9811d13be02b414283630e95081e00a8375040e28844ef828b87e20db213cc4970d5608743c942718d5225720bec37502f9009619b802484d70dd400a826b0b36175c13889450d6207e444c852704f2) (ReplayFast.packedGroup 6 0xac4448cbb11360734413436d8d6200ac4448079110a22544e58aaf0fa226ac1b4ce4d1d12212465d882686cf01e4442867106ca21a476488950056222406e80f501e221245ad8826861f1484187436580f222145c1889a861f155458f897714450b5e0158889039207cc09a80eb10910a4e29d81bf0af108765be85950b2215ac60742018c66272c2eb864e834f05fc19a8a1b13de06b437286c70e3e1aec06c8292814726f44dd4095889e008400e81388057225435688a10d66227c35a802b110e10344d080951092028c03c888507463a52079c61b0bde0e4435040a38056221c35a86b30d5a227c450840d1342025442480a30a7e153c2698c07125a2f7444b40a386ca07dc1ea4095878a0d9a015c079110a00ac3a787c9155d00ae35a80a305fa00ac29f854f09a6130c60386ad11420254359889f07ae186c26e8650812b22541c083a90bbe212403c888507a601e4442833d0ce2222c3f5889b1c8219f43e287c702fe1d044bc89dd06b613f428182d70cbe13c407984f907120804390402b843a028c359889f113602541eb8559112a18b43488079110a103433887eb13421a6444b80470cfa1f1431a817f111e28bc0158868812b227c44d869100f222141e9833d07021034338888b0fd61a3c1d18895079e00ec4d08bf1111e39045c18cc90cfa2a9c43487c50456086406c87b702fe1e7c36187270b4618d46aa835d0dee0c3c04a8116814701e444283d3067a0e04206867111161fac35a86b30d5a227c45088950076268405183a3082e0724346889b06d20f5c1e78bf1111e39045c18cc90cfa2a9c43487c5045608643db817f0d8618d41ae86f7034e045a1b4c8a1113610344d08079110a19c43f58559007218b434c84dd112e0b4444740a3881a01e444286ad114222544d086b3113e1ad41e9838106ce21241d4841703920d9429f854f09a6301c49680a3112d0d9e26181ed06cb1a3c1eb8559007218fc34f42fb80f2221465d82fa86c701e466d88848683288c57f431181ba01e444282fb90d2336c44d4263879607ac1bb86ab1142338417940198032007c13142a986820aa2168c6350e99071e2b581c6859b19c4162c9af04db19c44d64079912a01e41368373104e03c41b8886910821f444d5889b17260a366ce828b8be21092143c6ab11410a0e354889e84d710ac1358428805b13b4293809f00d600b44be814e84e707e42938b13085610c41f983f114f603245798dad0b2109b603c826d07e60f9c450888704e60e8c335889500f20cdc1e5884901ea2c02139c07904da0fbc1f883f311421aa4355889f16fa2844218426d912a09b4141884901ea09ca141c3cb00f109ce02f826d074609cc4438279866e2c02139c3bf00f109b603c8429152210ac45086a90d56227c135c1e714210196128849d00c909a625284a108e5092e2ee8bbc82af0fcc58f8b51077a2a44479837314e1054e3188b7d0b2d01e644a815313422224359889f0d6a055c12e805f1bd6092c4478bf1109219f44b880788497055c44d825d1bd62224359889f0d5a01dc02f8baf0cfa275c3e88887040f26ac75441b784722fcc128415782ae268444a4157913621a41ba8889036e223c103825102ad081e4448207043908d61a48d491a1a0ce419d84871c39081e43480150a0a011c0db888f00de0dd44448c271af202740148206836f21a400a8375036e222412586cf047208d2125c37504a208d6208821d8d5a22820dbc8691112017c3f58887144e225435689a111420054282889b036e223c231867d0c6a1bfc103c6b3113d06de4d08015066e13b450e805f11161fac33e8aa70f8a1f443e3820f043226ac4bc89dd05063a4c2d186c913461a1c342848908923aea0dac3fd116d065e26e859282bb127412541578d5a1acc4508af9113d054e444853f00be1ad426188490dce03d46ef414b847e286a0a2c01b1621048e6bd8a1882372f2c53d409b8136260421740b98bbe25d204dc1fb085d01c61b88365085e267c0fd81b5000a003c11a827d02ba01c203ec5690b2d01961b883f114f6277c59e40619816104a022cbab01ea2852014c5d715062a7c056802913b100ae2eb802a8053138401440398ab2153c2cb403192b60124233802f88c60b0a016c0ad12d207dc2f5814d08b23a3a015c06f0a4e1212012c3870cc20e3200ac0150d6a009200ac02b002a04841ba852315660934128802d13ce02b444c81c500862f12016c06903ee0532015cad7002900960178003002a00c4291802b01ba0dd40908a01004a1ee4470805f005a236c07e884f006b11144ed4031800600541ba8121140200943dc802d15ae1cb4128804315d900b61ba80650f5a00ac292803102422b7400183750e5a03140db824d11a202b447586b103ed009600a802b01ba000c02f88d70fee0094090837515ea03ec11c8251109e2384016806f0f5a149450b81c913ce046c50c80af03ee116445e854711ce168c2e087a70f4226ac385897900b639ac113822b043201f2016c003002a00ac47080fb109e0dd457a8251049a08e45f080cd11ae1fdc090813304ba236c0218aed0a3e148c0e280ad015e00b4473402f8006239a016c05f088a2ba42d187730eee1e7c377897f0b7e27e42d98da50d622994113821901b21aec3d786db15d60164239402b86ea04845008003005a)) (q (ReplayFast.packedGroup 6 0x87c2348633060e17e457285dd165202e40ad8108827f001409d88e110ee086c02f8469128204fc4a285dd060e17e433e89c7194e1f443e387cd04721c744ee870f04ee2ca405c815b8c1e11b431d413f843618045f388c88277238409d8b49115d04ee4a0813b1b1a232209dc13b0aa6156c03d84c3079604fc7078be2827704ec1bb8839066a017c1e5880711ea1a3c2f88941044e363433e88c90fa21f1c3e489ab13ba0d3407680b90b6a2c5c06e80df0886197433185a70b4a06844c28ac116c61e2c4a286b102ee07cc5a5854d034606741778151017a14d42af859682770f2c5458ce11446251c35581f308620cac0aa40b9844e16e203cc8bf00cd00160028895111e0bcc1d18079110a19c444d8e410cfa1f1c4bc80b90be21a3c29f8adf068a295a05cc67d0f8e27744bc8eb680cf19f43e3897901e225ca015c219017100160028897112a019c355815b00ce0a0c002889700ce1aac0158889112a137409d8911104d04ee03c88850ce219f43e886d50f8a05fc19a82f3074600ac4448dd1021e27f416b83d10fda37aa033c067000a225c44a8079110a19c433e87c50276056e29f84c317ba212209dc77d02fe04ec033802b1112228444a8079110a0cd400288971802209c29381f90b22087426283f5195e301a09dc0670056222445082f30746153c2ac868f0eb213740a94067805622244508895000a225c03c8885066a0bcc1d18671113634f433e88490f8a1f1c0bf877d13ba3004413813b0d1e17c403384150eb2176c5088a6d068a0bea09dc02b1112225403c8885000a225c450889b1a7a2124338867d0f8a05fc19a877d1802209c3e8871d09da287423482f30fd614fc2ad8553137e301c1a2813b015221a465d86b1139504ee408854b07ee0dac34f40d38ac21422002c0050a420bcc1d1802b1112034c42483ad110e1aac45083ed0ffd034e0bb8005112a14944138521113604ec0788079110a0cd4179802b111219c444587eb0cfa27f43e287c7045608640bf874112f239ac15c80d30e222c6406c8747077231dc4c186ab11420cd435183d1144627bc1ae838f015e0b7453f40d380f22214338867d0f8e27744bc87d10daa0cd44fe821904561f1407882f3074600ac444888b0fd614fc34785f113e616bc27b89a301a619fc34288a113aa221a069c9750912034c38383851bde06940ad413b8056222409d848f00ce364a09dc89b00f2221419a867111161fac09d853f0aa6301c2ef8179934e03c433e89fd0f8e08644bc8ea10e2239ac4ba413f962e0a843298a85171615ea09dc2f307461a3c0338573050d019e35883d6800b04ec4138079110a19c444a80671092226c33e87c712f203ac17983a3027e1a3c29f8503000a16c4212413f8be2001644a8067109204ec413889b000a168c03c88850ce219f43e389dd0b6a083c2d9844d089225e43e2826310d203ac179802b1112222c3f58335043204fc61684ff061e150c0bc88a0827f01e444286710cfa1f4436a87c50f3e03ac234802b11161fac21b86110472090c44f89cb027e175c737400584c621a4033884902760bcc1d1802b111201e4230849d075a221c2e488190fba00141a7806d13a5098e44a8067109204ec413889b01d60d8a09dc06710920bcc09d82f3074600ac444826300ce21a4424889b112a03d41b142638e4a075e5ce893082770eb4443406785e60e8c015888900f2221403385530d1e1d6409d83d10552374c413888703d60f7c2168c47114104ee09d810706cd04ee033802b11120bcc1d185530d1e1d6444d813b104e2fc403c8885066a098c2e4851b10d211642ab413b891e22540158889026603c41b18869065604ec0eb851911421aac2b3413b85e60e8c015888900f21f742c1800501aa36aa033c079110a0cd43388067104e0aa436b813a855301e4442802b1112226c44a80f119b621a417983a307a20aa426181f30b2a10b42b689de85530a1c1e88079110a00ac444889b112a03c466d886905e60e8c33886a30d4219f42bb860f0f8a1f444ef879f0daa10b40e48a85026a1e241ac8bf2827700ac444813b03e62a1435588a11ada1ac444f413b80ce209c17983a30056222409d830f0986228434786a907ad04ee03c88850056222444d889501e2336c434833505e60e8c338888b0d56228433e89fd0f8a08ac0bf85c911ba02bc51181ff062e10b2033c02b111207ac09d806706ee098c44c4067805622240f58079110a0bcc1d1867110d237ac1888acd028e301c0358067011e068c26186ab0cfa22843e88a230e3a2d7209dc02b111207ac17983a3020e047c154813b159a301c1b383d1085a284444f83690d1e1ac4261436987a20bcc1d18079110a17a435088a107be372c443436780f2221419a86710d810aa6015888903d60bcc1d1843116e2277c188814e834f05fc68282a900320c340d342f380f22214338898d005622241798079110a226c5c1886913960da444a436592e23932179c6a900f2221444a8671071a00ac444889506ca225c03c88850796226c5c1886905e632ec413889319ca0f445a342f3912a01e4442802b1112228444d8b8310d20f2c19a8671062e0ca454282f30cfa0ddc3e88b27104d0d964508079110a225401588890ce20d9c447836510d20db458f83f713be0e1c1c6ce8d10910e1e1b28869112a) (ReplayFast.packedGroup 6 0xd442286ad105a0cac4938833107e1114281897901250bae26e88331072130c411853f006a2114335883f1a8a09a62228059939a140a01ac059006a028c54d856f192500d641f80350be2181430385ff000a13642ac862d0213168c33682270df503164de82b70f2900d641f80590d1e042441c83a30cda031426e8833006a20a444e867d000a1f4460c89ab1c9a208a062c059021219b4347865505d62a0c2b5826880b30e9402c85ff0c361ed4496883b0cde17bc64986a105e215ac17580ad15062cda02cc3a5018a18b434f86a30cda1914311863d0c861a3c2cb88390746033c33e805910461f4441489ab1c9903161d2855f0aaa15642b5883b09b219bc302868f107213b406280490c8a0bac493889110650bae1d18839176a2a9c33e8337084a20ac07a83c51045031626b86a10ca22e1c20d80c505d62a0c2c883310a5611e405d84bc874b14fc26188231072028c4968bdd107509a62cb80c50d45081e725883e8147153c1dd405987e60ff44158059124e00d44194059905a0e9419b8bb5154d00d641f8035088a20e201ac035105a1ad42348207008618cc348805f0fbe20bc41c8baf159e2ed4115821904421f1c3e7863512f227743af883b193a028c54780d90d7602bc3b786db00b211cc13484d0806b081c1f98a7517ea27dc307803509b215cc3ba883b1836116c41f8005070e20e42d18445044e262201ac6051b26208c6a288390752017c01a883e875329d4103805f0aaa20ec41f83f30b461a843078c08840f275c415804908d2017c4fb882d0752118c41f86ff104a081c33e43bb89a613621d4c6b5074d081e10387d0874f1554316439788ce18aa1c8c5ff0c0a26d2012c3db02fe1d044f782dd00490e3e4a588b1170621e21c6c0ef157a0ae42258a8c870f19b458342ff89ba0bfa1c2c10f026d0db619283c90c0e2e6c214436b89da043c5fe8b0c86d31374488436780260024008843c86c700ec41f434f907600ec49e425b9442096a188c4d309862162143c56b00fd026e04d82870d450bfe376807e85f7180c2f782f1053a101a179ca7d00090b8e39c869a85af19d41f18a97130e345215bc67708b61df43cf8cad1cf50ac611f867902fe1e7c4d6899d0b5629fa154c32500090a8e53c86a285430eec00242878ad6277a141c2eb0d4109d61dd8a3884c7262c002424786ee07c454c83f5062e10a2121c42b08622e7c0e082eb015908a61e48004842f168c22284490c2101864308a770fa226ac03083c916ea0012030c06110c107c6215843107ee277a030c061109629dc3e889ab0f8a1aa443381f110461f1c4bc817f067a19c442887e316ea03b4002831d10b627f4107821700f2072442a842d07a2288c1ad80af0472237424e8b1c842f19c40788a770fa21b5410b8855026a043c42e86b1061d085e53b87c712f21f444d588510fc601e442d41f186ee2dd4002831d165e22cc218406186e218cc53b87d113562dd400283c900c1069664d8b7e82b7088c1b88a910006211446a805f02b60a9c101886682b70dc4030ca9100c104fe336813f0452272209fc66d139204fc3cf87c50e99055e26886df08e104fe22d813f016a1d7c3e7874c827f362422d866d0b4616f417182170d6a19f43e3813f13ba17e42d9413f88b6168c33687c50f8e1f3c3be879f13ba1d7c74e85bd0b6611bc53285fb09e61db428681af10e904ee2fd85f512f2111464086cc82131864024864f142209d206fc619009213343db89df0c9d033e0f081f0805f094c2e9802e804323841e580f9000a04244a2894100be089c01080cf09861a3c2f88d24819f25141e589151282089c06f85f1019e364c34788770aa62a241958ed700f622bc19a8b5f16562a9a06fc22714da1e7435589ab128e2dd421188c8819f251402f867d1282089c40387d10f8e26ac38e89dd16ea08d446482b1019e3772010c3cb122a2504002822700be119c01085f11b261a3c2a9807b05ce12d443b82fd14d61882010c941000a089c01088af019e23241d58ab8819f0f2c5258b5112060f9c5088b63085a061c3474021800a017c33e83531282089c40387c50fa21f1c0bf89ab13ba2dd44fd85b90b6a232406e80210b4e1804067813301be0df435b82e70b9e127c03d8a8517a9042647083cb01f22454002810902762a2445786a9128200142fc8633128e1e243588a8507962504002822700be130c187821d0d1e24f42938c1f0cfa20e42cb87c50f8e043c2af877d13ba2bda09dc005079625042fc822700be18cc48a880711ea21dc18386a9128e1e2454283410d62130c187821d09be2e9c49e88390ea6329c42b8d2904720eac45787fb02ae2322084c94115ca277448240f9800a238409d813f10ee250402f821f079619f43e287d10f8e1e7c4d5871d13ba2ad44648109128a03e44e48b4d12861a3c4578a4b16a20f9c5088bb281f321dc02f867d0fa226ac55a88c9079603e42f88d930d1e130c2a9807b054213a42ea8b5f150a0a8c197842d0ca20f9c1ca80bd06fa14040cc40f990ee017c33e87d113562ad446487c713ba1c743e2817f043e201c47a8d9d0172084c22380cf0266305452f8c5506fa0bfc35d8353048d033e06e83cb100e23d40bb883901f207ac4078acd019e2f54457888d00f60f44150842d065e0ada084c7cd0e1e1f1c4ee87d10e3a))) (q (q (ReplayFast.packedGroup 6 0x82c21540d5837e19c416c8b2d0d66081c0918133047e0754132804b061a03540fc829105c50c3633882d9165a081c0918133047e149c6918019123503560a680d5029d0c2611f81d516a50c06218842b0646288a16cc23f0ce20b64148cd231296088414842d9837e1acc091813305b21fdc171c01911cd0b660df830705fa081c09181f9045210b41e882c58ce22bec5c84019847e392c11087a713561cfc38e8019162906fe0df825d04c72514029895c837f081c091823f04ba19c413186ad037e0b145c8891307a20b64471891711962c84148894a85b3097469188db118607e41df8b21085a0bf465342c5847e19c439d86f11c96252c691891a837f081c26e81230a4e1a4416288e303f20da403f84c30a9e15f449e885d038a06fc07a892b119639141d68e60858b19c416287650de2392c47342c5840e137409185270d2219c40fc836900fe14fc261854f0abe15f408881c5037e2f7449588c91c8a0f7c34182e284c7098c17b895e84c7098c1628607000a17c41038123047e19c4691898b123632d4293854f0ab2065a162c2f7040e048c11f8671128219f43e2879f0b86116c48d86710cfa1f444d582b10d1e2fc41d18e4d10c10ac629f84c317ba2182131c207127a098c158868f0986252c42e8e4b01ea1e9c4d58b148563252c1d1895884c717c43038263129509661108019803202a2108ce4b1295081e55787c50f3e392c10386b511cd081e1038aaf0f8a1e7c725817f196e0f4413686650fa226ac0ea812304161ac411f895d042210b417e832517260982108cd6d1531082e1d183c913320012103caaf0f8a1e7c72586ab12bd07563388a2a8247048c3e28aae8247048c3cf8e4b03aa00ec4a041d5824607543cf8e4b058a08fc0bf899d196e0d54136825d06a6239c12c8913119e0efc1be820683ab19c433e82c5047e097433887c50fa21f1c0bf879f0daa1c744bc8dfb196e267421a826d1c96170c01e810f021a16ac2d4895d04160bf416c81d508ba11a410882b10916001463280af0612239c32a83c90cb2139a0eac7570eb61aec365801903a90ac63cf823f02fe2674086803d1c961b5415886cb071a2502162c6b10d660b1417bc5a305990b1633888e7058a08fc338866505ee1aa42e18b9912be1e9c1e8873f163e0d7c087894a85ef19c457d85ab0cca204c480823f0ce237ec1af810f05ee28ac10542f78ce208fc332835f10120f442d5890105fa0c1c180830d000a29fc1e48b47085a21840e4867d156e013212cc23f0ce219942d1895f0cfa1f140bf880906be0f440878b1f1295082e7408c571989081e0bf879f1562392c1e888e704d62572091caaf0f8a1e7c10340a38c160f241928bcd1835026e2088d8302460bdc1058258808b024c02289d080b703dc6454045813620b441f8045176a028c049882d03421f7c41c84bf1066176c02d41a19072017c0d0884517ea19f43e389dd14da17c434784251cd22d820d0c6ab0125011604d882d01260dc40228a9100b71aac4224045813620b45a48823044620ac195883f1072024c1d183c9000a0cdc07a8227008a016c41d87310e5e1b4c4bf8ae91066217c53685f10d563b5c3dd884481470efc5f7882a81371ad4049c0931086026c41480a30d5221120b7c5670b29028e02f867d02de20b419a883f1072017c3e287cf02fe1d7c1d2869f0d460be41e88b7d06ba041c0d0883b061e147c419845900861114237854b099e028c2cb41a182de20b441f87d113560e9435183ed10562dd400283c90d3e0be45be83f7144614140d0854f007224d41d4c4df0a550e9619a8839107e1f444d58e5f0f8e27743e2877d02de20b404988430fbe20bc2af85590ad6155441d83a5000a0f240d043a58bf2089c57285d10b6a169c28441a182de20b419a88390e020e944118d4517ba39341a6853f075a083c347882b1cda06821d2c4c31b421a3c0d0c60b09b105be04987e48137024c4218a8102de21141f981a106e235e404d41a1907205bc42281a1107629d42af83f313ee024c421883f00be209433e87c50fa21df438e8c63020e0dbc11c82f71a0a2d4c5be82fd05d700141e4842c82df024c3548842824b159c092853d0b2a079c0b741a18aaa29d2062c5a30189046e1d58dec812700d442286ad105a024c60d8005107e089c0d083bf10560cdc1d18aa680cb046c03241a1806a2114356882d0126017c60d80050d1e17c441f82271072068426e88c710650686049868f0c0a00d442286ad105a306c002883f044e1ed426c85f105d629b43ce89ab0342104c4e388248343089c414833513f62dd44a980dd1056068441142eb81261a3c3028839006a2114356882d1836001441f82270f6a13642f8805f05d61334195839d0b9e24642168597038a231c29d80ad081620cc339850b16390bae049868f0c0a20e401a88450d5a20b460d8005107e089c3da84d90be2017c463883308ce24642cb8ab90ad20edc1d58a11104620ac5a387db0861024e17588390986208c0518035108a1ab44168d450126162c1738467107e2ed45a28832812720e426188230a7e024c5ee883b1a8a0bac05185ff006a2114356882d0d1a20fc5da8baf106614845e88a110ca2183c2f6861d16fa10b4218837d06c2336428d882b08b2016c198cc3b070d024e26188231a8a028c2ff88390a7e) (ReplayFast.packedGroup 6 0x29a204c93f00090626157818887f71f8400243f9968600121f8c7e900090fa640e800487bf205c00243db855e1ffa13ac27500090f661578798879f2f4c00243cd855e2c2a1e4cda700090f1e60c8004878739b400243bb855e289a1d2c40900090e366d0800486d72ee4002435f965e00121aac2af197d0cce1578c2a864b0abc62d4323855e2e4a190c85300090c7e4c98004863b1c0400243179836001218ac42700090c4e5308004861f2e34002430d855e2a8a184ca2500090c065dd800485ef2ce400242eb948e0012171c2af14890b663e580048107020c00240818102001214bc29700090b06160800485770aec00242d3862a0012167c31300090a7614e800485370a6c00242c7858e0012166c60300090afe15f800485970abc30640898112001214cc29900090b261e68004858b0c740024091855e0242047c2af011d0a961578332852b0abc152429191de0012136c2cf0009021e043800484d3182c0024231855e08c2132c2cb0009098e169800484bf181c002424387860012117c22f000908b6116800483070c7c00240e186420012065c323000902861e38004813314b428c406d81c22cca00dc50704c6210c050824311d60af445c8671077e0e0400d833500da302c12f83ed12561a3c3ff8539063a25142ae84b905a6083c4fe406d8142090c47582bd11720cd41318843003621940748671077e2514132826d07a20fa41778b7d06520a54347853f12ba01b4134891e80db251413188430ce2090c24e806d09be032c04c89570522060a14ac9450be2028412182bd11720cd413188430ce20efc4ae8a6700ce247c24e862b014a0a464a7845906d509b6050894504c6210c12182bd117219c41df826d0be225741cc8a671b96019c48f849d04ee093c65f8b7d102d09b60508243057a22e41df801b10ca1a3c5db839912ba0a7467d800484cb028447583bf04860e0412f83ed0d1e20445db42438486210c131c0a10a0e075c47542438142090c4b28945007623ac1df8a30848704cc33680a100362194484894512ba1ab407588eb0cfa088c1df87c50fa222e40bf89ab0d560cd472f8907000a09d45be881704070f4425582ee83e3168c60441d98a4616520bcc2f9078102864a281790ce2234c00d886501423a320c3c0eb137d05e600d886511a6096445c80031086035e02f82028143006c1d6886480370964206801b0796035c0f980a10862234c4ae8d8d1395035e5df801b0486210c06b8945007623ac1e581f081af141c00d88eb150a0f2c1fa8a8a8037090c421825906e222e402f8335128a0f2c00d8421150a07cc60581790d1e257433e89fd195e1a8c3e282271826157c3be85730fae253a00dc2590796061c469824310862514078837111720cd420681771036006c21689df06520c5c4e583ab1d120764394894f02fe1d040ff896518161a0c1ef8a510ada0e2c083899a803709641e5818711a6090c421894500be0dc445c817710360f4406b8965173e302c34184c30d1e17c44ae8067123e006c4a785210b2a15b42b380ad07ae0bd417c83ab0016173200dc0f1066a13b400d873d0cd2169429840d784b20f2c0c388d30486210c4a2837111720cd451183f702f2035c4ae80831d8a00120bcc05f1212206c29f84c30ab6154c63385df02f2257206bc68f033e068c06b810102ea1c8c3ac418784b20ef44a2805f0486210c1318653030e10841f682ef1816130c34785f112ba019c48f806d09be032c2c88597010614843ac857c830f0ef41c0840d168e10b4605825f0d1e061c4954263877a2c5a0e3c1c713bd090e121837704b1090e28388eb0796141c47582630a0e23ac1e5850711d6000c0f5805f128a130c12381d719761a3c12189cb12ba17c444c8227118e247a131c2471815096628388ea84230a5400241d783ae2e020d8c1b112d9081e19a805f0f8a05fc55687d10e3a26ac11f82591629075616480048383229400a886e837f184c0664193860e0c1430b41238e021d8206ac3d3147d03360918207019a148c11f8671066a0bdc06a86ad037e01da06ac8e701aa05fc0c940d58246081c0fc80d5066a0334291823f04ba19c41af8ab1020e0f4413181c1085a284418d856d05fe010c28b41c187460f243bd8004837f15540df8dc5156106fe2aa873b0de2170c22c851481ab1acc0df823f01aa392c68287a10c7228f206ac6a9047e06fc5a98005066a0334103812311ce148c0fc863301aa257c58f83010aaa288c1fa841f0d3e01fc05e89e512aa0b3a0dfc123040e0334291871702fe1e7c3548cf11c9615544af40cd847e0b6406681bf0e2e1e7c10841bf9a0a252a06ac3c904161c6c00240cd82460334186820703f219c416c8b2d037e1aa4099823f1a460c240028019058a246c4af894107a20ac410e831305d50336066825d0f0503360df86b30246081c06681f9059a168c47340cd819a06fc35482d90d66081c091823f0ce20d4c06a81d504ca012c13688ed038205342938d2311b5070609881c1175109b616c823f01aa0754132804b019a06fc319812304ba0d4c186814d02620704217842b0792029a06ac2cd0b46252a066c67105b22cb40918133047e033406a88f904da315c33e82cd0f8a19942d5817f199909b60918207037e1acc47181f90e2e1c640bf879f12de09b465b866507a2)) (q (ReplayFast.packedGroup 6 0x17c19b8a770f8a08843e389dd0fa226ac1a684f9036a03944fe88231cbe2dd407780ed03ff0e8442540ef904629dc3e389dd0f8a1d040bf886701de1dac55f884a836b1a1446c40ef90a21f8c0c080ee814700343c48a770f8a1df40bf87e306ba0f441ee86a3015e157c0ff80a281df21443f1872118a603ba0c0c65d0d0e06042db41af8f8e27743e28c4b04760e0c26340ef904600344338789153221443f189850d8e02bc51183130c3e1a8c43286b10ad503b653b87c502fe017c55f82210f8e277419b87d113560d3427c80e513fa397c5ba874110a21f8c3418ea30046294462585a50e421b0c6298cca801b00340768e29001a213c07781a0822b08e42328b7913dd03be006884f0d5a219c43080ef14ee1f1c4bc80ed07620e8c12f80e10d1e0f5429f8ed710aa2ebc22283450a0503be07683a3001a213c01d882301de212c71481150d5a0ec4433825f07fa0f540da868f0736027408c8aa0822b03bc425800d109e03b471483a310ca1abc47e886681df211c53b87c502fe2e44006884f081e03b6006884f0d6a03bc006884f01da29dc3e889ab066a21844ca81150342097c0be41a18d6621920bec0e1124d0456430800d109e29dc35688670076208c33687e310aa010c31a898f10b903be07688a718e903b6006884f0d6a00344278a770f8e25e43e889ab0f8a1df43568867109600ec411866d10a21f8c0768855008605f442e84ed1a0e224415b8b4f035e19942d58115069503b6006884f0d5a219c5d6803b1046149c5d2885d008e13b407680ef015a25a426f85eb0cae1642077c403195e1a8c2ac831110b213142c840ed8dda1acc2018a3510c900b63e389790f8a1df401680ac8147318c42e400d8cda2144430800d10ca028c1c083bf01da075c111832b1046212c22a8a7713fa1f1410782190456089c0bf83c304be0c5c1d9827504060d1c5c7885881db028c1df800d10ca218442388a7175e29dc3e389dd14da17c4347853f1baa03c44118207101e212a051c00d10ca2184336884d0146211c077882301da0dc419b89fd041e089c1a082f281db2134006886510c229dc3e889ab01da2dd418b40ed94ee1f444d58861001a219442680ed16ea097a076c53f014629dc3e3897910c2003443280ef1046211c19580ed01e2140c5bb844510ba215476b87ba81db21840068865014603bc411884b14ee1f1c4bc853f0e22213433687c502fe31dc3e889ab0e820cf4423832b0b4621443f188670d06244c4d1824109de1a0c19e80ed13fa3a245ba8983041e0e8c642828904c903be423832b109a000c1bb8a770fa226ac5ba825f062e08a41af824708622e7c592841104da08bc04640a3909a003443281a110ce028c42580cd067a29dc30787c502fe317455840a3909a03bc5fa8a75062e028c29b885883432134006886510c219b4506884b044203bc11483a103420cdc4fe40ef90c208845f3400d90c219b4145884700c221340eb8223077e208c4258a770f8a1f1c3cf897913ba00345f9824101de089c1f740ef8b4621443f185b714da03bc10b85f117d50fbe423884d0446212c53b87c50f3e19b40068bf304822a541d9c2c5109a088c42581d7104629dc3e886d51356103442887e3061e07240788e89045604d41dc810b0e9100363078613001a219a145c8610516212c53b87d10f8e1c744ee8221019a1d9c536428b90c20a2c41183a117f627743e38a7687430dcc11482f315320fbc167842885170974430866d0cfa1f1c4ee88a701e20a2c67341d185f21bb2020c0411842204a093c5910b2e159c295409992be18cc4a388ab1106017c04c82a710ce074447681cf03a607244868127073a1fb445d83d1066a0e8429f854f09a6269c6d182e715f623721d0c099054e219c0e98633128e22ac44181d111da072409387ed07a20e7445d8317076e07344498ca2824f0264153886703a223b41df80d711a90266319805f024e0e8c153886707660edc1d688ed0552097c18b88d512be09d44a388ab11060d1c04c89270a9e24846d1844507e20f0c10789c88133049c1d182a710ce0ecc47683b70552097c18b83ad11aa09d431989471156220c1a380990ab90d1e2488659176239dc32a4099824e0a9c43383ad11aa0ecc476863307460edc12f89471156220c11188bb062e0aa40748133171e14dc1e882ef07421cd476b8951020e0262093c127068e0a9c433846d1106017c4c680e9193625ec46a8223117511b63198ae0824f18cc4a381271156220a093c94700be049a22bc0430b9d1156206833511462dac0c742b385de07ec1594157915e0cd41048df6818b20cc01d8914816b11142d1845b06da0adc06284a70eba02d40ab846e84b7096c142414589da0512227c01b1101112e47688450006220a21ac01308690a6e14d85ee806700cc67a44478ce21afa071c4f101c613fa221c8a5115e00ec414436386c6250221cc44d042d03be22680ef15c510d60088009086910de322863d04c910d652087be86db13b42d18445056e396a1b1c36311cd048e3b8868e800b048c00240a3814600121a0c36d00090bee17d8004855f0abc1a04427855e1d62014c2af00510086157802081f30abc07c4071855e01c2211cbcd0009009e013800485cb0b94002441f970e001220dcac70009105e4d4800488232e6c00240a7855e) (q (ReplayFast.packedGroup 6 0xb141148430804f16446d6807e801b02840004005801a0cd41a9805f121a207c00288450132259405b895f128e00ec078867d13fa23b466d87c50fa21f1c1078227045608a4441817f135625e416280791242009c0d2827507862df431783df07a2080c4f7849d09a9009e0068335000a211404c896512be017c4a389fd01e219f43e3897913ba207c48687d1135622fc4f985af00f22484113803b11da336c44182c50f8a1e7c0bf82290456086405b8001004e2d1c46a83d10d8a2c3444686eb12a2041c10b85e0816f001405b8844800b045c4a380ed110600344af80050922126c1668bf904521a3c0858e0501ea336a085c10b0ab900164a38005000203d4076888319b6003203bc54f02dd001608b894701da220c02f82a705922d5c4af868f044217c413488c71b46248403b8c0b11da149c0fc8ba70b2a137c29d8569033a067c0568005064e0b1c106411792be045c1d588d5076e00041d888ed03d603b4441800d14e62c5406e8bd50436017c4a382a712ca17e4463892107462b346d18c0b000207ac2938e050b221a3c26f8b30822f257c07688831706003204ac3b10129044e67d822881db01dc4a3895f00be23b44c680ec82230e9400040ed801a075c46a8b75058a32ec3c6800081b30eb46ef4095876e0084000400d801a23b435a8094801b025400688bb081a112c05bc099181502560068883117601dc4768413074608a445d800d1106000c4228099016e113a006c8bb012a003446a409580ee23b406c833700be0e84422895f128e08844fe400d80ee23b407680d900be009c00683e7054200044228301013203a44b2867d12be251c3e887c713561b544bc89dd19160252076c0d9181601dc04c88ed0742211206cc0d9000203b4085c2a7181503b606c800100ee23b410d805f01da21144a383cb1c0a27f433e868f0cca2b6c3e340ef80ea165a076c94701b201dc476821b06e6000402f83cb1c0a1a3c13985f11242231c4af40d9928e017c069c0f5131a124a05bc85712bd0256074890d103e088452f834d0cca0ce447f85b50b6e1b242f885f30bee1d542978da3125202dc67481d3012902de07a82b8816707cc000c00110b502c62eb8c3281470acc135406d882e09bc1e7406186ea04f2011c3ed16fa1a8c011830e80a31274037815d0b3e27d2011c56b063900360fc8314800300340008a770fa226ac011884b00a2213c1df82bd00c22194407882301e22184453828c80c3000453b87d10e3a008c425800d00a2213c15e884700aa208c078805f13561f1c1c088510fc62184453899113fa2a9426588ff0bf229a202ac3f906e637c45a940518002008c425800d14ee1f1c4ee87d10e3a26ac01d88230d5a219c1fe861f10ca2bbc430884706162b64682824304720e6c5e1811913621a8a011c00d00c2218403688670d5a213c011885d000201543388a770f8e27743e8871d13561f143ec817f070221443f183350ef22c5472f80f101ca208c05183d107c20f8c0588a1b05ae08ec4c2874707720c14594805110aa11842cf85250a2a26c449540b184420d6408b8a5504c21bdc05986e8814727bc446823b047a261436187470f621bdc1dc811709ea06c430a869b0cba1a0461c85fb12e901b6011885d001a018443280010c3e0e9c1f68a8680470034030886510c2015453b87d113561f143be817f0002214401188670c3e18b41e88a430abe02bc6318113066a397c564406194ee1f444d5805510c22c5407888230f8e2774110883101ca1de419a8e5f0ce21c743e28001070221443f1806d10ba04444338061014626143a386b30771028e110833502fe169c11d89ef040a0b7c0d3409781a625d2036ca770fa226ac02a8861162a03c441182210f8e277427c8779074619c44bc8001001a1ac40368855088a231c40284fc80db148c19a867114ee1f140bf84610b3e172428a81071362284c1ae4061866a2d9c72e83a3109e0fb41ed405590c201544238a770fa226ac00685450d5a219c030825f01bd01860d08055908e000442781d7108e213c0008055066a0efc53b87d10daa26ac1c088510fc6208c4e080f1069a0184432832b085a21840e48227026a0ee408589a480c3000419a8a770fa226ac41180f1069a270433887c712f21b541c088510fc621841138e5f00f20ee43a386dd01b2042c03681350162017202ac33500020efc53b87d113561f140bf800d07a20fb417789ef111a219c1948239020e01541a6820f0d52219426688610502089c05b825f04c5015606e80f1198e208a000c86100c22134000822900aa29da000c84d066e0e8c00688510fc6213c313803b0d5a208c4338a770f8a1f444d58ea91cbe29bc7498847041e086406c80010e061c5404b80a31095025e3a0817f066e017c1e9835b048a025c01282dd02b21a1c1c44061909a0034430805f066e0184427803b0d5a208c4338a770f8a1f440bf89ab1d522dd45378847041e028c42583d306b608e44b081a0814709441ba8c27172e060c13e4061909a21840068a770fa226ac5ba80a3108e01841628865062e097c173842301be216443386ab0a9d028e19b8a770fa226ac72f8b750f8a05fc02f88510fc608844fe8349069a208c07280ef130a03b4051886714a207fa051c76b0146212a077c7c713ba1f1462581af0d06212c3b5886681db) (ReplayFast.packedGroup 6 0xc600f825d005e13745e7880310fe021c5be8039006201ec5eb89291b260c5c33e809516d20efc3e889ab145100c626e801f010e2df401c8803179e21fc01a8031009e130434783bf079602d6000809b8cfa1f444d581a4809f007c01781530a7e0c440c3816e8063007c26e80870062013a043c31b178d013e0568b7d050d00c600f8bcf09ba00bc04f81fb043a00e429f81a6803f013c043801f09a6135c527868f020a057409f81b90746155430780490dda02b443f8047006a0d8c0188e2106fe02fc04d803b0169026e34886330066026c0ab40bf90de00ec43b403186c603042d1887f0d2200c43fb88e105a2238a018cc09069d007e05f8087009e00bc3198c0d00260024008843500f6017c21d8a41087a04ec2af85550ad62c3c6da80f31c36007c01840f389ba04fc74b4031805e021c05f807b0012004c008803100be19f43e389dd0fa226ac34783a31b6a10f43db87f90f1e386c11084451a9100c60178087017e04ec2aa856b00be15bc0cb87b7009200c46da878f0ca2107c11c82fd01e5065e01780bf009e303421a80110026002421d843d027615ac2b78087027e3a5c70d853f00f615540d88b0e827f188c14186508277041429f862d005e02fc03d80090026004421e8c0d086a013c34f85150c4605bc17f81b11c3504160278bfe817f013c05f4087820a097c11380870be21324082c605009e00bc6da80bf8ab2153c5ff408784be181401786330c5a0e9c2ac8c6f1822004c0048011161e19bc21e8104809f00bc319804f0aaa1564043860504be31bc60880130012004458784350cde10f42938e1b16c602fc082c9bb00621e3c11c830301e7087c6534087809e13042c685550d1e0e8c04380350a560d8c401887f016a00ec01983c504860004113867d01d2376a05ac8e101e219f42128221044e106c4374087809e155426080870f6e00c411c856b0b1a012420f865105fa02d430f868f0746089c02f8aa7194e0cdc09d83fd10d902d643e805f16d2329a043c527009e130434785550abe021c12180b501e6250448d84ed112103ce02785550982149c3478087048602d41d1855f01e6245411388910cce2a9a079c04f0aaa1304347808704860f14000887f044e231205ac2ab1295021e02784c10d1e0e8c2c6858f0ab215ac2aa802f006602d44a58b0f032e232c3118337154e02b41108227010e21e41848b54816b00cc293804f0abe13b405a8891123502d6019804f0aaa21fc293813309821a3c1d1855f0c66007c46188db066e2a9c33e82270fa20b244d5893b0001007e65c845b1cf61dfc08289dd016a007c71d404f805e18b402784d709c613742c382a301e6148c35e887f0d461a7c3078623015a06f429e8b0f03e236d205fc0bf1b6903ce079860f0d3d03ce02785870c5a137402184d7005e03cc4738c0d11b61fc42d18c091a1e238a079c62d009e1374021858709ae00bc21a8d0f009e161c2b884a2809f1a8c01780f3013e04fc0628597039207dc06788e1000200d431688e70b4619b446b80af07a203ac0ea83fd088619f43e287d102fe1e7c36a81350272043c0cb88e30c1e14842df88db06ae013c46e41d5800200d406b88bc827f03cc316802f027e00ec04985270a4607dc35e8597007214fc269816f03630db46da413f81e600bc09f81f717ae165a09fc02f027e00cc5eb83fd0d1e22bc1b183a3113a090a09fc0f3013e18b401785f10c0a097c21a8039019e00041da803307fa22bc005836281e7290c019802f027e00ec049852301e614fc2a781a7862206865ee816e827f00bc06280f39782165a062c54f09a63032017c61b005e1a7a060c0c511b502fe222813e806702fc470402f8bfe186c2f7856b0c3617fc0d0865115062f2420f892d005e00c424a82531b060a52017c02f09860004260853f0c3617fc0d086510ad62f2405680c113da2a0c5088a9b083e24b43488633008e122c23f803319ea001c14a8d8306f2053c01a836301e602540cdc15710ed03ce0c38196805f186c2ff81a10ca215ac5e480ad017627b45418a11083e2a6c49687b50bde1a8407983d9080e189c0078007005e06a4245819b17e204020d0c56b0bfe138c6a380ac832f248c0cb891703421a7a0cbc92309ba065c2ff8a9b100619442eb866d008e0bf44a588790b461a7c2b5841f14220ccc471834f0a4e099c33e419789ba248c0b781a702a6065c4718527069d069e26e89230ad61564587860502ba19442938a11069e238a0d0c5590ad6248c234846303422c3c30284d712961934328841f05fa2a0c113805f10f2122c53589628343248c234856b0bfe06843da83a30bde1a8407982f1015a138c63e8651083e2a0c14a848b005e0e3a0d0c5ff124615ac29f856f0986194420f80011422238c1da818381ea37820b7c54f09a62c3a0aec60509a61944527828313d90566181832511d504f6204822f03a904ee435887d10de0ec444e41199422120208bc13b132d042e1db83e4816f02dc07a80ed80be02e64c68906816f017c4c680050d5602da028c52500de175c312846100a20b8424140b780021ab4475805f0266130c5f888db0cfa11143fb88d7044e1f1c3e7897913ba1d7c64e8e3b01722b8c2db85f101ee19942d3868f0d760e8c36d889d133211c4452886f08b222b2050c0f5120d02660f6800080ff))))) (q (q (q (ReplayFast.packedGroup 6 0x21bc05ac3370df1016600f80050012042c004801f000a02d44da860509ae1a9c245825d0d5a021c02c88da816b007c00285ff010e042c35680b511b6122c12e8059803e0014222866b0c6603cc08c800101ea034c347853f00b1034e07a84450746090c06988bd0d06035c19b80930f7a070208cc4c3078d042e35688e0816b007c0028087008619ac35688db088a02d44378221139102d600f85ff0c6602d4084c2d901e7001433580f2816b007c00285ff0cd618cc05a864f01c203ce05b8227023102d627184cf003e001422285a30bfe19ac307861d189202b422d88e30ada02d429f84c30b0e000428b811f012603ac02c40b58d1e0e8c28a8523039a024a043c6ad11cd0046113833501e20d343958384801300240438011012500c610f8bae802300c41df801f000a19ac00880b481a703d40a0897a810f00240188229077e0e8c043800301e6034c5ed88c881a700240088001010e00c41df82290006034c079c011000221b419b810b10f9021e0188229077e004400080871146042c45a4087803e0014008800100620e8c1df82290cd6021c07a88a31601021e44e894080d701ac04388c916ce242c7224087819a03d424987290d2a218a035c25d0073228c6818aa68063004400085ff003e1a3c29f808701e604ec018842d086200e4084814f0126203c0a9806b0816071417f846302de05740ab88ae82df17fc2ea84950f510576066848b1741055e5ee88b082a7161c29386510caa122c274414f803e0014335813306fa0f9c04d4109827617fc3478031086210b41e880870a7e0044000801f000a0424049837d14f60d841f384e30ca2195430784e9091611d4290855f0a3611640a78941066206920a7c66b01d619f43e287c70fb225e458c869a821317fc3478031085a00e4008801f021104ee079801100020aa4069813a827f148c09f40d3803e001433580d2827f15b454e413b8bfe0044000801f000a19ac347853f01e604ec049880f0552250404a8b83115d04ee1548133006a25046a280ec81e7021c00f80050cd6004400085ff10fa21dc07982a916d2044c407811981a2024a089ccfb10d503ce2ff808710ee1a3c29f80110002007c018842d086200e45ee887901e6024c084c80f0a4601ac6ff840a80d700c421682ef07d6138c328865509d217b46a5848b073e01ac0c5814681e704cc06b8b6d06f9021e2ff868f003e0014335801100020cac1738413005e024c018842d010e19f445788f512821f143e88d45066a05fc4d581a51986080a043c32b0bfe1a3c0188431085a007c002802f012614fc3358011000219f43e889ab010e194432a85ed04f600d421b408789c60bbc0d240398c3a34ea018cb7d0b123262017c1f91709004626183cb0f6900260048031005e007c002866b00220c5c269831117ae36d407a822101a2024c1b98cdb18610046017801107460edc188868e802300c410d802f003e00143358011010e034401c809281a319f40788424810f10340108bd70d1e0efc256403980120dcc017801f000a19ac319867d154e109407a845480232f6c0184009806200bc00f80050cd600244948d9307460efc000803909a60c5c26b801f03f2293c2cb85230afa11ac0e18dc90646228c5534009806200bc00483170d1e36d41d183bf043e3b7c6024009810e07e45eb8311098600240098011087a040c07a80c10a462bb40a4814f1862041c08f8b7102320e8c068408797ae0c4429f8031003e0014335809301d619f43e887c7135625e427f86670416375406b80a318e500c601884d3005e364c0008929077e0e8c18b84d7010e21b4046cb691dbd021e00f80050656195432884cd0b76013c1bb8480809f19ac01cc09b012500c63c7832b005e007c002866b006200e4049867d0fa21f1c4d58979009e0efc1e58c0519360002027c32b124e386c347853f06222f5c6da80eb15bd00e60fc800306ee32ec03d8c310862000456783a306c900c6195802f00260024008843d099a22b46da86550c9e30c427185c716fa00e40188377197610c408980008073083c11383170452130c04682628063007c0028093066a19ac4fe807a805f007c002866b0c66097c608802f012600c401c8dcd044e0cd4043889c807318140048013002210f43198c1104be17c4456878f043e03ca018c6331822097c2f88108805f18145b180130012004421d843d0c66304412f85f1003e00143358227118e132470d84dd08ce149c23e401f8c6600bc00f80310be2181412f8039009e15542b58559161e2844608866f044e041404981f906d22dbc70d8dcd113a231c04a4105844e19bc079cab901bf1d4c043c9fd0129013e01c801f02a624e435140398d1200c201ac0eb076e377a018c0f3003e00c40fc802f007200d429f84d306222f5c00980090022017c21e80f5131e1e5c0b74035803e021c018815306d215ac50880ad0ca21954024869d0e96122a018c01f006a00c4079808716fa037c0a9868f009e15ac1df83cb1422000449380d710d9037e01a80f3003e021c5be8039006200bc269831117ae1e3c195892701be36d470d8baf01ae089c187817a81e703cc00f4031803e00c4079c4e314461a8c2b5883c818314fc2a7831103422f5a018c031006a007c017808716fa00e402784d317ae386c6848db4809f054c2c885550a55) (ReplayFast.packedGroup 6 0xbc09381c90ace0084000801f000a19ac049831700ba1334074867d0fa21b5409a810708e90196008800b0012153c017812716fa159c29e801f000a024c01080010cd60c5c48c804300ba365446f405d81d219f43e889ab00ba124c43b405d876e3b0a005c0090a9e137400585671711002e004854f0022007c002802f01260084000866b00161a3c1df809a801717c4046800b09ba00bc004854f00220c5c00f832b0bae217c032827f049a01c2005c0090a9e0044017809300420004074831700161bf44b7805d120e22d202ec0090a9e00440178093004200040748937062d0076457809512f5002e23480090a9e004400f8005005e024c010800101d219ac18b801d128224f44578095011e002c48381cb0a6637e439481cf0d2e0f843be850e803b02dc008825d09ba11a4004854f003e0014017809300420004074831701a6028461f866b021e072c09a81c9039e165c2af87d70f0e1dfc39f8979189e26e400e805d0db21b6c1f0833e81a70044004854f004200040698316816f0044004854f005e024c010800101d20c5c09b80b701a722c467d894a816f043c050c1051169023e49e810f115d02362f880210002007c002866b005e024c004854f00220c5c02c83b716d20212035c67d0fa226ac050405981e62502019c0d7119d008600f80050cd600bc04980090a9e004418b840d091e0f2c0f980210d1e17c402c84dd0b2e15a429d8a11006606740cf842d03122e7c1ce806b010f089c03ec75313f901ae46783ab01190166004854f00220f2c0f9806b0d1e00bc18b848f003e049c271864b006610b429d816702c2059453d84a3081604a41be84570a3d00be004854f00220c5c206863303f20da4017852300be118c02c817707960084347880f031e01ac2f883770286067429d81610aa22844323863f085a02941e8867d0f8a1f1c0bf89dd00fa2e4443e407d938e26f4439405980b20002035c0110012153c34784311422192c03e40598012153c0088317076e0164113806b00ef3b7c0bd406b844e0edc1df868f0be22ae202cc0090a9e004418b83b700be250402c88cf077e075c407887d0ef622d202cc0f5076e09e2017c0090a9e00441b481f9062e123c00f800500ee16442ca805f08c6138c2b4853b142202b40198001010e1a3c017880d085a191c17782f503560edc02c806b10f9021e004854f00220c5c0fc836900ee16542b4848f0b22138c29d8033015a157c231805f07460efc02c89411236233c4a5833709da2e8c448887d0b8e093c2f34059844e263451440338796067c5a0808e802300cc004854f003e00143358633010e1ab447088a5002202dc12f81190d1e294c00040118066007c00286ad114a23843fb808700b2024c1bd80f119b621bc06988e3021e051446d80eb0bae097c11380111ade305a069c01f000a00242a780330d5a229419a88e10ace034c29e8e63078e054445e86830756317c06a8be4819f247476c4033819e007c00280090a9e021c019825f0d1e03ac0704033819e00cc00f8005029e17c40ae40f3820a24f2067c01f0012153c3198093019e03cc1e340cf812600cc00f86330002033c075825f01e7042400240eb8012153c0a9868e819f001433580870d5a238447188db01ea13b422287c0806700242b38033012604842f240338012153c2b3853d003e001433580d3078e059c067852101d6021c01983a307761a3c46d85f100cd033e004854f0ace14f42ca85930a2a033c0c284dd0086171c12a868f0c8e09da069c1330012153c2b3853d01e616540d980d281e7007c00280090a9e021c000852101e6097c34780e182160e8c07040f3876e03ae2908005010e042c070c6ad039a236a069c595126a07f202cc01f000a19ac004854f01c2016412f81190d1e000412180330cfa1ab407587d11356259a02cc01f000a00242a7808701c204cc06980590d1e17c432581270b2214840a04059803e0014004854f010e038406983a301e623840e688db00b2137403e8a8281e71ab400240e18126007c00280090a9e18cc04386ad11c202dc12f811901c21a3c121811e81a7007c00280090a9e18cc069868f04be021c0b480f3012505a6004854f01a6007c00280870d1e1924320825f0be205742b3853d0de60c6417480bf138e09da0aec08702831ab409dc10511c5034e00f80050c66034c37682d30213021c079c6ad016e2382069c0090a9e007c002809301a606cc0dc853c81a72a0c18486ad00b30f3442089711b21002600f800500120e44004801f000a042c004801f000a1ab406989b509ae021c02c863301e621bc266810881e7002400f800501a62c6c34783a3010e18cc420822101e6109455381190486282a069c01f000a002404380590c66042c35680d30d1e0e8c09d84cd01e621bc1f882211dbe22f2069c01f000a002402c810b0d5a021c2748633098603cc1f883e91c52034a08bc97913ba045a09dc009003e001402c810b09d21754319864f01e60aea02cc01f000a002431981410bfe04ec0a085ff001201640a9868f098605f408f829d079239640b482330612099208fce29023d054e1d1814f02fa090c08f414f803e0014319813a8283016426e801f000a002431989b51636181434786a70746175c08f82430277042c079c00501e6021a08fc01f000a021c35680d3917a)) (q (ReplayFast.packedGroup 6 0x1240d34147829e10ba08bc117138904c60be81a68247066c4a041038142001207ec33d088d031e0c381850159030e21a8c0c8137053c0d5408b811601240d38187142206140568123029e054c1e88005013614dc0b4831708c6029416184cd0472030c02f80390cfa1f140bf89ee8187017c33e87c502fe27bc171409b811601240d38187142206140568131029e026c1b38013014a0b0c2668256813700240458049034e061c0028579029e28440c280ad0262026c319840d05ce17fc3da816f0ca205dc28885130186031c0c7843106fa051c06e80fd01f6126414d805f016b2da44ff409b811601240d3818714220614056814f02a6001400483a3045206c420c841d047a13340818579026202d42ff816f0ca2144428980c3029a017c33e809b0fa226ac12041318c0a136c3284103847a13340458049034e107420c81b104520e8c0c38a11030a02b409180050abe053c0a983d102d2118c081800f04ae0b0a081c009026214a41c7805f007219f43e287d102fe1df44d58cef048205246af81028483209455a882a847b022c02481a7030e2844345864e816b30143c780b51b6908c61958174845f089c07a8ae7076e2852116c1b1005e1a3a10ec167046d05d61bb81c7086100060008263046605d210dc1b1035e1a3a10bc53f0a8e08460d8868e8247119c61940e1801223aa040c0490bcd01a60a98135114a019404080691059020619a867113fa03ca034c189031602b40348153026a229433883d10cfa1f143e8817f13562234083808100cb054c03288e7044e090c091408181e60cd41a489fb0746037407a868f028e01cc2f888e70a46020c05e80e080cb00fc2a78065072614f2032c189031602b401f854f0012126c347842702f214f41fd8080803f007c032420d8106067a105c96f12f229741a642058fa21f1c4d589dd0469080e59d87c311c507fe14e849b07920e640de817083fb04d40d341f7852606aa0f9c3a3180607c60ef81c316ea22f20f6c1af03d907be0b3819c81531fdc45283351cbe02a20bcc00502f206aa0f6c02f181907ae07e80fb0f7107a650f817d015907762ca893503ba02b20f0ca831d6506660a281a682ef05dc2ae410382ee040a0b8c17702e105ce0bb817281ff05dc07f4001833200020cfc19f000106760ce800083bf0b2400041dd83c200020ecc4c3000107560ee8000839f077c0004083810600020c8c191000106560ca80008113022400040fd81fa00020e6c1ef0001072e0f48000838f07ac00041c3878a00020d9c3bd000106c61e5800081f703ec00041af8ab600020b3c167000106360c6800082c30584000415f82be00020b2c1650001058e0b18000800b1a7c00241ab8d4600120d3c6a10009068e3528004834315ac00241978a9600120c9c5750009062e1ff800483131004002418787ee00120c2c3f5000905f6201800482d7101400241698ae600120aec5c50009054e1f68004829f0fcc00241458c4600120a0c61b000901260248004826f1a74002413587fa001203cc05f00f104b61a181ae805b1bb401640a9844202a2095cb5f001104a633d8d1681a3017c068411586a60452036c22d00d9049e16d819280cf017c03341258e0a2c8208dc3370235047e1b9827280a7006c02940b1865a02c208cc52715e5043e26689e88147028c499410b865a3b5a084c01b16b103e605e84ae81e7028c47040eb87ae1a3c114825881c3017c09d88e1044e024c46388db19f62e9c00040d580be026a01fc559000900f601e803f14361fba04ec09d08120352040c39510e2020409e40d5810208bc13140b7816e0012069c00904b102de1088a328147028c20686b304b1028e35a800881431554002409192ba023c3488c24811f091c002402381d203c407c8000803b0074010c08f11cd007601383a3001209741a9809107da1e2400e8b4700462df41578021098610ac05d80c90b22050c0d14027804e02460048c2512b9009e4a08027066a00244ae86711d2a000433e8ba30fa20b241c689ab0d1e0d2c13480dd1bce36d435982f7136e105418988e6804f00244ae84c309a6153c00089411b6a39341588729129605fc6128b1f15e2009a047c6b500120ad2046c3a30d1e130c1db800081171aac004407383460002038c5c705ea0a3a032c2a10731013e24a85ee805f154c00040278a96248a00fc21116fa0f7a00ec01f07da0efc00e8b7d12d61e2200ec3bf07da0f6c00e4021963e0ef45a58cc1085604b40e3837c803b0c3c16780228023003c09586288017159c0ec4009803e001401780930012153c0088317093619ac010800101d2002c032852b004e013c1df80a305de1a3c1cd8bd90a7606ec0b583550946164c508836f0392191c1be867d0fa226ac36a801d0272012c1db8b951549009e005802f00ca14ac008801f013a138c0fd8026809f00bc010804e80cb0084000801f000a19ac01780930012153c00885670a7a019427180710c9601cc3ee85190ae2026c1df808a80e70084004848f0a9e004418b806509c602442b3853d0016114c01780ff011a0efc0b58c8d044602b414f823100e600dc438408d80ca0044038864b0012153c00f8005005e024c01080010cd60c5c0928b3f06e20172038c02f004200242a780110d1e0efc027c001003e013c002406580ca004400580090a9e) (ReplayFast.packedGroup 6 0x6ea05ac66f0ce20702040c2510101024602483e8807700ec04840af82d602b201dc03b003a03cc055c0f5011b088442087d1084a26ac2f884ca80fb0284081859503a206aa01dc08d007602fc412403b811a00ec00e807d011a20b400481d902b223ac2fc805f027605bc050810311b606ac29082f903b901f6046807d007703cc01d809280fb0074046882d03b2077c34785f101e6017c110807c811b0244004808d01e6007410f82590d66029e00e85f900be215c46383ab11b6009445e408d811a024643780090d66113a027c461009d023600e808d0d66034a047c221088a210428e8aa6811b02640ec81df0d1e17c43b880f3007e017c1108595118e149c46d406382be02dc127807280ab062c0cc4033826a0c02010c0dd0339007600e8020804b07640e1868f0132002429385950b22068432c84df059602b40c58dca803b00743558024803b25040468025003a00cc03188b50446026c467833702b61ac40d88cb51b7a0152031c063107e3b74046c0250066023c1db808c811f0e8c019808f0756233c0488633010a32d2048c18d0049023e0128033011b1ac4632408582a601a60b3839a80c70074019868b011d0096019868b004a002400e8091082622d441f805f1db62502012c009004a00744ae83ab076e233c05981d90d5210340348037835608e42164025803a104c45a83350012024441f80331202204c16682691b6a153c4a08de7030600fc01b81ab0a7a25ec1e88153018e05443948731121e233c05780250e821b4c08686cb15520e2a01bc03f035614f460e8153018e061446781fb075a059404180730202001e00382ad0279009e0a981a6803b00740138b69006e20fc4a0805780be021201bc02716d2007401b83bf1dbe233a02ac169129500de0138b69003a31d445a880f12ba00dc35881f8806f203c4ae837308561aa40a74027803a21f4019805f0452319416682691b6a2504013883f1bce19f43e887c7135625e44bd8c5f116a233c01b8272804f00cc632801d10fa0e8445a86b1004d007643e803300be240440983a300ae02545b483b70756233c00e80f10cfa27f43e887c70cce0cd419c833b0e3a25e41058c51116a087465a8307182a1da46718450803b015c1d588cf076e21f41d1803300be20fc0e380ab116a015400e80b501ba1ac465a802f03dd007600481d90a4600744ae8595037e028202ac05f10fa015c33e87d10e3a0eac4678b69074600cc02a86ab02a610b417e8ca7047e022c21380a70af206aa02ac009003a01544ae40578066319402b88b50d62023201bc94101e204cc02f8237191a0bac47d821d02da0afc1608299015a03fc47b89c30f4a246c21f8063006d023601982cd04d236d41398c6480af017c43e83a30066015c06c867d0fa226ac3e2817f026631941a9837d0d6200cc16682691b6a319412f854f011a095c0d28c1d01660c7421840d980660b341348db518ca20fc358800b8a9e07e4005405780660b341348db51282319443e805f1202204c4a5867d01b2015c45a86b104e5015e07887d10daa0cd40948057070903660198c65107e1ac406c412b832614ec18e820d018e10b206cc3a1116a017c43e83a300660b341348db50cfa1f140bf8c6504be153c0fc808d119e0eb4354803f0a7a16542cb81610a4e03e418e8073028610c2046c275003a25540bb4055847e2d4a019c05f128200cc095803500aa075c00188cf04d622d202ac941025600d407a887d00aa0e8c11483bf17b6233a02ac12b001221f401a895d006603640468493004e09c439788b5066e1b4402a88ce81b300cc095894110fa1a3c158894b027e00d406c83a1063a22d401383ad119e07fc11983c2825704ac0c6c6b112b905de0df824d172104ae4a0803300be022c33e812b0f8a03d40bf81b1101e22d4118887d019a2e4430783d10d56069a095c941042e00cc06c849b0922017c33e84250e66083c1d1868f101e05dc45a8089046202d2019c94101b2177c24d849100be2404409883f1bce00cc4ae8009042e06340688b69042a089433e87c70e6625e41d587110572140c467897502561104085891a831b00cc4ae8009128220fc06c849b092208a418b81770112083c068408985520dac1328263052e06440ca818d01060224056842d16f61262019c6b1006600d60ec8210806720fc01a868f077e00ca01ac83f01b2126c248853f0d1a00d413b83ad119e07fc18f86a902a509de29f89411bce378201ac94100be00d2138c05f160103664a080d91b6a086c02f827104ee151c358895d04f220fc06b803501a2233c15083170552083c25c826284f303d402f867d084a1ccc1d688cf02a6049213bc21b12520e8c11483bf119e0cdc74a88b5174621f400180d5107d09c63558183801209c206cc27904ee08b402f894101ea151c0c1868f0a6e06ac0a980d9119d060e1d18277045a25042a3818284f31aac13bc22d0012153c4ae868f12820efc467826d116a09ce354826f807e026a136c05f04d726343c642678c1e03340244261839a02b212bc42908560b3c5be425583f6337a129c329018d057e0c48e5102be0e6a127c083015909361e881a6848f13843284245829e069a120c14f0282069a11ec5230342395a11cc1a113bd066e05081aa809f065c02782c282df015c33e8a0717ed0536197842e8293))) (q (q (ReplayFast.packedGroup 6 0x1ac4475804903f9003e42087c713ba13d43e889ab03e2016c4bc871d0f8a1df40bf87f7097e2294054833519b6039427c854109fa112401285f1001e07b4347402589ea236c46b87f7042600b2005c007003a03cc4168025006e002c45e4037905a00dc42087c700b627744bc87d113561f14110805f11ae1fdc19b834d01ca13e42a084fd036a11242d689a30d0e1ae43d586b10bf9002e0ef8111006607ac0f6800a806f21043e3805b13ba25e43e889ab0f8a1df43fb8221097e236c02f88d70992084c2dc85b50996112427d85a501ca1bd44ba875708be080a012c8410fa21c744d587c502fe1fdc11084bf105a02a401288410f8e25e44ee805b0fee08844528cdb01ca150427c84fd089212fc3e889ab0f8a05fc38e80a90efa236c46b82130b6a1694016c6b1012e23ac4718267072d009642087c712f2277402d87f70442229466d80e50a8213e427e844901ba0cd43e889ab0ef21f1402f81df11ae17c42d689a30bc6003c0f6800b117a04b40c0400b8016018a007c8a50efa236c46b87f7009e065c2f788e30512025c11d84c68017072c0214007805a001c005801d0012006c00782290746215a007c255018e003a00fc15d034d002e016800b003a0efc0d8817b004a08a2008c0531289002e003802d0016003e05381a6801700b40a980c703f6001c21880c90176002c0a7802d019602fc00e400b83b201cc077819e800f00b4007841903360efc00e800b000e0ddc00f8092801f001c016800b0012006c00e80110072003c0598036807300b4008800b000e0ddc049801d007200ee07480ec807306ac11c809e802300b4005800706ee024c004801d02a61084008868f003e028408185970bd2034a00fc009003617e402f867d0fa226ac5ba81051195004601681530016001c004801b003a0764007c17b075e215a003c02d00160ddc049801d0452003c050819b02a6061c06381850842007c3478597059a02f40038011041a3114039401f801e066c0a98377012600440ec400f86ee024c1b8800f010e007c008c0d702f5003e114837701260dc40a98187018e1084097801102f603fc01c800f06ee08a40a980c70842004407f8371030e04bc2a7817301820b3404e80db00da126201cc0c7030e054c1e88229007e04dc0b980390d1e09a416682e501fa2c3a01cc2290d12036c04e80c105361262008c1d900ea003e49a83a90b2d002e016801d00160dcc049800f002206c41df817b004b363400e4011805a024c0a7826f048a066c04d81a1001e0044012868f0be2007402f806b00b10096016814f0336009403c80c0804b00b4007814f033621fc02e4011801207640598035085a17a450282cb002212ec1868073033e0e64581400f805a053c114803901662df417580d480170df400581ab007e0684016800b00be00240fc8039003a069c01d886b018a22e44578221077e003c2fc88c7004a22a201dc01d005a002c0d3803b036207e467d8038807700fc0d0802d0016017c00481f90072007421682ed054a032405d803b001e02dc0bd400f87360e640b8800f061900ee0ec80730286164201cc02d045210b418e81a10355002e1be802d0842054c00e803b019e02940058523020601f40ed81d902f60ebc01c8065067a065c5d1878e814b00ec0168153014a03161718038814b00b406380cf0232118c00485dd007610642108153003a01940528197018a00240ec80350b2e034e32c82ca819f00ec01680c702a600740508137019e076405fc17b075e02fc01c40cf80120074033824b00ca21ac4578031115101960048065019e046c4a240cf8012019408d805280cb234c659886c807700b40998419084206140638153003a01940bd80cf0232034c01d88af11520eb404740d380be02de19e826b016e21da067c0a1007e031445782e5139e055a062c17b017f02fc43b83ad170502fe136817a816f0884504406583b20192043c2c5010d007e150801e80eb020c106807500e5029e215842903ce1d8a04fc0b3036610b204cc11d1b9100ee435882506e607e401d4087816600342164079832e069a033c4df122101960418073041a03ec0a181a903b900ee0a3831d0342026a016c03b005a0024359801a802f118c00b808080c3183c0db40439ca2057c05b80ac805b010c416802d007600740798009003617e402f8086808703cc01d825d016a00b400e806b0076002400d802d003a089c053402d80be007401d80090036235c3fb80f3005a20b433e87c50fa21f1c0bf879f135625e402181a5048602fc221833500ca01e447188db014214840d58afd0a31010e078805f0012077c0ec868f0be21dc416680671b3a00fc29e817911b6083c00281ab02ce06f424e815d0c1e10240568b1d036e101a016c05f003a00ec12e806101ea010c45281c109da1f0433e844511b6149c037802d03ca3562016c37503d2027c01640438076018402f801d00ca238c0508523020606ac03e860f05f203140cb85a30086236c08c80ad047a062422c817b0b7a30ec3c6404388d2010c28a406581ea017c00e803b17ba19f429f87d1135627ec726878d074605ec34780650ee200fc0d540618012077c0ec80990d1e1dc4166803f0a7a05e400281ab0b2a165c0b381bd02ba149c07c840700e6094403040bf83fa0bac01981350782033c0d5839b0142) (ReplayFast.packedGroup 6 0x10b413380230c9d004e0028007005a001c00b8005000600740098877104a00ac107801b001a097c1548317002a0094044821b045a039c1324013801a056c35882c5001a113c12f8317002a009400982910106064406383de8027003416280130015005e0028007002e00b6045801a802f001c00d8005002e071c001800d04be0aa410d822d085a00b43c740338256064c1304031866a088430781a707a22e444d987370c6e28f2016c0c7028231f4011c0330915004e04481411bad000e0098003000a022c00e8227000e003c712401380060014045801d000e004c01186b10053210c02789448047000c002808b00c6113a009c005000e071c00b86b1000a000c0458945003a001c0028003011606c400d808d108203743e889ab156a234c0a98027004601e400f842d061a0a940428013017606bc0394023800a054c4974019818e073c016400b885210c40e680c6800700c40028003081a001c00e86b10046011400c800a8047087c33685a3009e008c33e400b800a06c400e80070d620974001840d008a210c0c7802900162272018c005003a001c00180310cda00dc07480b8806f011467d8828806319b42d1840d044e00c433e802b00471f143e887c7012a1e7c4d589dd06a23a74011823480631ac422781b1081a2094022832b031e22741d5882b004b054c0d98055085a06ac0dc8260802b06140cc4003800e1ac4001801d043e00140038015001e00dc00cc007003a087c00783b704ba048a00ac005003a071c0d880150022053c1b9842a802b00140d8825d02660074407845500522e8c005c0310129000e003801d000a002c227802519f6000c01c886a8007007400380050016113c0128015003233ec00188ae802b21cc67d8014804b113c0d88017101e21cc3f38455044e12fc04a8aa68033089c2a3822f0cce335a005c0070d6200740038005004a04cc0058019043e003c01bc245128a051401b401988d20062019c187018e28441234019803a087c3368007076e003c00c87ef0065006600e877900321ca43cf8040801700140058025089e00e4089801c807300dc0a28244806f0dcc0a78a99029a02640564019844e0cd43bc80191d3e1ca43978df702fe1b442fa814b155606b40934025800e1ac400281c7003a0094008814f06e600b60d8842a8023004445c4025800a002c0e38133005a053c1b98024805b11a4014c005081a06c40c7801d044e19b4264867d18ea17c410383ab043608b4436878f0282009a012c42f01322842005c00704ba002c00dc6b1089d002e00e8007000a005c037837700060cac2eb800b11a200a412d81c903c6083c0a281e10c9e068c26785f10abe29b43cd8791003a16142a38cfb115d005e0e38377036210ac129817480170cac2eb8029085d001601c801d002e0094002803b10590016079800b04ba00e405a800511b6235c3fb8017004a001c00e8547022d001600386b1003a00e400b80250016001c00d802d006e01244168227076e2a4c0258149016200140e280ad02fa0dec08740378072007401280170fee11a4016882d0cda089c1db867d00ae0812016c039003a005c01283b7044e002c12e80b508d21fdc003802d038234f4019c2050cf900b600e802519f6005a014ca4904b5005e0038029007220b4012800b003a017c113801711d617e406f8856802f03cc41682270fee12fc46d8017114a00ac0248149016204c4057402b899217c40684017905a089c3fb84bf11b603c416a80170b02012401f88e3000a189402940298072001c70380f3003a009401c822700160974003802b114a07041ba85050052236c23185291b520202014c00b06ea00e4012806f005a07ac0198047006e069c0a2805b17be00a201bc025001605ac0be8028806705240b58814805b09246c28aca8057089c12e80b50fee12fc46d85d7002e01240a4805101620014471855f038a02b40c58071117a11646388b74802f089c2648c750be20e8c1d5868f021622f40f68055028202b40c481a6802b22a400b85050029009600386b50016001c00e80630036097c048805f004a20b433e87c50fa21e7c4d586d5005a229401581a5149a04d40fe81070c1e06dc1b7402b905a017c33e87c713ba25e446b87f703be00cc34788bd01e614fc05181ed066e27f402e82b91cd61c44015402d800e00740058063004a20b400d825f0122017c33e87d10daa26ac3e2817f13960d4c19a837b005a07cc0e980e9034a04e44fd804b041e045413e40258036097c4e5825d006e22940e08505004a03cc1ba809100be2eac07a8773119a1e7c46d806f0bae08040308284804b097c0ef868f03da00bc01240378036097c04889cb06a600b4079805f0a8e03d433e89db0e6610943e2844507460eb4107817f11b622f403785d7022a0a02016c25f03be1a3c0f68141005900ce0ef8111026a00dc019804307361dc402c80c280c71ac4003405d889a08ac4fc405b83960754056405982c60274246400b801600e4437400b803a002c02780f280a705a4061404f81e2023201fc04908ce3862005c00b00731ad40034037826a01a2016c1a7000a071417d40258282069c002816b0af1002e005801d000e0884079800f81ea151c6ec88408017001c00e800b079a03cc41688410fa226ac0f88ab5117a003c09a839b004a22dc09081f6804b)) (q (ReplayFast.packedGroup 4 0x21dc41c805f1a8a0b140ad88af0d62113c12f83170cfa1f444d589fb034a083c0a9839904c62e3c25c8320801f001c002801d005a151c02f867d0f8e25e40718c810b461f143cf8e9d13ba351469e87331baa2ba402e83ad04321aec0bd875708ba0e1c30780268017000400e8011000a000c00583a1000e0884007801301163892009c007003a088400788af019a183c0188005003a048c1d6802702f50046002800300160e84003801d10ee0044016400b86ee002a008c54701ea017c33e89db0f8a1f1c399843302fe1e7c4bc8dd5075a00f427f821902f610e40a98125089d002e03f835f03ea031a000c003000a0074009825d00020044005837d029e026c03c801f002a0114027807b04d2086a00ac00d005e00ca005c00d0016032c00c831c8023001c000801d002600140088221099217c410d822d00f61ac44a282410411004600e804f044221045d78045040e20a2000c0070d620014008808b038e0074009825d00060034003894510360424420808d0f8e037407b80e512f227742a084f909fa112400a8689005e06bc633800100f1005640d80eb0d1e14bc2f887f50b6900460028003074200740098007002a1ac40084001800600140068153030e031c18e80830001005600280030742071c12e800d081a18cc12f82a9031e) (q (ReplayFast.packedGroup 3 0x1e00086a9000d002e00086ad0d520382002c009123d000e00086a9000a007400180090052113a003c009089d001600180010d5a038400283b7003a089c004844f000e002c08f83bf00ed002e48f808f1289001e45c844f003a2494002c01d000a000c00380090051001e00086ad000a000c07080090362076401a89450be2007411380010cd6231c48f811f1222019c45c84c505962cc446983ab17050016227800900071aac000c001000e00740058003000a20e44038d45108208840e987d10f8e26ac36a89dd14be132c1a6804d19d2199419c8d20800b0004005801d000635140464003800e000c0028229001e) (ReplayFast.packedGroup 2 0x435580150016005c009800f0166000c0068007000219ac00e800903b21a3c08480110be20f5c46380050a4e165466d853b0041005e00e8007009e024a007c00f002b0004004815480271aa4000400f801e001a008c009074222e2007c0ab0039)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2271985 : (runProg 6 (evenMask 217) (s2271985,get4 s2271985 0) p2271985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h28 h44 h52 h60 h64 h122 h126
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2271985 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3916,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u1 Z814 1),Z1595,Z2783⟩,⟨⟨Z285,Z3995,Z285,Z285⟩,Z1019,Z1867,(R u57 Z3117 57)⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4091 u114 114),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,Z1189,(R (R Z2141 u44 44) u58 58),Z3439⟩,⟨Z679,Z1447,Z2439,Z3719⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3938,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u26 Z879 26),Z1638,Z2839⟩,⟨⟨(R u71 Z322 71),Z4016,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1064,(R u37 Z1908 37),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z529,Z4113,Z529,Z529⟩,Z1221,Z2254,Z3524⟩,⟨Z703,(R (R Z1499 u89 89) u125 125),(R Z2487 u128 128),Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3955,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z932,Z1723,Z2889⟩,⟨⟨(R u71 Z366 71),Z4052,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1112,(R u37 (R u7 Z1971 7) 37),Z3322⟩,⟨⟨Z579,(R (R Z4134 u106 106) u114 114),Z579,Z579⟩,(R u57 Z1251 57),Z2330,Z3589⟩,⟨(R u71 Z748 71),Z1534,(R Z2618 u52 52),Z3841⟩⟩,⟨⟨⟨Z179,(R Z3974 u114 114),Z179,Z179⟩,(R (R Z992 u28 28) u52 52),Z1799,(R u57 Z2925 57)⟩,⟨⟨Z444,(R Z4070 u106 106),Z444,Z444⟩,(R u7 Z1146 7),Z2056,Z3375⟩,⟨⟨Z629,Z4158,Z629,Z629⟩,Z1373,Z2383,Z3658⟩,⟨Z788,Z1571,(R u37 Z2703 37),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3922 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z843 65),Z1604,Z2795⟩,⟨⟨Z290,Z4002,Z290,Z290⟩,Z1023,(R u37 (R Z1888 u5 5) 37),(R u126 (R u122 Z3201 122) 126)⟩,⟨⟨Z494,Z4095,Z494,Z494⟩,Z1199,(R Z2191 u44 44),Z3454⟩,⟨Z683,Z1469,Z2463,Z3737⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3943,(R u65 Z64 65),(R u65 Z64 65)⟩,Z883,(R Z1654 u128 128),Z2850⟩,⟨⟨(R u71 Z331 71),Z4038,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1073 u69 69),(R u101 Z1932 101),(R u64 (R u60 Z3269 60) 64)⟩,⟨⟨Z540,Z4118,Z540,Z540⟩,Z1225,(R (R Z2270 u106 106) u124 124),Z3563⟩,⟨(R u7 Z713 7),Z1503,(R u57 Z2499 57),Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3961,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z945,Z1729,Z2898⟩,⟨⟨(R u71 Z370 71),(R Z4056 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1123,(R u101 (R u71 Z1997 71) 101),Z3327⟩,⟨⟨Z595,Z4140,Z595,Z595⟩,(R (R (R u26 Z1310 26) u28 28) u58 58),Z2347,Z3603⟩,⟨Z758,(R u126 Z1541 126),(R Z2643 u113 113),Z3860⟩⟩,⟨⟨⟨Z184,Z3980,Z184,Z184⟩,Z997,Z1818,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u26 Z452 26),Z4074,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u71 Z1161 71),Z2060,Z3386⟩,⟨Z637,(R (R Z1390 u89 89) u123 123),Z2411,Z3666⟩,⟨Z795,Z1581,(R u101 Z2729 101),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3926,(R u65 Z32 65),(R u65 Z32 65)⟩,Z865,(R u64 Z1615 64),Z2807⟩,⟨⟨(R Z297 u69 69),Z4006,(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z1046 u5 5),(R u101 Z1892 101),Z3211⟩,⟨⟨Z509,Z4103,Z509,Z509⟩,Z1209,Z2201,Z3500⟩,⟨Z693,Z1475,Z2472,Z3762⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3947,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z912 u90 90) u114 114),(R Z1658 u128 128),Z2858⟩,⟨⟨(R u7 Z339 7),Z4042,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1091,(R u101 Z1936 101),(R u64 (R u60 Z3281 60) 64)⟩,⟨⟨Z545,Z4122,Z545,Z545⟩,Z1229,(R u37 Z2278 37),Z3569⟩,⟨(R u7 Z725 7),(R u26 Z1511 26),Z2560,Z3821⟩⟩,⟨⟨⟨Z157,Z3966,Z157,Z157⟩,Z952,Z1735,(R Z2909 u128 128)⟩,⟨⟨(R u1 Z398 1),Z4060,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1127,Z2035,Z3335⟩,⟨⟨Z599,Z4146,Z599,Z599⟩,(R (R (R u26 Z1314 26) u28 28) u58 58),Z2359,Z3620⟩,⟨Z770,Z1553,Z2679,Z3864⟩⟩,⟨⟨⟨Z189,Z3986,Z189,Z189⟩,Z1002,(R (R Z1842 u44 44) u52 52),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u26 Z456 26),Z4080,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u71 Z1169 71),(R u57 Z2074 57),Z3408⟩,⟨(R Z647 u69 69),Z1425,Z2418,Z3696⟩,⟨Z799,Z1585,Z2753,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3930,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u26 Z873 26),Z1633,Z2833⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4010,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1054,(R u101 Z1899 101),Z3226⟩,⟨⟨Z522,Z4107,Z522,Z522⟩,Z1215,(R (R Z2219 u105 105) u123 123),Z3509⟩,⟨Z699,(R (R Z1495 u89 89) u125 125),Z2483,Z3780⟩⟩,⟨⟨⟨Z88,(R Z3951 u106 106),Z88,Z88⟩,Z917,(R u37 (R u1 Z1678 1) 37),(R u64 Z2874 64)⟩,⟨⟨(R u71 Z362 71),Z4046,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1102,(R u101 Z1940 101),Z3318⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4130,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u57 (R u26 Z1244 26) 57),(R u101 Z2311 101),Z3575⟩,⟨(R u71 Z740 71),(R Z1524 u62 62),(R (R Z2567 u52 52) u58 58),Z3829⟩⟩,⟨⟨⟨Z162,Z3970,Z162,Z162⟩,Z966,Z1765,(R u57 Z2921 57)⟩,⟨⟨(R u65 Z424 65),Z4066,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1137 7),Z2052,Z3351⟩,⟨⟨(R Z621 u5 5),Z4152,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1358,(R u126 Z2371 126),Z3645⟩,⟨Z782,Z1560,(R (R Z2694 u114 114) u124 124),Z3880⟩⟩,⟨⟨⟨Z264,Z3991,Z264,Z264⟩,Z1009,Z1858,(R u57 Z3014 57)⟩,⟨⟨Z462,Z4087,Z462,Z462⟩,(R u71 Z1175 71),Z2126,Z3430⟩,⟨Z662,(R (R Z1442 u90 90) u124 124),Z2430,Z3713⟩,⟨Z803,Z1590,Z2766,Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3919,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z823 1),Z1597,(R u126 Z2788 126)⟩,⟨⟨Z287,Z3998,Z287,Z287⟩,Z1020,Z1868,(R u57 Z3118 57)⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4092 u114 114),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,Z1193,(R (R Z2143 u44 44) u58 58),Z3445⟩,⟨Z680,Z1456,(R u64 Z2449 64),Z3721⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3939,(R u1 Z45 1),(R u1 Z45 1)⟩,Z880,Z1644,Z2841⟩,⟨⟨(R u71 Z327 71),Z4034,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1067,(R u37 Z1910 37),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z531,(R Z4114 u106 106),Z531,Z531⟩,Z1222,Z2256,Z3530⟩,⟨Z704,Z1500,(R u57 Z2490 57),Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3956,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z935,Z1724,Z2891⟩,⟨⟨(R u71 Z367 71),Z4053,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1118,(R u37 (R u7 Z1973 7) 37),Z3323⟩,⟨⟨Z588,(R Z4135 u106 106),Z588,Z588⟩,(R u57 Z1253 57),Z2336,Z3593⟩,⟨(R u71 Z749 71),(R u126 Z1535 126),(R Z2619 u52 52),Z3854⟩⟩,⟨⟨⟨Z180,Z3975,Z180,Z180⟩,(R (R Z994 u28 28) u52 52),Z1813,(R u57 Z2926 57)⟩,⟨⟨Z447,Z4071,Z447,Z447⟩,(R u7 Z1148 7),Z2057,Z3382⟩,⟨⟨Z631,Z4161,Z631,Z631⟩,Z1384,Z2388,Z3661⟩,⟨Z790,Z1572,(R u37 Z2708 37),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3923,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z849 65),Z1605,(R u126 Z2799 126)⟩,⟨⟨Z293,Z4003,Z293,Z293⟩,Z1025,(R u101 Z1889 101),(R u126 (R u122 Z3202 122) 126)⟩,⟨⟨Z496,Z4096,Z496,Z496⟩,Z1200,(R Z2193 u44 44),Z3458⟩,⟨Z685,Z1470,Z2465,Z3745⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3944,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u26 Z884 26),(R Z1655 u128 128),Z2853⟩,⟨⟨(R u71 Z332 71),Z4039,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1074 u69 69),(R u101 Z1933 101),(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨Z541,Z4119,Z541,Z541⟩,Z1226,(R (R Z2273 u106 106) u124 124),Z3564⟩,⟨(R u7 Z716 7),(R u26 Z1505 26),(R u57 Z2503 57),Z3810⟩⟩,⟨⟨⟨Z141,Z3963,Z141,Z141⟩,Z947,Z1730,Z2901⟩,⟨⟨Z386,Z4057,Z386,Z386⟩,Z1124,(R u101 (R u71 Z1999 71) 101),Z3328⟩,⟨⟨Z596,(R Z4141 u114 114),Z596,Z596⟩,(R (R (R u26 Z1311 26) u28 28) u58 58),(R Z2353 u62 62),Z3610⟩,⟨Z759,(R u126 Z1542 126),(R (R Z2644 u113 113) u123 123),Z3861⟩⟩,⟨⟨⟨Z185,Z3982,Z185,Z185⟩,Z999,Z1822,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z453,Z4075,Z453,Z453⟩,(R u71 Z1163 71),Z2061,Z3388⟩,⟨Z641,(R (R Z1391 u89 89) u123 123),Z2412,Z3670⟩,⟨Z796,Z1582,(R u101 Z2736 101),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3927 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,Z868,(R u64 Z1616 64),Z2811⟩,⟨⟨(R Z298 u69 69),Z4007,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1047 u5 5),(R u101 Z1895 101),(R u64 Z3219 64)⟩,⟨⟨Z512,Z4104,Z512,Z512⟩,Z1210,Z2214,Z3501⟩,⟨Z695,Z1476,Z2476,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3948,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z914 u90 90) u114 114),(R u37 (R u1 Z1666 1) 37),Z2859⟩,⟨⟨(R u7 Z340 7),Z4043,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1094,(R u101 Z1937 101),(R u64 (R u60 Z3282 60) 64)⟩,⟨⟨Z546,Z4123,Z546,Z546⟩,Z1231,(R u37 Z2285 37),Z3570⟩,⟨(R u71 Z733 71),(R u26 Z1512 26),(R (R Z2562 u52 52) u58 58),Z3823⟩⟩,⟨⟨⟨Z158,Z3967,Z158,Z158⟩,Z958,(R (R Z1759 u106 106) u114 114),(R Z2910 u128 128)⟩,⟨⟨Z410,Z4061,Z410,Z410⟩,Z1128,Z2048,Z3337⟩,⟨⟨Z602,(R Z4147 u114 114),Z602,Z602⟩,Z1341,(R u126 Z2365 126),Z3632⟩,⟨Z771,Z1554,Z2680,Z3866⟩⟩,⟨⟨⟨Z192,Z3987,Z192,Z192⟩,Z1003,(R (R Z1844 u44 44) u52 52),(R u57 Z3010 57)⟩,⟨⟨Z458,Z4083,Z458,Z458⟩,(R u71 Z1171 71),(R u57 Z2076 57),Z3412⟩,⟨(R Z649 u69 69),Z1426,Z2420,Z3707⟩,⟨Z800,Z1586,Z2754,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3931,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u26 Z875 26),Z1634,Z2834⟩,⟨⟨(R u71 Z319 71),(R Z4011 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1056,(R u101 Z1901 101),Z3237⟩,⟨⟨Z523,(R Z4108 u114 114),Z523,Z523⟩,Z1217,(R (R Z2220 u105 105) u123 123),Z3512⟩,⟨Z700,(R (R Z1496 u89 89) u125 125),(R Z2484 u128 128),Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3952,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z919,(R u101 (R u65 Z1692 65) 101),(R Z2882 u52 52)⟩,⟨⟨(R u71 Z363 71),Z4049,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1104,(R u101 Z1941 101),Z3319⟩,⟨⟨Z575,Z4131,Z575,Z575⟩,(R u57 (R u26 Z1245 26) 57),(R u101 Z2317 101),Z3577⟩,⟨(R u71 Z742 71),Z1528,Z2594,Z3830⟩⟩,⟨⟨⟨Z163,(R Z3971 u106 106),Z163,Z163⟩,Z969,Z1773,(R u57 Z2922 57)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4067,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u7 Z1139 7),Z2053,Z3352⟩,⟨⟨(R Z623 u5 5),(R Z4153 u114 114),(R Z623 u5 5),(R Z623 u5 5)⟩,(R Z1363 u28 28),(R u126 Z2375 126),Z3651⟩,⟨Z783,Z1564,(R (R Z2697 u114 114) u124 124),Z3881⟩⟩,⟨⟨⟨Z267,Z3992,Z267,Z267⟩,Z1011,Z1861,(R u57 Z3015 57)⟩,⟨⟨Z467,Z4088,Z467,Z467⟩,Z1177,Z2135,Z3432⟩,⟨Z668,(R (R Z1443 u90 90) u124 124),Z2432,Z3715⟩,⟨Z804,Z1591,Z2772,Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3920,(R u65 Z21 65),(R u65 Z21 65)⟩,Z833,Z1598,(R u126 Z2793 126)⟩,⟨⟨Z288,Z4000,Z288,Z288⟩,Z1021,Z1869,(R u57 Z3123 57)⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4093,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,Z1194,Z2170,Z3446⟩,⟨Z681,Z1457,(R Z2457 u44 44),Z3722⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3940,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u26 Z881 26),Z1646,Z2843⟩,⟨⟨(R u71 Z328 71),Z4035,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1070 u69 69),(R u37 Z1911 37),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z535,(R Z4115 u106 106),Z535,Z535⟩,Z1223,Z2258,Z3531⟩,⟨(R u7 Z707 7),(R u26 Z1501 26),(R u57 Z2493 57),Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3959,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z940,Z1726,Z2892⟩,⟨⟨(R u71 Z368 71),Z4054,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1119,(R u37 (R u7 Z1974 7) 37),Z3324⟩,⟨⟨Z593,(R Z4136 u106 106),Z593,Z593⟩,(R u26 Z1305 26),Z2340,Z3596⟩,⟨(R u71 Z751 71),(R u126 Z1536 126),(R (R Z2641 u113 113) u123 123),Z3858⟩⟩,⟨⟨⟨Z181,Z3976,Z181,Z181⟩,(R (R Z995 u28 28) u52 52),Z1814,(R u57 Z2927 57)⟩,⟨⟨(R u26 Z450 26),Z4072,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u7 Z1149 7),Z2058,Z3384⟩,⟨⟨Z632,Z4164,Z632,Z632⟩,(R Z1388 u89 89),Z2394,Z3663⟩,⟨Z791,Z1579,(R u37 Z2712 37),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3924,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z859 u89 89) u113 113),Z1606,(R Z2802 u114 114)⟩,⟨⟨(R Z295 u69 69),Z4004,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1028,(R u101 Z1890 101),(R u126 (R u122 Z3203 122) 126)⟩,⟨⟨Z499,Z4101,Z499,Z499⟩,Z1201,(R Z2194 u44 44),Z3469⟩,⟨Z687,Z1471,Z2466,Z3746⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3945,(R u65 Z67 65),(R u65 Z67 65)⟩,Z891,(R Z1656 u128 128),Z2855⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4040,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1075 u69 69),(R u101 Z1934 101),(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨Z543,(R Z4120 u114 114),Z543,Z543⟩,Z1227,(R (R Z2275 u106 106) u124 124),Z3566⟩,⟨(R u7 Z722 7),(R u26 Z1506 26),Z2547,Z3811⟩⟩,⟨⟨⟨Z155,Z3964,Z155,Z155⟩,Z948,Z1732,(R Z2906 u128 128)⟩,⟨⟨Z387,Z4058,Z387,Z387⟩,Z1125,(R u101 (R u71 Z2000 71) 101),Z3331⟩,⟨⟨Z597,Z4142,Z597,Z597⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z2355 u62 62),Z3613⟩,⟨Z764,(R u126 Z1546 126),(R Z2645 u123 123),Z3862⟩⟩,⟨⟨⟨Z186,Z3983,Z186,Z186⟩,Z1000,Z1831,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u26 Z454 26),Z4078,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u71 Z1165 71),(R u57 Z2067 57),Z3390⟩,⟨Z644,(R Z1392 u123 123),Z2414,Z3689⟩,⟨Z797,Z1583,(R u101 Z2742 101),Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3928 u114 114),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u26 Z869 26),(R u64 Z1622 64),Z2829⟩,⟨⟨(R u7 Z304 7),(R Z4008 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1051,(R u101 Z1896 101),(R u64 Z3220 64)⟩,⟨⟨Z514,(R Z4105 u106 106),Z514,Z514⟩,Z1212,(R (R Z2217 u105 105) u123 123),Z3505⟩,⟨Z696,Z1487,Z2479,Z3775⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3949,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z915 u90 90) u114 114),(R u37 (R u1 Z1672 1) 37),Z2862⟩,⟨⟨(R u7 Z341 7),(R Z4044 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1098,(R u101 Z1938 101),(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4124,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u57 (R u26 Z1239 26) 57),Z2299,Z3572⟩,⟨(R u71 Z736 71),Z1514,(R (R Z2563 u52 52) u58 58),Z3824⟩⟩,⟨⟨⟨Z160,Z3968,Z160,Z160⟩,Z961,(R (R Z1762 u106 106) u114 114),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z415 65),Z4064,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1129,Z2049,Z3339⟩,⟨⟨Z605,Z4148,Z605,Z605⟩,Z1353,(R u126 Z2369 126),Z3641⟩,⟨Z776,Z1558,Z2683,Z3868⟩⟩,⟨⟨⟨Z247,Z3989,Z247,Z247⟩,Z1004,Z1852,(R u57 Z3012 57)⟩,⟨⟨(R u26 Z459 26),(R Z4085 u106 106),(R u26 Z459 26),(R u26 Z459 26)⟩,(R u71 Z1172 71),(R u57 Z2080 57),Z3424⟩,⟨(R Z651 u69 69),Z1428,Z2424,Z3708⟩,⟨Z801,Z1588,Z2760,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3932,(R u1 Z39 1),(R u1 Z39 1)⟩,Z876,Z1635,Z2836⟩,⟨⟨(R u71 Z320 71),Z4012,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1058,(R u101 (R Z1904 u69 69) 101),Z3257⟩,⟨⟨Z525,Z4109,Z525,Z525⟩,Z1219,(R Z2221 u123 123),Z3515⟩,⟨Z701,(R Z1497 u125 125),(R Z2485 u128 128),Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3953,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z922,(R u101 (R u65 Z1698 65) 101),Z2886⟩,⟨⟨(R u71 Z364 71),Z4050,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1105,Z1957,Z3320⟩,⟨⟨Z576,(R Z4132 u106 106),Z576,Z576⟩,(R u57 Z1248 57),(R (R Z2325 u105 105) u125 125),Z3578⟩,⟨(R u71 Z745 71),Z1529,(R Z2615 u52 52),Z3833⟩⟩,⟨⟨⟨Z164,Z3972,Z164,Z164⟩,Z970,Z1787,(R u57 Z2923 57)⟩,⟨⟨Z440,Z4068,Z440,Z440⟩,(R u7 Z1141 7),Z2054,Z3353⟩,⟨⟨Z626,(R Z4154 u114 114),Z626,Z626⟩,(R Z1364 u28 28),(R Z2377 u106 106),Z3652⟩,⟨Z785,Z1565,(R (R Z2699 u114 114) u124 124),Z3883⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z3993 u114 114),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1017,Z1865,(R u60 (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) 60)⟩,⟨⟨Z477,Z4089,Z477,Z477⟩,Z1182,(R (R Z2138 u44 44) u58 58),Z3433⟩,⟨Z675,(R (R Z1444 u90 90) u124 124),Z2434,Z3716⟩,⟨Z805,Z1592,(R Z2777 u62 62),Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3921 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z840 65),Z1600,(R u126 Z2794 126)⟩,⟨⟨Z289,Z4001,Z289,Z289⟩,Z1022,Z1870,(R u57 Z3124 57)⟩,⟨⟨Z493,Z4094,Z493,Z493⟩,Z1195,Z2185,Z3449⟩,⟨Z682,Z1468,Z2462,Z3724⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3941,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u26 Z882 26),Z1653,Z2847⟩,⟨⟨(R u71 Z330 71),Z4037,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1072 u69 69),(R u37 Z1913 37),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z538,Z4116,Z538,Z538⟩,Z1224,Z2267,Z3547⟩,⟨(R u7 Z710 7),Z1502,(R u57 Z2497 57),Z3792⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3960,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z943,Z1728,Z2897⟩,⟨⟨(R u71 Z369 71),Z4055,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1121,(R u101 (R u71 Z1988 71) 101),Z3325⟩,⟨⟨Z594,(R Z4139 u106 106),Z594,Z594⟩,(R (R u26 Z1309 26) u28 28),Z2342,Z3601⟩,⟨Z754,Z1540,(R (R Z2642 u113 113) u123 123),Z3859⟩⟩,⟨⟨⟨Z182,Z3979,Z182,Z182⟩,(R (R Z996 u28 28) u52 52),Z1817,(R u57 Z2928 57)⟩,⟨⟨Z451,(R Z4073 u114 114),Z451,Z451⟩,(R u71 Z1158 71),Z2059,Z3385⟩,⟨Z635,(R (R Z1389 u89 89) u123 123),Z2409,Z3665⟩,⟨Z794,Z1580,Z2722,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3925,(R u65 Z31 65),(R u65 Z31 65)⟩,Z864,(R u64 Z1610 64),Z2806⟩,⟨⟨(R Z296 u69 69),Z4005,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1032,(R u101 Z1891 101),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩,⟨⟨Z503,Z4102,Z503,Z503⟩,Z1205,(R Z2195 u44 44),Z3477⟩,⟨Z691,Z1473,Z2468,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3946,(R u65 Z68 65),(R u65 Z68 65)⟩,Z902,(R Z1657 u128 128),Z2856⟩,⟨⟨Z334,(R Z4041 u106 106),Z334,Z334⟩,Z1076,(R u101 Z1935 101),(R u64 Z3273 64)⟩,⟨⟨Z544,(R Z4121 u114 114),Z544,Z544⟩,Z1228,Z2276,Z3568⟩,⟨(R u7 Z723 7),Z1508,Z2551,Z3813⟩⟩,⟨⟨⟨Z156,Z3965,Z156,Z156⟩,Z950,Z1734,(R Z2907 u128 128)⟩,⟨⟨(R u1 Z389 1),(R Z4059 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1126,Z2011,Z3333⟩,⟨⟨Z598,Z4143,Z598,Z598⟩,(R (R u26 Z1313 26) u58 58),(R u126 Z2358 126),Z3616⟩,⟨Z769,(R Z1547 u90 90),(R (R Z2646 u113 113) u123 123),Z3863⟩⟩,⟨⟨⟨Z187,Z3984,Z187,Z187⟩,Z1001,(R (R Z1839 u44 44) u52 52),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z455,Z4079,Z455,Z455⟩,(R u71 Z1167 71),(R u57 Z2070 57),Z3401⟩,⟨(R Z646 u69 69),(R (R Z1393 u89 89) u123 123),Z2415,Z3691⟩,⟨Z798,Z1584,(R (R Z2748 u113 113) u125 125),Z3905⟩⟩⟩,⟨⟨⟨⟨Z35,Z3929,Z35,Z35⟩,Z871,(R Z1627 u28 28),Z2830⟩,⟨⟨(R u7 Z314 7),Z4009,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1053,(R u101 Z1898 101),(R u64 Z3221 64)⟩,⟨⟨Z515,Z4106,Z515,Z515⟩,Z1213,(R Z2218 u105 105),Z3508⟩,⟨Z697,(R Z1494 u89 89),(R Z2482 u128 128),Z3776⟩⟩,⟨⟨⟨Z87,Z3950,Z87,Z87⟩,(R (R Z916 u90 90) u114 114),(R u37 (R u1 Z1677 1) 37),Z2863⟩,⟨⟨(R u71 Z361 71),Z4045,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1101,(R u101 Z1939 101),Z3317⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4125,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u57 (R u26 Z1242 26) 57),(R u101 Z2304 101),Z3574⟩,⟨(R u71 Z739 71),(R u26 Z1517 26),(R (R Z2565 u52 52) u58 58),Z3825⟩⟩,⟨⟨⟨Z161,Z3969,Z161,Z161⟩,Z964,(R (R Z1763 u106 106) u114 114),(R u57 Z2920 57)⟩,⟨⟨(R u65 Z418 65),Z4065,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1135 7),Z2051,Z3341⟩,⟨⟨Z609,Z4149,Z609,Z609⟩,Z1355,Z2370,Z3644⟩,⟨Z777,Z1559,Z2692,Z3875⟩⟩,⟨⟨⟨Z261,(R Z3990 u106 106),Z261,Z261⟩,Z1005,Z1856,(R u57 Z3013 57)⟩,⟨⟨(R u26 Z460 26),(R Z4086 u106 106),(R u26 Z460 26),(R u26 Z460 26)⟩,(R u71 Z1174 71),Z2122,Z3427⟩,⟨Z652,Z1437,Z2427,Z3712⟩,⟨Z802,Z1589,Z2765,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3937,(R u1 Z43 1),(R u1 Z43 1)⟩,Z877,Z1637,Z2837⟩,⟨⟨(R u71 Z321 71),Z4013,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1060,Z1905,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z526,Z4110,Z526,Z526⟩,Z1220,(R (R Z2222 u105 105) u123 123),Z3519⟩,⟨Z702,(R (R Z1498 u89 89) u125 125),(R Z2486 u128 128),Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3954 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z926,Z1712,Z2888⟩,⟨⟨(R u71 Z365 71),Z4051,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1109,(R u37 (R u7 Z1962 7) 37),Z3321⟩,⟨⟨Z577,(R Z4133 u106 106),Z577,Z577⟩,(R u57 Z1250 57),Z2329,Z3579⟩,⟨(R u71 Z746 71),(R u126 Z1530 126),(R Z2616 u52 52),Z3835⟩⟩,⟨⟨⟨Z178,Z3973,Z178,Z178⟩,Z973,Z1788,(R u57 Z2924 57)⟩,⟨⟨(R u26 Z443 26),Z4069,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u7 Z1143 7),Z2055,Z3359⟩,⟨⟨Z628,(R Z4157 u114 114),Z628,Z628⟩,(R Z1365 u28 28),Z2382,Z3656⟩,⟨Z787,Z1566,Z2700,Z3895⟩⟩,⟨⟨⟨Z284,Z3994,Z284,Z284⟩,Z1018,Z1866,(R u57 Z3116 57)⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4090,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,Z1183,(R (R Z2140 u44 44) u58 58),Z3437⟩,⟨Z678,(R (R Z1446 u90 90) u124 124),Z2435,Z3718⟩,⟨Z806,Z1594,(R u126 Z2781 126),Z3915⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2271985 ok2271985)
