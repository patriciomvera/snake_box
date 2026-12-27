import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2292856 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100067101294636) (lf 57349) (lf 57349)) (lf 11476983971) (lf 55530505183301) (lf 1007667)) (node (node (lf 918828892453707908) (lf 12885721152) (lf 918828892453707908) (lf 918828892453707908)) (lf 59926672416811) (lf 1958095) (lf 3326229)) (node (node (lf 100615985504407) (lf 139653412798566) (lf 100615985504407) (lf 100615985504407)) (lf 3959857203) (lf 1826911) (lf 3211609)) (node (lf 8117414157133615939724) (lf 103916332482716) (lf 57731273498697) (lf 12214255623))) (node (node (node (lf 2483200005) (lf 12482723892) (lf 2483200005) (lf 2483200005)) (lf 56628540203047) (lf 114912455614661) (lf 1711436586065690684)) (node (node (lf 3288473613) (lf 15435874371) (lf 3288473613) (lf 3288473613)) (lf 103915460010125) (lf 12470404365078690807826) (lf 3309863)) (node (lf 101715631349911) (lf 1396146124410372118) (lf 8265145767599913156766) (lf 3424613)) (node (lf 12819112095) (lf 106115691405487) (lf 16040943787) (lf 15033171975))) (node (node (node (lf 188423) (lf 12214362166) (lf 188423) (lf 188423)) (lf 11879637129) (lf 12175328519692063703106) (lf 141304358904033)) (node (node (lf 3422724115) (lf 139651399532616) (lf 3422724115) (lf 3422724115)) (lf 4228243495) (lf 794711) (lf 3359031)) (node (lf 102815008792731) (lf 94905178124558541550665754) (lf 1153045214564843680) (lf 3539315)) (node (lf 35736342700049) (lf 9371810785588483047582) (lf 69826438291503) (lf 102264782405656))) (node (node (node (lf 110511187435657) (lf 12482895930) (lf 110511187435657) (lf 110511187435657)) (lf 58827831877675) (lf 15906513101) (lf 3350935)) (node (node (lf 10268876947) (lf 14362116182) (lf 10268876947) (lf 10268876947)) (lf 106114751783085) (lf 122060556427418) (lf 3178821)) (node (lf 85835946946058649289785356) (lf 68723570860061) (lf 13134568226422339960868) (lf 3506557)) (node (lf 106113677861009) (lf 141300197728441) (lf 141303419363565) (lf 100066027552796)))) (node (node (node (node (lf 1204357) (lf 13087637548) (lf 1204357) (lf 1204357)) (lf 55528357404707) (lf 13490495621) (lf 3080296)) (node (node (lf 647199) (lf 139650862661696) (lf 647199) (lf 647199)) (lf 90673421238057828838834188) (lf 132506252353741) (lf 3408153)) (node (lf 118209782145171) (lf 3691405347) (lf 69825364418591) (lf 3277149)) (node (lf 2214846491) (lf 35738356244511) (lf 16175145191) (lf 12885426183))) (node (node (node (lf 10000343173) (lf 13422362676) (lf 10000343173) (lf 10000343173)) (lf 12282290339) (lf 1044949476249747652) (lf 2089087)) (node (node (lf 9731940489) (lf 1015875) (lf 9731940489) (lf 9731940489)) (lf 6936768500368374268044) (lf 1761367) (lf 3457325)) (node (lf 828750302635278484) (lf 104465954168998) (lf 6510338141) (lf 3457383)) (node (lf 14966579355) (lf 106115691372703) (lf 68726792478765) (lf 15435874311))) (node (node (node (lf 1237127) (lf 13893025846) (lf 1237127) (lf 1237127)) (lf 15637815461) (lf 1925325) (lf 141304291786976)) (node (node (lf 10134659219) (lf 15034081376) (lf 10134659219) (lf 10134659219)) (lf 11745452199) (lf 794649) (lf 3506487)) (node (lf 102815008776339) (lf 104466222637210) (lf 6778806307) (lf 3424633)) (node (lf 88521357631641) (lf 35738356162593) (lf 140203907735787) (lf 109961363914776))) (node (node (node (lf 86321394720901) (lf 12483067962) (lf 86321394720901) (lf 86321394720901)) (lf 102816082665643) (lf 13758931085) (lf 3490053)) (node (node (lf 10268876933) (lf 139652339056726) (lf 10268876933) (lf 10268876933)) (lf 132504104607919) (lf 68725987057741) (lf 3227975)) (node (lf 88521223397525) (lf 35738221912093) (lf 13208364209916567371846) (lf 3408255)) (node (lf 7084274890716363292816) (lf 9445602264933595545760) (lf 132507057856721) (lf 13087506460)))) (node (node (node (node (lf 1335431) (lf 117659287601196) (lf 1335431) (lf 1335431)) (lf 55528357404677) (lf 56630687899719) (lf 8389615675)) (node (node (lf 1433745) (lf 1597519) (lf 1433745) (lf 1433745)) (lf 97318390292621) (lf 123709085524113) (lf 3244315)) (node (lf 7896026205551422750854) (lf 1387141674136125476) (lf 140202833862875) (lf 3318163)) (node (lf 2080595991) (lf 69823350956087) (lf 1925227) (lf 1105987))) (node (node (node (lf 11074117765) (lf 15033172020) (lf 11074117765) (lf 11074117765)) (lf 15503646887) (lf 1044949476249747592) (lf 1720444884026638398)) (node (node (lf 11879456905) (lf 13422420040) (lf 11879456905) (lf 11879456905)) (lf 8707709976289488437388) (lf 47834326425623) (lf 3244337)) (node (lf 1269787) (lf 104465886920854) (lf 123710025212113) (lf 3211631)) (node (lf 8191210140627843104918) (lf 105015911309487) (lf 13429720636300764741676) (lf 1015815))) (node (node (node (lf 9740205138888510980100) (lf 126456051843126) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1044936280432230564) (lf 1925315) (lf 3162371)) (node (node (lf 1220629) (lf 15436734566) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 6376104027) (lf 3440955)) (node (lf 981871590655615122) (lf 1548349) (lf 59930162520133) (lf 3539321)) (node (lf 123705863954585) (lf 1441187618913386528) (lf 140203907735727) (lf 123155503644696))) (node (node (node (lf 112711552868493) (lf 139650460008506) (lf 112711552868493) (lf 112711552868493)) (lf 102816082649251) (lf 8707854109071898083468) (lf 3211529)) (node (node (lf 30238247673875) (lf 15033401440) (lf 30238247673875) (lf 30238247673875)) (lf 106114751766673) (lf 15101305051) (lf 3244363)) (node (lf 121506572230797) (lf 68723570810925) (lf 130857454854342) (lf 10200743943)) (node (lf 1335331) (lf 1597507) (lf 9445818464107210014928) (lf 117658213859356)))) (node (node (node (node (lf 873787397950718084) (lf 16107536428) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611185285) (lf 8486430125394151096454) (lf 68727732019293)) (node (node (lf 1695903) (lf 15033172035) (lf 1695903) (lf 1695903)) (lf 130303739125925) (lf 8265082710607389065360) (lf 3178785)) (node (lf 2214797333) (lf 1387141674136010772) (lf 140202833862815) (lf 3514795)) (node (lf 6375596055) (lf 69823216705583) (lf 8255299691) (lf 1105999))) (node (node (node (lf 13221798021) (lf 1015860) (lf 13221798021) (lf 13221798021)) (lf 8486322024707295297670) (lf 876621) (lf 140754603065534)) (node (node (lf 7674638256168252833928) (lf 13422592072) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228259887) (lf 122060220711062) (lf 3424565)) (node (lf 32437673615379) (lf 12953526425) (lf 1153045214564942032) (lf 3342703)) (node (lf 53330676293663) (lf 140200551866527) (lf 131957302050988) (lf 85772107743256))) (node (node (node (lf 10268778629) (lf 105565599039546) (lf 10268778629) (lf 10268778629)) (lf 1044936280432214152) (lf 7315497029) (lf 3260675)) (node (node (lf 29138736029701) (lf 1695868) (lf 29138736029701) (lf 29138736029701)) (lf 35737416622125) (lf 6376087579) (lf 3408193)) (node (lf 51129505521691) (lf 33539064504365) (lf 13134568226422340206660) (lf 3391869)) (node (lf 123705863938201) (lf 106115691389089) (lf 9372026984762366017742) (lf 10201563160))) (node (node (node (lf 112711552966797) (lf 12885549120) (lf 112711552966797) (lf 112711552966797)) (lf 1053944579064430763) (lf 909391) (lf 3293455)) (node (node (lf 84023517546408279781031942) (lf 1015908) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16174817457) (lf 15101304989) (lf 3227987)) (node (lf 121506572181645) (lf 106115557187741) (lf 1071984270166769830) (lf 11543085063)) (node (lf 6644080675) (lf 811075) (lf 9445818464106941382832) (lf 16107405340))))) (node (node (node (node (node (lf 286725) (lf 102266124582956) (lf 286725) (lf 286725)) (lf 93469629776035) (lf 55530236715013) (lf 811059)) (node (node (lf 139271) (lf 126456722931776) (lf 139271) (lf 139271)) (lf 59926403964965) (lf 1712209) (lf 3211543)) (node (node (lf 118208171548823) (lf 1966204) (lf 118208171548823) (lf 118208171548823)) (lf 3557187619) (lf 69825498701915) (lf 3227993)) (node (lf 8117414155484147122316) (lf 105565801250972) (lf 7047274569) (lf 12214919222))) (node (node (node (lf 4630683653) (lf 12885426228) (lf 4630683653) (lf 4630683653)) (lf 10846928735012479320070) (lf 110514274869385) (lf 1711436586065559612)) (node (node (lf 3288473609) (lf 15436636262) (lf 3288473609) (lf 3288473609)) (lf 130304812884133) (lf 1810629) (lf 3326247)) (node (lf 88520954912905) (lf 1396149973036613654) (lf 9371954918371161129118) (lf 3457381)) (node (lf 14966595743) (lf 106115691405471) (lf 130857723322538) (lf 15033491552))) (node (node (node (lf 319495) (lf 13087719478) (lf 319495) (lf 319495)) (lf 15637815463) (lf 1695949) (lf 141304358904001)) (node (node (lf 5570207763) (lf 14362001487) (lf 5570207763) (lf 5570207763)) (lf 7449468967) (lf 712777) (lf 3408183)) (node (lf 120407194837147) (lf 94905178115550791936065562) (lf 1153045214430625952) (lf 3252619)) (node (lf 53330676293657) (lf 9371806279240076607646) (lf 13503516619794991923246) (lf 105563317338136))) (node (node (node (lf 13490069641) (lf 13893058618) (lf 13490069641) (lf 13490069641)) (lf 10994736874783114616866) (lf 14027432077) (lf 3416479)) (node (node (lf 10537312403) (lf 126458199326806) (lf 10537312403) (lf 10537312403)) (lf 132503030849709) (lf 1810525) (lf 3227973)) (node (lf 85837127663781805736280084) (lf 35738221977645) (lf 1892455) (lf 3539325)) (node (lf 123705863905425) (lf 141300197695649) (lf 132507192107185) (lf 102265050841116)))) (node (node (node (node (lf 1335429) (lf 109962706092076) (lf 1335429) (lf 1335429)) (lf 55528894275619) (lf 13758931077) (lf 8523849851)) (node (node (lf 647215) (lf 13422362691) (lf 647215) (lf 647215)) (lf 90673421238059478307602444) (lf 123709085556881) (lf 3424537)) (node (lf 118209782210711) (lf 3691405331) (lf 105784551419033653416149022) (lf 3211615)) (node (lf 2214846487) (lf 69823350956091) (lf 15638257865) (lf 12886007872))) (node (node (node (lf 11074084997) (lf 647220) (lf 11074084997) (lf 11074084997)) (lf 15503515811) (lf 936859236700815496) (lf 1720444884832075870)) (node (node (lf 10805715085) (lf 1597564) (lf 10805715085) (lf 10805715085)) (lf 8707709976289488486564) (lf 6376054867) (lf 3522861)) (node (lf 828746454143238280) (lf 104465954168982) (lf 6510338081) (lf 3178861)) (node (lf 12819095703) (lf 140200686117047) (lf 68726792429645) (lf 15436144742))) (node (node (node (lf 1368199) (lf 117659958689846) (lf 1368199) (lf 1368199)) (lf 15637880997) (lf 1794255) (lf 141304291786944)) (node (node (lf 10403094675) (lf 819279) (lf 10403094675) (lf 10403094675)) (lf 12819226795) (lf 598041) (lf 3522871)) (node (lf 120407194820755) (lf 855787295844155546) (lf 6913024035) (lf 3449251)) (node (lf 106113677910173) (lf 1441187619047702576) (lf 132507192090799) (lf 10201194520))) (node (node (node (lf 95117487743109) (lf 126456320278586) (lf 95117487743109) (lf 95117487743109)) (lf 129204361732267) (lf 15906611405) (lf 3514795)) (node (node (lf 10537312389) (lf 15033204832) (lf 10537312389) (lf 10537312389)) (lf 12953460909) (lf 68725987057693) (lf 3342663)) (node (lf 88521223397517) (lf 68723839311917) (lf 13208364209916567371814) (lf 3441023)) (node (lf 8264866511433774596240) (lf 9445602264933595480224) (lf 141303419347121) (lf 109961632350236)))) (node (node (node (node (lf 1335443) (lf 123156845821996) (lf 1335443) (lf 1335443)) (lf 55528894275589) (lf 98530627489893313900199942) (lf 8523833451)) (node (node (lf 1695889) (lf 1695939) (lf 1695889) (lf 1695889)) (lf 130304007577771) (lf 132505178546321) (lf 3326235)) (node (lf 1253401) (lf 1387141674136125460) (lf 123710025195679) (lf 3342687)) (node (lf 4228112411) (lf 69823350956079) (lf 7449976939) (lf 13422362631))) (node (node (node (lf 13221601413) (lf 819252) (lf 13221601413) (lf 13221601413)) (lf 127005338427555) (lf 1044949476249731208) (lf 141304358756543)) (node (node (lf 14026940553) (lf 13893173320) (lf 14026940553) (lf 14026940553)) (lf 1433647) (lf 12617996332616565440534) (lf 3326257)) (node (lf 32437673631771) (lf 12953526455) (lf 141302345490641) (lf 3244399)) (node (lf 1318945) (lf 105015911309471) (lf 132507057873069) (lf 1106044))) (node (node (node (lf 84122371432581) (lf 16107618358) (lf 84122371432581) (lf 84122371432581)) (lf 1044931881714614408) (lf 1925339) (lf 3195139)) (node (node (lf 29138736029715) (lf 1966159) (lf 29138736029715) (lf 29138736029715)) (lf 16040583343) (lf 6241869907) (lf 3522875)) (node (lf 981886983952621714) (lf 35738222026805) (lf 59930162520101) (lf 3187075)) (node (lf 123708011454623) (lf 106115691421873) (lf 140203773485287) (lf 10201366552))) (node (node (node (lf 95118293049477) (lf 12885450816) (lf 95118293049477) (lf 95118293049477)) (lf 129205167055019) (lf 1695823) (lf 3162383)) (node (node (lf 47832447000599) (lf 139653010145376) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607917) (lf 123709890977949) (lf 3260747)) (node (lf 88521223348365) (lf 68723570810909) (lf 130857454854310) (lf 10201653272)) (node (lf 2617548835) (lf 565315) (lf 9445818464107210014896) (lf 123155772080156)))) (node (node (node (node (lf 1089541) (lf 11543740460) (lf 1089541) (lf 1089541)) (lf 94569074278532) (lf 8486466157489704943750) (lf 68727732019261)) (node (node (lf 1695919) (lf 15033983072) (lf 1695919) (lf 1695919)) (lf 103915460059277) (lf 8855446076609906966672) (lf 3178789)) (node (lf 10330320810210796666888) (lf 1499191) (lf 140202699612375) (lf 3539297)) (node (lf 6375858207) (lf 69823216705567) (lf 7449960491) (lf 1695879))) (node (node (node (lf 7231862348606289805445) (lf 17046683700) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12416508069) (lf 745551) (lf 140754602934462)) (node (node (lf 1204243) (lf 126457259802696) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 14899929238) (lf 3473717)) (node (lf 10404368998033204142098) (lf 105565532897432) (lf 1013431976714698912) (lf 3482023)) (node (lf 35736342732825) (lf 140200551833775) (lf 130307833036972) (lf 94568200896536))) (node (node (node (lf 110511187370117) (lf 12482797626) (lf 110511187370117) (lf 110511187370117)) (lf 1400875) (lf 7315628109) (lf 3285391)) (node (node (lf 29139004465157) (lf 17046683727) (lf 29139004465157) (lf 29139004465157)) (lf 35737416605713) (lf 14967087323) (lf 3440961)) (node (lf 51129237069845) (lf 33539064504349) (lf 13134568226422340206628) (lf 3416479)) (node (lf 106113677893777) (lf 141300197744825) (lf 8855513644349823500462) (lf 139648178307096))) (node (node (node (lf 774704907479523460) (lf 13893107776) (lf 774704907479523460) (lf 774704907479523460)) (lf 1053944579064422562) (lf 1712335) (lf 3326223)) (node (node (lf 87421443301523) (lf 17046683748) (lf 87421443301523) (lf 87421443301523)) (lf 16174686353) (lf 123709890863261) (lf 3277139)) (node (lf 6936696433977169445004) (lf 103916399599773) (lf 130857387475110) (lf 11543830572)) (node (lf 2886000675) (lf 1614019) (lf 9445818463007429755056) (lf 10469998620))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 105564659515436) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1351717) (lf 11953832472922519257092) (lf 679987)) (node (node (lf 253969) (lf 16107700288) (lf 253969) (lf 253969)) (lf 26941055082509) (lf 123709085556937) (lf 3277079)) (node (node (lf 118209782161559) (lf 17047617662) (lf 118209782161559) (lf 118209782161559)) (lf 3557187603) (lf 69825498701911) (lf 3342681)) (node (lf 8117414157133615890572) (lf 1564735) (lf 7047258185) (lf 12482723847))) (node (node (node (lf 4630814725) (lf 548916) (lf 4630814725) (lf 4630814725)) (lf 10847144907794593103878) (lf 128107132035269) (lf 14020088513050138345532)) (node (node (lf 3288604689) (lf 1966147) (lf 3288604689) (lf 3288604689)) (lf 130303739076749) (lf 14832672917) (lf 3309867)) (node (lf 6789122479188201341064) (lf 105015642742935) (lf 9371950412022486253726) (lf 3359079)) (node (lf 10671579287) (lf 140200686117051) (lf 1941613) (lf 819207))) (node (node (node (lf 581639) (lf 109963377180726) (lf 581639) (lf 581639)) (lf 12416508041) (lf 1679555) (lf 141304358772929)) (node (node (lf 1812127763) (lf 14362992726) (lf 1812127763) (lf 1812127763)) (lf 7449600047) (lf 712729) (lf 3424567)) (node (lf 102814874558611) (lf 105015911211163) (lf 6913040483) (lf 3375481)) (node (lf 53330676293649) (lf 1581121) (lf 13503584176538449985582) (lf 10201096216))) (node (node (node (lf 13490135177) (lf 117660227125306) (lf 13490135177) (lf 13490135177)) (lf 10994736881380318601250) (lf 14832738501) (lf 3449251)) (node (node (lf 86321931657349) (lf 16107880534) (lf 86321931657349) (lf 86321931657349)) (lf 12953460911) (lf 68725987057755) (lf 3342661)) (node (lf 85837127663781805736280076) (lf 35738221977629) (lf 61029942616103) (lf 3359103)) (node (lf 123708011454617) (lf 7121298999747529801888) (lf 141303419363505) (lf 105563585773596)))) (node (node (node (node (lf 1597573) (lf 11543371820) (lf 1597573) (lf 1597573)) (lf 29140078338053) (lf 918844288368394372) (lf 8389615723)) (node (node (lf 9961593105864873607174) (lf 13423370312) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 97318390292645) (lf 132505178579089) (lf 3522841)) (node (lf 6715326495144419672198) (lf 29140480991253) (lf 105785658223678075989245982) (lf 3244383)) (node (lf 4228128799) (lf 35738356211759) (lf 16175145161) (lf 548871))) (node (node (node (lf 13221568645) (lf 1695796) (lf 13221568645) (lf 13221568645)) (lf 12282355879) (lf 8560226109437932765320) (lf 1720444884832075838)) (node (node (lf 14026940557) (lf 17046683715) (lf 14026940557) (lf 14026940557)) (lf 8707655931444491223180) (lf 6376054807) (lf 3178801)) (node (lf 828750302635278472) (lf 101167352037526) (lf 6510321697) (lf 3244397)) (node (lf 14966579351) (lf 140200686117039) (lf 68726792429613) (lf 1966087))) (node (node (node (lf 1630343) (lf 123157516910646) (lf 1630343) (lf 1630343)) (lf 15637717129) (lf 1925327) (lf 141304291655872)) (node (node (lf 10403111059) (lf 1695844) (lf 10403111059) (lf 10403111059)) (lf 16040452267) (lf 1549291054145536024) (lf 3359035)) (node (lf 120409073901723) (lf 103366643761306) (lf 59930430972003) (lf 3473785)) (node (lf 123705863954589) (lf 1441187619047702560) (lf 140203907735783) (lf 13892780056))) (node (node (node (lf 95118293082253) (lf 16107651130) (lf 95118293082253) (lf 95118293082253)) (lf 102815948431523) (lf 14832738445) (lf 3547567)) (node (node (lf 702645114753925252) (lf 126458870415456) (lf 702645114753925252) (lf 702645114753925252)) (lf 11879686289) (lf 68725718491165) (lf 3162443)) (node (lf 121506840682651) (lf 68723839311901) (lf 13208337187768711561254) (lf 3506559)) (node (lf 8265006124671624773776) (lf 9445602264933327044768) (lf 141303419314385) (lf 10469629980)))) (node (node (node (node (lf 1597587) (lf 11543543852) (lf 1597587) (lf 1597587)) (lf 10773348923200854310916) (lf 127008023060679) (lf 8523833435)) (node (node (lf 1302663) (lf 14362001475) (lf 1302663) (lf 1302663)) (lf 103915460059301) (lf 132506252353681) (lf 3490077)) (node (lf 1677910037) (lf 1387137825643986964) (lf 140202833862871) (lf 3408225)) (node (lf 6375596059) (lf 69823350956063) (lf 7315742763) (lf 13422878792))) (node (node (node (lf 11074183301) (lf 15435874356) (lf 11074183301) (lf 11074183301)) (lf 127005875298467) (lf 647245) (lf 140203773386943)) (node (node (lf 11879587985) (lf 117661166649416) (lf 11879587985) (lf 11879587985)) (lf 3288719403) (lf 122609976533143) (lf 3375413)) (node (lf 32437539397651) (lf 106115288719513) (lf 141302345474257) (lf 3285391)) (node (lf 35736342749213) (lf 140200551866551) (lf 132507057627309) (lf 17046683655))) (node (node (node (lf 9731907717) (lf 12214829110) (lf 9731907717) (lf 9731907717)) (lf 1044936279761125512) (lf 1053962173398220994) (lf 3227907)) (node (node (lf 29139004465171) (lf 1966287) (lf 29139004465171) (lf 29139004465171)) (lf 8781505959783715651750) (lf 6241869851) (lf 3350935)) (node (lf 1286173) (lf 35738222026797) (lf 59930430971941) (lf 3219847)) (node (lf 88521223381137) (lf 141300197744829) (lf 140203773485231) (lf 126454038577176))) (node (node (node (lf 112710479093893) (lf 13087801408) (lf 112710479093893) (lf 112710479093893)) (lf 129205167022243) (lf 647239) (lf 3211535)) (node (node (lf 47832447049751) (lf 15435874404) (lf 47832447049751) (lf 47832447049751)) (lf 132503030833297) (lf 14832853149) (lf 3342667)) (node (lf 121506840682637) (lf 68723570745373) (lf 1071984270166769830) (lf 10469212167)) (node (lf 2885984291) (lf 581699) (lf 8892402629997261095088) (lf 10469802012)))) (node (node (node (node (lf 2483101701) (lf 139649520484396) (lf 2483101701) (lf 2483101701)) (lf 1368103) (lf 1646665) (lf 68726792364093)) (node (node (lf 927837191354318982) (lf 819267) (lf 927837191354318982) (lf 927837191354318982)) (lf 130304812884139) (lf 6107619411) (lf 3211559)) (node (lf 84122774184073) (lf 1396149973036711974) (lf 140202699612319) (lf 3375461)) (node (lf 10805829787) (lf 69823216672815) (lf 16040960235) (lf 14362001415))) (node (node (node (lf 1105927) (lf 102266795671606) (lf 1105927) (lf 1105927)) (lf 15637733541) (lf 876623) (lf 1153061708313116862)) (node (node (lf 1543675923) (lf 16107765832) (lf 1543675923) (lf 1543675923)) (lf 3154468903) (lf 14430027926) (lf 3506485)) (node (lf 10404369013426501148690) (lf 1531963) (lf 1153045214564941984) (lf 3359091)) (node (lf 35736342732817) (lf 140200551833759) (lf 131957301805228) (lf 10200973336))) (node (node (node (lf 13490004101) (lf 13087752250) (lf 13490004101) (lf 13490004101)) (lf 32438747504683) (lf 14027432133) (lf 3293443)) (node (node (lf 10182728842672787832836) (lf 17047347326) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1369121227842879504) (lf 14832853147) (lf 3522881)) (node (lf 18143888187405) (lf 68723570860085) (lf 13134550210374361710628) (lf 3441021)) (node (lf 123705863938193) (lf 141300197744817) (lf 9372022478413690945710) (lf 94568469331996))) (node (node (node (lf 918820095555379332) (lf 117660629778496) (lf 918820095555379332) (lf 918820095555379332)) (lf 1417261) (lf 1695943) (lf 3178773)) (node (node (lf 100615582834835) (lf 16108011622) (lf 100615582834835) (lf 100615582834835)) (lf 132504104607889) (lf 14832738461) (lf 3342675)) (node (lf 8117288054694580748428) (lf 106115557073053) (lf 1908841) (lf 425991)) (node (lf 11208532131) (lf 1630403) (lf 1007715) (lf 139648446742556))))) (node (node (node (node (node (lf 1106053) (lf 11543273516) (lf 1106053) (lf 1106053)) (lf 29140078338083) (lf 13758963909) (lf 1666398938913718322)) (node (node (lf 647185) (lf 12885917760) (lf 647185) (lf 647185)) (lf 59926672416805) (lf 132505178579145) (lf 3326231)) (node (node (lf 100615985488019) (lf 17046683772) (lf 100615985488019) (lf 100615985488019)) (lf 3959873587) (lf 69825364451415) (lf 3178845)) (node (lf 1302559) (lf 35738356244535) (lf 132506789404873) (lf 12483354682))) (node (node (node (lf 78582687194285503361908741) (lf 1597492) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11745419427) (lf 114912455598217) (lf 1711436585126035516)) (node (node (lf 5436219409) (lf 1966275) (lf 5436219409) (lf 5436219409)) (lf 130304812884109) (lf 14765555860) (lf 3326251)) (node (lf 720660063086346376) (lf 855785096552431766) (lf 1843297) (lf 3424615)) (node (lf 12819095707) (lf 106115691372719) (lf 68726792478821) (lf 1106020))) (node (node (node (lf 1122439) (lf 12214460470) (lf 1122439) (lf 1122439)) (lf 15637880999) (lf 1794253) (lf 141303419248833)) (node (node (lf 5570224147) (lf 15033172047) (lf 5570224147) (lf 5570224147)) (lf 12819243183) (lf 794697) (lf 3473719)) (node (lf 120409073885339) (lf 104466222637226) (lf 7181475939) (lf 3408249)) (node (lf 87046200935750735069642768) (lf 35738356260913) (lf 132507192090855) (lf 13087473688))) (node (node (node (lf 7379382255801213173892) (lf 123157785346106) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 96218878664867) (lf 15906480325) (lf 3482023)) (node (node (lf 10537345173) (lf 14362312790) (lf 10537345173) (lf 10537345173)) (lf 16174686383) (lf 68725718605853) (lf 3211591)) (node (lf 85837127663781805736230924) (lf 68723839311925) (lf 61029808365607) (lf 3383707)) (node (lf 123708011454609) (lf 9445602264933595545776) (lf 141303419347177) (lf 10469531676)))) (node (node (node (node (lf 1204359) (lf 13892943916) (lf 1204359) (lf 1204359)) (lf 55528894341157) (lf 1630279) (lf 8389615707)) (node (node (lf 1302673) (lf 1695811) (lf 1302673) (lf 1302673)) (lf 103915728511147) (lf 132506252353737) (lf 3195163)) (node (lf 7895918115861830975622) (lf 33538661720085) (lf 123710025195735) (lf 3293535)) (node (lf 6375612447) (lf 35738356211743) (lf 131957033582792) (lf 1597447))) (node (node (node (lf 10000375941) (lf 14362001460) (lf 10000375941) (lf 10000375941)) (lf 15503581351) (lf 1044945627757707400) (lf 1720444884831944766)) (node (node (lf 10805715081) (lf 17047249022) (lf 10805715081) (lf 10805715081)) (lf 8707709976289488486540) (lf 52232641470487) (lf 3211569)) (node (lf 828750302635262088) (lf 855785096552431766) (lf 12986944728738600452128) (lf 3342701)) (node (lf 14966841503) (lf 140200686117023) (lf 68726792233005) (lf 1966215))) (node (node (node (lf 1122313) (lf 12214632502) (lf 1122313) (lf 1122313)) (lf 828759099600830600) (lf 1794243) (lf 141303352131776)) (node (node (lf 84672462880915) (lf 15435874383) (lf 84672462880915) (lf 84672462880915)) (lf 12819226791) (lf 1794139) (lf 3391803)) (node (lf 120409073868947) (lf 104466155389082) (lf 57731139264549) (lf 3506553)) (node (lf 106113677910169) (lf 11806208975238779502624) (lf 132507192058031) (lf 117657945423896))) (node (node (node (lf 112710479126669) (lf 12483264570) (lf 112710479126669) (lf 112710479126669)) (lf 129205167038635) (lf 15906480269) (lf 3383707)) (node (node (lf 1237015) (lf 16107962464) (lf 1237015) (lf 1237015)) (lf 16174686381) (lf 12839366271999406604316) (lf 3195211)) (node (lf 86322065875085) (lf 33538661785629) (lf 131407143297191) (lf 3539327)) (node (lf 8265006124671624741008) (lf 9445602263833815416992) (lf 141303419314353) (lf 13892812828)))) (node (node (node (node (lf 1597603) (lf 126455380754476) (lf 1597603) (lf 1597603)) (lf 11611185315) (lf 7896134315035445444742) (lf 8523833403)) (node (node (lf 1433759) (lf 14362894422) (lf 1433759) (lf 1433759)) (lf 95119232770189) (lf 8855446076609906966728) (lf 3522845)) (node (lf 2214797335) (lf 11363464594523139899412) (lf 123710025162911) (lf 3490145)) (node (lf 4228112407) (lf 69823216705591) (lf 7449960547) (lf 1695751))) (node (node (node (lf 13221666949) (lf 1966132) (lf 13221666949) (lf 13221666949)) (lf 127005875364007) (lf 745549) (lf 140754603065566)) (node (node (lf 14027071633) (lf 123158724870216) (lf 14027071633) (lf 14027071633)) (lf 3288719399) (lf 14899929286) (lf 3391797)) (node (lf 50031738724379) (lf 12416639129) (lf 123709890896033) (lf 3309935)) (node (lf 35736342749209) (lf 140200551866543) (lf 131957302051020) (lf 17046757502))) (node (node (node (lf 110510650499205) (lf 139650191573046) (lf 110510650499205) (lf 110510650499205)) (lf 1044936280432230536) (lf 6241755205) (lf 3252619)) (node (node (lf 29139004497941) (lf 1015887) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 6376087635) (lf 3375425)) (node (lf 18143888236565) (lf 68723839311931) (lf 59930162274341) (lf 3375485)) (node (lf 106113677893785) (lf 106115691389105) (lf 140203773452463) (lf 16107372568))) (node (node (node (lf 112711552835717) (lf 109964048269376) (lf 112711552835717) (lf 112711552835717)) (lf 1053937981860438178) (lf 778319) (lf 3244303)) (node (node (lf 84023517438318590189256710) (lf 1966180) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12953460881) (lf 15101305037) (lf 3195219)) (node (lf 121508719763613) (lf 106115557187757) (lf 127558852591782) (lf 10470088732)) (node (lf 3422855203) (lf 680003) (lf 9445818464107209818288) (lf 126454307012636)))) (node (node (node (node (lf 4630618117) (lf 12214255668) (lf 4630618117) (lf 4630618117)) (lf 56628540137507) (lf 4899528773) (lf 1711436586065690716)) (node (node (lf 1187857) (lf 1597540) (lf 1187857) (lf 1187857)) (lf 130303739125901) (lf 5839151123) (lf 3227943)) (node (lf 88520954929289) (lf 1396149973036711958) (lf 140202699579551) (lf 3391845)) (node (lf 10805829783) (lf 106115691405495) (lf 15906726059) (lf 14362402902))) (node (node (node (lf 73735) (lf 105565330604086) (lf 73735) (lf 73735)) (lf 12416589991) (lf 876635) (lf 140203706269886)) (node (node (lf 1812111379) (lf 13422788680) (lf 1812111379) (lf 1812111379)) (lf 7449468971) (lf 122060220711062) (lf 3522869)) (node (lf 87421711769747) (lf 94905178124558541550665770) (lf 9445746397716005126304) (lf 3391859)) (node (lf 53330676293661) (lf 9371810785588751483038) (lf 1957999) (lf 100065759117336))) (node (node (node (lf 10268844169) (lf 109963645616186) (lf 10268844169) (lf 10268844169)) (lf 32438613270563) (lf 14832771277) (lf 3326211)) (node (node (lf 86321931657363) (lf 123159664394326) (lf 86321931657363) (lf 86321931657363)) (lf 11879702701) (lf 14967070875) (lf 3547567)) (node (lf 51129505521685) (lf 68723570860077) (lf 13134568224772871192612) (lf 3473789)) (node (lf 123708011454621) (lf 141300197744801) (lf 132507192107241) (lf 10469408796))) (node (node (node (lf 918828891648401540) (lf 123158187999296) (lf 918828891648401540) (lf 918828891648401540)) (lf 26941055131685) (lf 1827023) (lf 3227925)) (node (node (lf 118207768879251) (lf 15436054630) (lf 118207768879251) (lf 118207768879251)) (lf 3691421747) (lf 1008927827197264028) (lf 3490135)) (node (lf 8117414157133615939732) (lf 105565801365660) (lf 7047274597) (lf 1105972)) (node (lf 11476967587) (lf 1613893) (lf 1007699) (lf 11543150636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x242647b857f11f9 0x242e42584c11099 0x243626084c90f9d 0x243e46f84c3116d) (w 0x1304488c4c71169 0x114400c4913921e 0x1624118825688a3 0x15fc11888ba922b)) (q (w 0x7740e6809c922f 0xdec1a282ae9233 0x19cc3a986ac9237 0x17ca48ec08d05ba) (w 0x24862be891f85de 0x1d1c491c75b0d6d 0x249e3ad8746924b 0x24ae30489298eb2))) (q (q (w 0x198432f492d8c42 0xbec2fc465f800a 0x1844310492f892a 0x24ce33286b89263) (w 0x95c12c81fd0471 0x19543a186f0926b 0xc7a49bc0050882 0x19b436e493981de)) (q (w 0x24f617f83129277 0x1aec49fc73b0e45 0x1432b86549283 0x194c3aa86748cab) (w 0x1b6a32bc005011a 0x250e1e687490e96 0x1b5c4a2c7670d81 0x1c963b38724928f)))) (q (q (q (w 0x1b644a4c75b0eb1 0x11524a6c3cd1297 0xc4a4a7c4f109ee 0x24cc3ae49518602) (w 0xbec02f825692a7 0x27402f893492ab 0x24d619c83af05f2 0x18224abc66d0ea1)) (q (w 0x1b0433789598e8a 0xbe419c825092b7 0x74c0f3809c92bb 0x258610e825292bf) (w 0x1f224b1c2010471 0x83c188496580be 0x2e24b4c37112cf 0x1d1c304496b80da))) (q (q (w 0x19ea4b6c6b70cc6 0xac2330c08d0cc2 0x131445a467b80da 0x73c1f6496f8f92) (w 0x1cf4303497185f2 0x24d61d589348e7b 0x9624b9c1e30139 0x1d9c3ab4975840a)) (q (w 0x25e62d2862092ef 0x1a2635b875b0d11 0x1b5a35fc66d0d7d 0x69c270497b8ece) (w 0x1b163a586c492fb 0x1404315497f8ed6 0x694066810c9303 0x1d263a587489307))))) (q (q (q (q (w 0x1b2a4c2c7670ec9 0x1d2c39346cb8cda 0x25ee4bd87648e4f 0x1d663ac875b0e29) (w 0xf4238bc7190e2d 0x251c18f49879296 0x19d43aa86ee9313 0x18ba4c5c08d0882)) (q (w 0x6a40a8498d872e 0x264617c85f8931f 0x17ca4c9c4ad0c5d 0x794096499585f2) (w 0x22040f288ea932f 0x21743c380189333 0x1c863a5872090bb 0x150a4cdc57d0c11))) (q (q (w 0x15fc2ae499d891e 0x123c218499f8a8a 0x268e2bf86089343 0x13824d2c3391045) (w 0x38409549a78a26 0x26ae49186d89353 0x26b640282f91031 0x26b417582ef1109)) (q (w 0x16341778252935b 0x26c62c68836935f 0x4f434187550d1d 0x26ce20a85768d1f) (w 0x1b7636e89570c11 0x268a4abc4150861 0x26d638f86630e8e 0x26de24786470bf5)))) (q (q (q (w 0x10ba4dcc3a50691 0x86a4ddc3fb07fa 0x26f612c825703fa 0x2724dfc75b0e3d) (w 0x249c38f49c185ca 0x249e2c688188e3f 0x1aa24e1c22f0139 0x19b434b46a98e76)) (q (w 0x11ec23e84308d2f 0xb941168256938b 0x27261d38326938f 0xb1c4e5c1a10139) (w 0x273e1148326939b 0x2724e4c22d1391 0x11bc03e49d18746 0xc724e9c2a90556))) (q (q (w 0x25042ae49d585fe 0x26ee4dd801893af 0xc524ecc3ab0c71 0x25b418a49db85fe) (w 0x26b412c49dd85fe 0x2786114832c93bf 0x188a3afc73b0ebd 0x1b741e849e38c22)) (q (w 0x267e4da899e8dbb 0x182c4dac5ad0c41 0x198c36c83d093cb 0x279e20a84bc8cc7) (w 0x27a61a782950691 0x1c8c30486670e99 0x26c64d888288e9b 0x198e18c86630d6d)))))) (q (q (q (q (q (w 0x95235bc5d10139 0x68c0f449eb8462 0x17d24f6c5390a86 0x26ac18c49ef8b4a) (w 0x27ce165809c93e3 0x27d61b183671035 0x1f624fbc2e704ad 0x8b404e49f986ce)) (q (w 0x27f61cf832a93f7 0x27fe12b81fd04b1 0x28061d683af0139 0x200a501c9850ead) (w 0x49a502c36306a6 0xec41934a0781ce 0xed41954a09845a 0xd340d089f29417))) (q (q (w 0x28360ce89f38692 0x2742507c5050c5d 0x9b41a649d18742 0x284e28a863a9423) (w 0x28561db83b90139 0xd1a335c66b0d29 0x1bbc22046958762 0x28660a280ce942f)) (q (w 0x95a50dc415097d 0x287617283e5059e 0xd2234ac2690d29 0x27450fc1410766) (w 0x18043114a218d2a 0x28961cb831e9447 0x289e0eb81d910fd 0x28a62e882e70bf1)))) (q (q (q (w 0x28824a0c9410621 0x18043174a2b80da 0x28be30b833e945b 0x28c60d484df0a45) (w 0x1882519c74b0eb9 0x182c3104a3592a6 0x1fec30587fc946f 0x137c31f4a398c82)) (q (w 0x162c20b4a3b8692 0x1d543294a3d8836 0x29062a2855a947f 0x290e18083530621) (w 0x272522c4950a81 0xce41f64a478926 0xbf4174809c9493 0x29362c685fa9497))) (q (q (w 0x293e2e682310ae5 0x16e02d8409085d 0x16c00c822b0aed 0x1ddc20a89e701fe) (w 0x1fd2528c57d0fd2 0x2944529c7f70afe 0x132426087b90fe2 0x294630484c70fd6)) (q (w 0x27252ac2310aed 0x25143ab4a5785ce 0x1d943b386b494b3 0x29764a98a3694b7) (w 0x15ca52fc9770d99 0x1ddc00c8a618456 0xf2a531c5c70fd2 0x7440974a658722))))) (q (q (q (q (w 0x299e17d823f013a 0x1b043b289930645 0x1f741b586208d83 0x16942d987fb0eae) (w 0xe4436085f50cde 0x191c51c87fd0fca 0x1f8453385f90c82 0x15cc10e8231045e)) (q (w 0x1ddc2e38a6301c2 0x25dc51b466f8fde 0x1f941c883670d82 0x191c51c85a50ffa) (w 0x17d43fd87df0c82 0x640708a670bf2 0x8ac117856f0fc2 0x1fa43bb821d0462))) (q (q (w 0x81418846c18fde 0x179417f836704a6 0x15ca4bbc5730fbe 0x1d963b2862d0b7e) (w 0x150c4c9c1b30799 0x1fec3ef897706ce 0x1fea4bbc6b50dae 0x7942a14a398c16)) (q (w 0x1d9c3b24a638c8e 0x1b0451c839112ee 0x19bc4a78a630fca 0x19421884330812) (w 0x1ee424787ef0fd2 0x18da3b2c7f3098a 0x253e2e686410a22 0x173c17d81010139)))) (q (q (q (w 0xcdc2b98257065a 0x253c3fe87650fc2 0x10c433784550d82 0x19421984070812) (w 0x1fcc24784c50f72 0x15f43bb87e90fde 0x12da337c7f914a6 0x171c2b846c18a1e)) (q (w 0x1b0420384550ecb 0x10543fc848f0852 0x1fa4529866f0fe2 0x29443f9857d0fde) (w 0x16143fa466f8c12 0x19be304866f0fd6 0x37432887530cf9 0x2d404e467d800a))) (q (q (w 0xbdc524494f8346 0x13740a8497783c2 0x29261b883109473 0xc42528c39f0691) (w 0x294e3378925924a 0x156c533c5fd0c41 0x18bc501862294d3 0x104021832094d7)) (q (w 0x29be082832c94db 0x156a4b9c1d112e5 0x1d7439186250bfa 0x1ae435d86650cce) (w 0x199e0d281528ccb 0x29c6164820104f5 0x279a539c0790561 0x1bca53ac90101de))))))) (q (q (q (q (q (q (w 0x1c2432dc4410cb6 0x1c2611483288de7 0xcaa08fc11f049d 0x290a53bc105066e) (w 0xe1419449d793ae 0x29ee082832a94f3 0xf32333c0cd0ccd 0x1bc42204a7d8376)) (q (w 0x29fe084832c8de3 0x33a540c2310651 0xe141f64a8381fe 0x2a1e2a28568950b) (w 0xf3233ac6750119 0x19b43464a898db2 0x230426587da8cdb 0x2a2e4b683128d1b))) (q (q (w 0x1c8a345c74b0d15 0xb8404e47238ebe 0x10442b6474b85e2 0x2a36079831e8ebf) (w 0x29224a8c35d12a1 0x1942174a8f85fe 0x1c8e391855a9523 0x2a4e30086030c4a)) (q (w 0x278a54ac3571261 0xb3c4e549e386ba 0xc4a4e5c32d0656 0xc8254bc0d706b6) (w 0xd4c1894a9985fe 0x16742fc4a9b8602 0x2a7e4a383cc953b 0x1a2618986890235)))) (q (q (q (w 0x1102550c4c511d1 0xd9c44446f58dea 0x2a9627586229547 0x48c0334aa78c22) (w 0x1a22554c0af0052 0x2722555c2ff01ae 0x17342b849c98666 0x2abe0328256955b)) (q (w 0x12371c7430dc5 0x18ba558c7530ca2 0xd7418b4ab38c16 0x18c12b4ab58602) (w 0x15ca55cc2fb156f 0x80a55dc22f0b9e 0x9b41544abd84da 0x168413b4abf842e))) (q (q (w 0x168628084ba84ef 0x28cc3114ac181de 0x1e1c04e4ac38d72 0x2b1e17c83ec958b) (w 0xc4a564c0ef0975 0x175c2b94acb9586 0x16b447b4acd845e 0x120423d85f8959f)) (q (w 0x2b4e02f812e95a3 0x2b5624785150a81 0x255a56bc05f0171 0x229c22a495780ca) (w 0x2b6e082812c95b3 0x2b761dd83bd0139 0x10a256fc2f71381 0xc42570c3fb07fa))))) (q (q (q (q (w 0x1f82332ca930cca 0xe9c04e4a9386f2 0x6ac4e04ae38752 0x26024e0c3e907de) (w 0x19409649818b7e 0x2b9e26d84b695cb 0x1152574c1ab0139 0x17e42fd846b0b3a)) (q (w 0x2b0e3058ac295d7 0x27ea576c22d0651 0x27ee19583290202 0xd1a577c0ff0975) (w 0xe1449c4af1870a 0x2bd619c83ee95e7 0x2bde2e485b30bed 0x17e257cc0630171))) (q (q (w 0xfaa57dc5870b9a 0x2bfe1bb8afd874a 0x17da570cae115d5 0xbfc5654aeb8b6a) (w 0x5ea580c60b1597 0x25fc5594b0380da 0x25ae249896a960b 0x278a26ec4dd0691)) (q (w 0x9a41a54a339466 0x2c2619c83e4960f 0x265a585c60b0c45 0x15024cbc049008e) (w 0x18e2586c47f08f6 0x1d4c34c4b0f8ba6 0x34409346998ce6 0x1a6634c808c9623)))) (q (q (q (w 0x2c4e32185cd0be5 0xd2258ac21d04ad 0xe941bc8a4b0282 0x2c662d285f6962f) (w 0x18ac28485071315 0x199e33381268a13 0x1f8a58dc3a50c79 0x49258ec37306ba)) (q (w 0x2c5c57e4b1f80be 0x167431c4afd86f2 0x2c8619983e4962f 0x18e2494c9290c3d) (w 0x28cc35c4b238b92 0x28ce13783468d73 0x1940974b2586f6 0x2b164318ac4964f))) (q (q (w 0x274024804b064d 0x12e608284b89653 0x2cae235846d055d 0x12da596c10b0655) (w 0xbc0404b2f8a02 0x17c56b812f08da 0x34410289da88db 0x2cce247853a9663)) (q (w 0x170c37787550e61 0xbb404e46ef8882 0x25ae030896a966b 0xd1a59bc0fb019d) (w 0xb8c04e4b3984da 0x1d9c39e4b3b85ea 0x2cf624785388e7b 0x1cac2d84b3f8a2a)))))) (q (q (q (q (q (w 0x110622086ed0ea6 0x85432887530d35 0x4241954651800a 0x2d06301855a8ddb) (w 0x1b324e6c0b51399 0x1b7c36946cd8ece 0x4c43b183410da7 0x16fc2b5476793c6)) (q (w 0x2d162d282aa9687 0x194c0024b4784b6 0x108e21185768ca7 0x26725a4c22f05a9) (w 0x28fc3414b4b8c8e 0x2d3607b8a3f800a 0x15c2548c4151521 0x145429e4b4f882a))) (q (q (w 0xfb25a9c64516a3 0xfb25aac3ab0c8a 0x2725abc3ab0c86 0x1244c14b598922) (w 0x28c623f8a309307 0x9da554c0471551 0xff420c4277859a 0x177624085dc8833)) (q (w 0x106a20bc3fd082d 0x11fc290441b87fa 0x149623f85248a43 0x10322ecc4810bb1) (w 0x11fc291440d87f6 0x8e602582388a47 0x258a2edc4810bb5 0x12408649638592)))) (q (q (q (w 0x4460248110821b 0x125a087c049021d 0x11ec24d449788f6 0x126623d84988937) (w 0x253a033c04700cd 0xed431f494f88fe 0x2aee2c48aba96b7 0x3e207bc04101ed)) (q (w 0x11420940f98082 0xfe01f80508827 0x142a028c3f30809 0x11dc286440588ee) (w 0x143623c85c28a17 0x12822e1c4790b89 0x10c11244a187ee 0x88e0218222844b))) (q (q (w 0x271a2e2c585122d 0xc1c51249178666 0x28961fe8a3c938f 0x2ae251ec57f1481) (w 0xce44b84ab98b1a 0x283604c8a0c92e3 0x1bba515c37b1455 0x2b4457046ef88f2)) (q (w 0x27ee19b89fa95c3 0x124e0c0491381 0x197400246598cb2 0x9e3348026800b) (w 0x23232ec6770119 0x19e404646698ce6 0x19ce37b84a0811b 0x128233bc6fb0941))))) (q (q (q (q (w 0x1be425046798dfa 0x1bde39f86068943 0x1ca2303c7410c0d 0x1c6437f46f98e76) (w 0x9e38c80268df7 0x1bda367c75b0d9d 0x1b7c35546f78eb6 0x19a63a986688d57)) (q (w 0x285a329c7550ca5 0x1d5433946df8eaa 0x1ba63a186e88ce7 0x1a7a33fc7430cfd) (w 0x1d0c381469f8e86 0x12863a184a08dfb 0x1c3a32cc7350cb1 0x1c4400246ff8e22))) (q (q (w 0x236388808c800b 0x1a1a340c6d50d01 0x1b5434946878daa 0x1a8e36a86a28d27) (w 0x1aca353c6d50d4d 0xfec00c46b38daa 0x1116222801887f7 0x621f8c3f10031)) (q (w 0x113c00c43fd87fa 0x1b563c78018889f 0x62381c8910031 0x223400c470f9126) (w 0x1c6640480188e23 0x62394c8af0031 0x1fa400c4735913e 0x1cfe45180188e77)))) (q (q (q (w 0x623a0c8970031 0x21d400c4743904e 0x1d5642180188ea7 0x623adc7c70031) (w 0x226c00c478f9156 0x6645380188f8f 0x115200ac01508a9 0x5c22a400d801a)) (q (w 0x11d41fa8412802f 0x11563cd870e8827 0x105a20cc47d0831 0x11f420d441788fa) (w 0x1c3e02589628837 0xff21f8c79107e1 0xf436a43fd809a 0x1c0e3cc87028dab))) (q (q (w 0x1c423f4c47d1449 0x1dec38c47118f2a 0x1ca63db87288e33 0x1cea39ac7a70e69) (w 0x1eac39f473b8eee 0x1d063cf87408e7f 0x1d4a3a1c77f0e85 0x1e0c3aa47538f16)) (q (w 0x1d6e3b9875a8eab 0x1f1a3bbc7b30f1d 0x1ebc00c477b8f46 0x25604a8a0c8033) (w 0x2bf23c7c37b1441 0xdec26e47c78c86 0x209e1d689349013 0x9b413780150ea5)))))))) (q (q (q (q (q (q (q (w 0x21ec137800d10f6 0x1bc42d582149087 0x85655886550d36 0x27234dc03300f9) (w 0x21d6134826d08aa 0xc7a446c14f089d 0x1834378489185fe 0x189c31084e709da)) (q (w 0x2740a0834a9127 0x524067489793a2 0x152439e40fb81f6 0x1bd432d86770cbe) (w 0x225a2a4c5030a0a 0xb861bb82e105e2 0x196e0a684f1134d 0x195233bc0550171))) (q (q (w 0xea44dc303060a 0x11c244fc29f0532 0x228e203848509ee 0x2e2453c0e11505) (w 0x1f22455c0610926 0x24d626488af898e 0x1f444b1c4cb116d 0x132c3e74935926a)) (q (w 0x1efa4b7c96f0986 0x23a24d3c8450996 0x285e4798a0d8982 0x224418989230d85) (w 0x13143e84a2185fe 0x1d6a512c90d11be 0x1efa541c77b0992 0x2d764268afd8992)))) (q (q (q (w 0x2d7e3ad84c50e81 0x2d8625380cb0691 0x2d8e45984c71191 0x2d9646484c90f99) (w 0xfaa5b3ca330029 0x12ea5b4c2f30c8e 0x2dae0a8810b0352 0x2db601c85b70561)) (q (w 0xddc584c2eb1611 0x17c04e4b6f873e 0x3f407d81251412 0x8a41014b7181c2) (w 0x2ca25b9c26d042e 0x14ea594c2ed05be 0x2c425bac5430c66 0x1afc448831301de))) (q (q (w 0xbfc3a28751128a 0x49c12281289623 0x87419080ef048b 0x1254320854296ef) (w 0x231c3d0865696f3 0x2dee475820b1132 0x2df61bd806d0551 0x2dfe0d280cd0221)) (q (w 0x2e0600b80150e75 0x2e0e00b801510b9 0x2e1600a80170e31 0x98e00286a504c5) (w 0x1cdc28646a58b36 0x2e263498712970f 0x1d4a4bfc97f0c59 0x2e2e00b8015001a))))) (q (q (q (q (w 0x5c00a800d0e85 0x2e160068b84971b 0x15b25c1c00d1705 0x543aa4b8f8a8a) (w 0x2e464248017001a 0x70e0e181bb0fe5 0x19725c6c82d1719 0xf325c9c393072a)) (q (w 0x345c04b959356 0x2e5e4d583ca9703 0x2e5654d838b1729 0x13825c5c87b1715) (w 0xf325ccc1310a02 0xe2c317497b92f6 0x2e561a98b949737 0x2e761fb83f90e79))) (q (q (w 0x2e7e23c84770c55 0x2e860c6818f0c5d 0x101251fca3f01f1 0xe241e64ba38e16) (w 0xc1c4204ba5836e 0x6fc1e64ba7973a 0xc041a983409753 0x2eb610e856a9757)) (q (w 0x18ba56cc8d515b1 0x2ec629e8baf8a02 0x5c00680150eed 0x6dc1e64bb391b2) (w 0x2ede039803a976b 0xc7a5dcc1c10cb9 0x6441a04bbb860e 0x2efe1d5832a977b)))) (q (q (q (w 0x23ea379c6f309dd 0x2f0647b88eb0c82 0x2f0e3da88ad1315 0x208a5e2c3970c59) (w 0x15ca5e3c35706ba 0x262a5e4c587046a 0x18da5e5c7750fce 0xaec3774bcd8b92)) (q (w 0xf340c48340979f 0xbc433d41898712 0x19ee20a8aac8713 0x2f4645b841511bd) (w 0x1cf25e9c5bf0c55 0x4244f34bd58b2e 0x4ec34986f497af 0xcfc1a085950277))) (q (q (w 0x2f6e1a080c517b3 0x18ba5eec5050c55 0x18e25efc60b0722 0xdf41f745d58baa) (w 0x261e4c3862697c3 0x2baa5f1c515096d 0x194a575c2f5091a 0x80a184c3090616)) (q (w 0x41425e4be584ea 0x127424f893697cf 0x2fae300862c97d3 0x14f42a1851916b1) (w 0x2fb6247843296b3 0x2fbe20986e90de1 0x2fc617f8391063d 0xd2252bc2fb14ad)))))) (q (q (q (q (q (w 0x84c18a4bf3828a 0x2fde243847097eb 0x2fe61b383571041 0x2fee1c781b90799) (w 0x2ff641e861110a9 0x21725ffc7250ad9 0x1ad2600c0e901c2 0xbdc1f74c038e7a)) (q (w 0x6fc2974c0583b6 0x30261b583ca980f 0x2532605c3ff0ab1 0x9ea606ca370722) (w 0x1cc15882a90b3e 0xe544c54c0f8432 0x16fc5d64c118726 0x304e05b842a975b))) (q (q (w 0xc4260ac5a70de1 0x34c1894b419682 0x19d432e86531136 0xc4406c889a982f) (w 0x17f42ac4c198632 0x302e4df8c0a9837 0x2fec1c681c51315 0x1bc260ec3cb07a2)) (q (w 0x188c310845b09ca 0x30863078622983f 0x39c0944c2389ca 0x39c2534c2583ae) (w 0x16fc4bf89d4984f 0x25fe2bb8571043a 0x2e0a614c9bf0ab1 0x6b40864c2b880e)))) (q (q (q (w 0x30b626886f2821b 0x30be40185ad10d1 0xb72618cb150641 0x1834307898b0b5e) (w 0x19a435686230c4e 0x18342d486209867 0x13a437a82dd186b 0x19a43568c3309ca)) (q (w 0x1ab61c6838f0cc2 0xc42619c1f30621 0x18c2164c3785fe 0x30ee2c685f89873) (w 0x218c27b84f11705 0x18dc0d78638987b 0x190431b4c3f8b9a 0x306c3104c418a2a))) (q (q (w 0x310e0eb8af49837 0x291e57d8c3f148d 0x30fe323848f0bf1 0x21b2622c1cb0139) (w 0xe4441e4c4785f2 0x312e1778a729893 0x2d3a626c5c70ae5 0x76c6224c4f8b8e)) (q (w 0x314610782dc988b 0x1572629c20b0ca9 0x315e1888c558c06 0x194c62cc0d50625) (w 0x316e10582131136 0x252418885531835 0x1d443a386bf137e 0x182260dc6030c12))))) (q (q (q (q (w 0x1afc3a483110a9e 0x317630187630eba 0x18842a685511835 0x15462fe836518ba) (w 0x132443289570f81 0x154443749578982 0x306e3a486088aa3 0x317611883370651)) (q (w 0x85262fc2ff107a 0x224c0af85a71842 0x1d1c49d894907a2 0x35432a86090ea2) (w 0xd943c2885b10c2 0x318610782130416 0xe140dd8c5f0f81 0x1afc1e583d10626))) (q (q (w 0x1822631c3651276 0x31846318c658ea2 0x1972630c58510de 0x6d40de8ac50566) (w 0x93c1e6810100be 0x317c19b8385065a 0x8c41b2878510c2 0x1f0262fc2ff107a)) (q (w 0xc4c44d8c5f0996 0x24ec1b2878510b6 0x317e30487510d7e 0xe3c19084c301ed) (w 0x1d144a28c5d107a 0x1f0442f85850c12 0x31244384c63870a 0xae41128c629893)))) (q (q (q (w 0xcdc1284c6390d6 0x27542c4883d0462 0x6f433a82b710da 0x1a1463183cd036a) (w 0x196432987c10d42 0x35406b830d000a 0x1d444a2893b18be 0x318416b86090e8a)) (q (w 0x1e1442d886110d6 0x81442f858506ca 0x15aa62fc2130416 0x3162630c2bb056e) (w 0x318432e86551136 0x1afc1e681b5037a 0x1d143a887251276 0x4f262cc3650c12))) (q (q (w 0x2840b0816709aa 0x3162631c085037a 0x2f8c41e88710722 0x219443387c117ce) (w 0x218426184c70996 0x16142a8878510b6 0x1952633c2130416 0x1a7c32e4c6981aa)) (q (w 0x2f8c62483ca98d7 0x21943e0893b17ce 0x182426184cb0ea2 0x106463384c710ce) (w 0xd943c38c5f0ac6 0x21ba624c85f0b0a 0xffc25384e31446 0x1d1c4df89490aba))))))) (q (q (q (q (q (q (w 0xc4418c80d10c12 0x217c2c28c4912da 0x142624c55106ca 0x26fc2ae855b08b2) (w 0x295a62fc6090e8e 0x19419682570202 0x21ac43683370462 0x1b8462f857d0afe)) (q (w 0x36c41e8ab10f82 0xbfc181830501ae 0x1e1442d83110632 0x15441b288630f0e) (w 0x295a62fcc49083a 0x95c097812b033e 0x4aa633c3370462 0x15ca636c12f033e))) (q (q (w 0xe444388c6f8b9a 0x49c5bb80ef063e 0x218c0328c67107a 0x105425b4c718f0e) (w 0x68c43384c110ca 0x124c4ab4c7383a2 0x31d61e2886703da 0xffc2e789ef0abd)) (q (w 0x31d42478bed12e6 0x15f4431878714ae 0x194436857f10d6 0x31de19b891498eb) (w 0x15fc4358c7318e9 0xcdc080812c98eb 0x21c45ef886e98f3 0x129459985010a32)))) (q (q (q (w 0x40c4f34bdf97da 0x2f7c43384c110ca 0x31e441e82ff18e2 0x19435a8985128a) (w 0x2b14117857697bf 0x21944ab84150926 0x27c2844ac58982 0x16ac2d3862d0726)) (q (w 0x21bc438809d0c16 0x17d432085bf0b9e 0x157c43285a50bf6 0x2fb421883ff082a) (w 0x295c5628867091e 0x21840328c7517be 0x218c3c3878510b6 0x1aec49f86b5130a))) (q (q (w 0x21b42bf886b0afa 0x10a43608c2a8a13 0x123c4318415189e 0x30ac26288649857) (w 0x31d626488669857 0x21b428487c11856 0x5542be857f10d6 0x25b462f8c490aa2)) (q (w 0x3a442e450998be 0x41409589a9139e 0x258242ec065066e 0x21b419089618b1a) (w 0x35432c868501ee 0x20f417f8bfb0626 0x194260886510ba 0xe1416b84c90f82))))) (q (q (q (q (w 0x24ec35f83cd07a2 0x268c3a28751128a 0xd943c2885b037e 0x84c10582051892) (w 0x25cc5bb485d8a12 0x163432082531452 0xf4416b886d091e 0x35432a865d037a)) (q (w 0xe34189887101a2 0x218417f838f0722 0x218c3c3878510b6 0x4ba62fc06506ca) (w 0x8b411489731802 0x300619b88630f0e 0xb7c594897318f1 0x20f419b8c01049e))) (q (q (w 0x218c3c3838518be 0x31641e54b2980ca 0x18243a8893b06ca 0x305c0cb811a9803) (w 0x1a443388c63007e 0xc1444d8c610ca6 0x35c0dd831307a2 0x1a5c6008b290f82)) (q (w 0x1c9449d86bf0cda 0x18243a28751128a 0x21842bf885d10ce 0x15441b2878510b6) (w 0x82c1028c49083a 0x142410788030426 0x162c615886c807f 0x31d401f886b1892)))) (q (q (q (w 0x19c619b89ea8aa3 0x1a462c58c7317bd 0x2744338641125d 0x21c42e68691158a) (w 0x87411789d50722 0x251443682ef04a6 0x20f443187870d6a 0x1a462c580650ce2)) (q (w 0x25cc4498a5918e1 0xbbc129822f10de 0x216c430855510da 0x162c10288630f0e) (w 0x264c588485d80ca 0x1d444a2893b1652 0x34442e86090e8a 0x1a4418980d50caa))) (q (q (w 0x20f417f820f1006 0x15443e080650ce2 0xfc4358c490b16 0x1e1442d8365040a) (w 0x1a46284820b0426 0x12f412981ad1385 0x124c20a82ef096e 0x13044ab886510da)) (q (w 0x1f04032869110ce 0xfc435858b0aa2 0x1424102820f1006 0xfe62488630f0e) (w 0x14262eb83ad0c71 0x154655886e100a1 0x16b452486010c41 0x13b460a4691841e)))))) (q (q (q (q (q (w 0x1954370c62109ce 0x36c30083031446 0xdcc18c831101aa 0x288c44d86e090bb) (w 0x3082370c3730c02 0x169c378892f89ce 0x35432a88930b56 0x82c10986e10626)) (q (w 0x2524437837310ba 0x21843a887470d7e 0x150a370c78510b6 0x16cc2e7895f187a) (w 0x123c32389b7187e 0x15fc42f886b10da 0x218c3c3857d0b0a 0x11ac2a1495790b2))) (q (q (w 0x171c2e785bb12be 0xbe44db8c3f12ae 0x21ac436848f0c8e 0x15f42c2857f10be) (w 0x216443187870c12 0x2792370c6e1007e 0x2c4c43849578e46 0x189c31185a50c16)) (q (w 0x81461b883c936f 0xce40328259122a 0x13243e049c385f2 0x26dc3b186bf1386) (w 0x217c435886d05f2 0x21642be85850afe 0x219c2758373007e 0x24ac4db49c38dc2)))) (q (q (q (w 0x26de27583730b12 0x17cc4bb89710d6d 0x182c4388643104e 0x1e1c31386230b4a) (w 0x13ac1b9892b10c6 0x35410a46b7936e 0x217a3c3c20b0426 0x270c35b858d098e)) (q (w 0x1b8443384c90f82 0x311c436803f10b2 0xfe437803f10b2 0xcba35bc0fd1351) (w 0x2b8c04e832f8202 0x1b8619c82f705ca 0x344413c3ff094d 0x270e10e824e936f))) (q (q (w 0x27ae30685a70c41 0x2ac616582cf0405 0x15e62c584150af1 0x2a923f7c7ef1701) (w 0xd944434aa58c16 0xb1c59a4ac586e6 0x94405882549623 0x29ae2808a6a9653)) (q (w 0x2cd609480290259 0xcfc0fa82b50cad 0x9625c0c1c50792 0x19412c4bdf80c6) (w 0x30562ce85dc9803 0x3086240847f0c6d 0x18e2615c5a50bf5 0x30fe1d68c3d8ba2))))) (q (q (q (q (w 0x1bd2623c39f07cd 0x312633085a70b56 0xf9262cc6b30de9 0x279262fc379188a) (w 0x9dc31f4c6386d6 0x31c623385fa84ef 0x17061c985c10c59 0x10545a78981096d)) (q (w 0x2740d28a509303 0xca41168c5f05ee 0x29461cf83790656 0x1ffa62fc2070ca9) (w 0x206a639c35d06be 0x31ce639883906b2 0x15463ac21904b1 0xac12b4c7b85da))) (q (q (w 0xeec1944c7d84a2 0x12c1964c7f845a 0x83c18b4c818092 0xed431c431786e2) (w 0x3216305862a9907 0x1f643de83670f85 0xcb40d58328990f 0x100420189369913)) (q (w 0x32364f58c1e9917 0x1d7e2c085450ebd 0x323e1bd81450305 0x189a25fc109097d) (w 0x16045c74c919292 0xfa41728c44971f 0xec41944c9387ce 0x2cb404e4c95845a)))) (q (q (q (w 0x13420b4b2d95c6 0x324c6028ae2882f 0x3ac0718742992f 0x14142818bee9933) (w 0x8c42c589b28a0b 0x326e1cf832897df 0x54264ec2f717bd 0xd2405c847102da)) (q (w 0xac14a828d0532 0xa3603580090072 0xa562a285810ab5 0x237400b80150e51) (w 0x100c109855c8b03 0x13c427b8016993f 0x17c088812c9943 0x254c3134ca3811e))) (q (q (w 0x2a7e54f89d4994b 0xd32653c0b70861 0x9a41a34ca984de 0x237400685809957) (w 0x1cc0a287288b03 0x32b61bd818502fe 0x106a20cc04d0831 0x1343f4441b809a)) (q (w 0x1a6e234869a8fd3 0x2e0a07dc0e101f5 0x203c5c24b8390c6 0x313e2c38c4e970b) (w 0xe2204ac08f0129 0x190c61f438986fa 0x2a5e1808a96987f 0x2a9a625c5b51895))))))))) (q (q (q (q (q (q (q (q (w 0x32044e54aa786c2 0x225e1bc88969397 0x2f0a3f6c7ed1795 0xfdc5f44bc391b6) (w 0x2fa60058c0e9797 0x325a2a8c3f30aa1 0xccc5284c0f8666 0x141623b850494a3)) (q (w 0x2d625b8c33716e1 0xfcc6454b0d961a 0x2db60198b6c96b3 0x1ab2633c58918cd) (w 0x11dc2a443c7878e 0x16e422485bc8a93 0x11f424085748b73 0x14161fa85048b7b))) (q (q (w 0x2db2356c00f16e1 0x2e742a44b6d8816 0x2c7e19c8b1e8a93 0x168a5b8c14709c1) (w 0x322e13785b30b8e 0x2eca64bc1470305 0x17ca657c5b50b66 0x85c55e4cb18ba2)) (q (w 0x71e34c81c6957b 0x188c2d584e51315 0x1a6630589eb146e 0x32ce2d584e90c4d) (w 0x213a60cc3671831 0x2ba265ac8fb0722 0xfbc1f482c70162 0x1a40c240b1808e)))) (q (q (q (w 0x167c1a342c783b6 0x32de0a3834895d3 0x189265cc2690551 0x2ad63088ab512a6) (w 0x32ee27e84f51721 0x2ad265ecc4f10a1 0x2ad61b885ad041e 0x1d5265fc0e716b9)) (q (w 0x33065f9834704ea 0x2bf2661c2730695 0x33160ef884d03ae 0x2744139c273068d) (w 0x1e0c424835d107a 0x19450e4cc78122 0x2114304857d0672 0x1d244268b5d098e))) (q (q (w 0x331c30586230eba 0x215c3238cc509c6 0x287642a8cbb0c86 0x313c428857f109d) (w 0x182448584c7108a 0x138c311875d0e92 0x215c3058647109a 0x331e42a8cbb0c86)) (q (w 0x9bc157806d112d 0x20f440082f30b66 0x2874663835d06e2 0x21543c188491976) (w 0x13e46218b5c912f 0x280244bc2f9112e 0x28761f783e905fa 0x207a139c3a104e5))))) (q (q (q (q (w 0xb143154897912e 0x1cc1584cc78c5e 0x332e2e4863c9993 0x2d72666c2f907d5) (w 0x33461f28ccf8672 0x1bc2669c033094d 0x1fa66ac6550b5e 0x334e44b818519a6)) (q (w 0x6146698469094d 0xbe41f24cd3912e 0xc5e180831699af 0xfbc66cc647197d) (w 0xc6266dccd305f2 0x16b41b8820f14ba 0x215c068881f19bb 0x213c42487830f8e))) (q (q (w 0x337e669880110aa 0x33866698cd91999 0x11bc231899b0bf5 0x4c40c0802f00fe) (w 0x248c36687470682 0x225c18089510d6a 0xe146698cd901a2 0x215c30b8cdb07ae)) (q (w 0x21243c18ce11402 0x337c41e880106be 0x21421ebc855103e 0x17ec2e6857d1482) (w 0x2d6442244638bee 0x262c428813915f6 0x15842ad84570a8a 0x16ec2ce85f90afa)))) (q (q (q (w 0x16b455a84d508c6 0x200442387811082 0x2b4427820f10aa 0x97c098818100de) (w 0xcfc1a0826104ba 0x1ad435d86cd127e 0x2ff41c2830112a2 0x190c3e383eb107a)) (q (w 0x27c44b87831092 0xdc406883d705fa 0x279209cc8551002 0xc6412ec9330eba) (w 0x34466e884e84bf 0x4e442b88551002 0x4bc57e4139903e 0x51c6608b9084c3))) (q (q (w 0xc44141862085fb 0x1b3435f89490686 0xdc43a287510e8e 0x333c13044638602) (w 0x4e40c2884d0152 0x150a054c3d7112e 0x61405680a90c8e 0x2a61eb88970272)) (q (w 0xaba09cc93f1479 0x4c41a1825b12f2 0x1ad436682f30302 0x32fa130c9330eba) (w 0xe1450088571762 0x9840368cd907d6 0x3444a886b5130a 0x2ff417987831092)))))) (q (q (q (q (q (w 0x215440f835d0602 0x98641e88970152 0xc4431082051689 0x1b3416589330eae) (w 0x69c1a0809d0da2 0x4c41ae8301070a 0xf5c5b48cd087af 0x2ff417987831092)) (q (w 0x1b441e8855103e 0x9840bf80a9030a 0x16cc5c84261912e 0x60448d81470b6a) (w 0x1e0c42489d100da 0x98405482f3112e 0x38c55f875487af 0xd2a3e3c18501d6))) (q (q (w 0x38c0b7875504da 0xbf40bf416f80e6 0x1f1c03c807302de 0x2a4179826107ae) (w 0x17ca054ccc5112e 0xd2a0b7c5f908c2 0xe941a342618742 0x2a6054885285fb)) (q (w 0xf5e1bd81471421 0xc4a3e3c0db1135 0x225e49189491446 0x168a4bcc3970639) (w 0xf0455882d3054a 0x28541a681a70f1e 0x1e4036801713a2 0x9b400883d706f6)))) (q (q (q (w 0x9b41bd834c87af 0x283e3058a0e9423 0x2afa520c4f90a75 0x4450881a71622) (w 0x156a1ebc3d706f6 0xabc15485a5040a 0xdec1eb8b389423 0x182417f892487af)) (q (w 0x2ac61158abc924b 0x61255ac367107d 0x2b043174abd89fa 0x2bf6301831c957f) (w 0x24cc49f875d14d1 0x26ac49e4a698d76 0x30244a589e49623 0x325404e4b4586d6))) (q (q (w 0x27446494b699912 0x15ea5d8c379180a 0x24b25fec47d0902 0x1b3c3614c058afe) (w 0x301660288d0997f 0x18442d2835717fa 0x129a5fec8cd10c6 0x310c0f2812309fe)) (q (w 0x179c206806707de 0x110c12782510b1a 0x18f2091c44b0126 0xe5c0bd88dd07c6) (w 0xcfc06887ef070a 0x1afc3698951152e 0x113423f84430902 0xd7418086110896))))) (q (q (q (q (w 0x21243e6857f18ca 0x233409183330672 0x256c4bc412391b2 0x48c416495b860e) (w 0x33062c485bc8247 0x2ff443d812311a2 0xa4c14f829d02a6 0x4c00581ff0402)) (q (w 0x1134431827b04f2 0x96c225809b0132 0x13ac3f7409b91b2 0x7940eb88c90247) (w 0x806225844d0886 0xd1446481810245 0x11fc22183eb0a7e 0x138c225844d08f6))) (q (q (w 0x9e61b3882c8247 0x2aca13dc47d1559 0x218e362876b0a52 0x218e43189d51059) (w 0x191c5fec27910f5 0x187c51b88631192 0x3ac22a48638c16 0x33160c08185028a)) (q (w 0x1fbc662820116c9 0x191c46484eb0403 0x138c431839110f6 0x112c22684430c3e) (w 0x237430585bd043a 0x120423d85f904f6 0x12dc462427b8b12 0x1943e68863898a)))) (q (q (q (w 0x18242c288b3138a 0x162413d875d0e92 0x9b4149829f053a 0x113423f84430b76) (w 0x235404d85a508fa 0x9ee42488d911a2 0x9ec2c482310b79 0x9ee46a88d1119a)) (q (w 0x1d1c4a48279146d 0x311a2dec57d0c12 0x16f4623c87b0666 0x11fc2408b5b11ba) (w 0x11fc2408b1a998b 0x1fbc0ef8b629637 0x28dc30f83730246 0x20b430487471292))) (q (q (w 0x2c6c46e860b0b1a 0xa7c225844d0886 0xa4c14e85e70afa 0x29416e41238b4a) (w 0xc741e683cb056e 0x1bd431e86b3070a 0x27ac300860f11ba 0x100413c8621146e)) (q (w 0x24ec4df89490ab2 0x1d143a88747128a 0x12042c688b30c12 0x2354447847308fe) (w 0x10062be854504fa 0x3314424812310f6 0x26c13d85a50bce 0x2354466829d0526))))))) (q (q (q (q (q (q (w 0x344253412391b2 0x138c30083131637 0x1564313862107fe 0x1d1c35f89bf1292) (w 0x15fc41686090ea2 0x23642d2887b04f2 0x2d8a13cc8cd0a8a 0x1c842ac83ff0852)) (q (w 0x802667c47d08f6 0x28dc30f837309c6 0x15fc4168ccf0eba 0x190c32388dd0c16) (w 0x15140918ad104f2 0xa4c14f829d119a 0x112c226844304da 0x235404d88d90b4a))) (q (q (w 0x113422185bb04f6 0x48e3a68a3c8137 0xf02100c4cb0f99 0x15fc09142798c52) (w 0x4e609c86ba8247 0x156a13dc20f0245 0x1afc521429d9282 0x25061c283ca853f)) (q (w 0x333e22684430b75 0x334617f83910639 0x8fe123823f15a1 0x2712123c2db1315) (w 0x2d8c5b289c580ca 0x334e05e832095a3 0x84c5ad865f1092 0xc4c5c186f50416)))) (q (q (q (w 0x184430784e90622 0x188431389eb0c02 0x190443d88c906ce 0x11fc22184810c86) (w 0x1e5c239844b089a 0x1afc3a28945111e 0x33663a389490ea2 0x3c466dcb090f99)) (q (w 0x84c154865f02d6 0x223c3cb82050416 0x115400d854881e3 0x1bbc05e8ab10c56) (w 0x3c4091831511a2 0x223c3cb84730dea 0x1afc3a2898505de 0x13941b3887b0ea2))) (q (q (w 0xbfc305861f09d2 0x26c1a8834b028a 0xdcc3f7835d1706 0x1d1c4a485a5146e) (w 0x23546678caf119a 0xc56221844b089a 0x22cc216805d08a9 0x23442c283ff1562)) (q (w 0x11ec091855b0abe 0x3cc66d442d88fa 0x3c4154867902d6 0x1cf4063842d040a) (w 0xd2c0a283150a8e 0x27541908385073a 0x179c177809b05fe 0xd444df8745128a))))) (q (q (q (q (w 0xdcc3f7835d1706 0x23242728443089a 0x28dc1b3887b0c8e 0x336446e860b0c3e) (w 0x112c6678caf119a 0x1d1c4a485a511aa 0x15fc0b58a1081e3 0x23441f2834b0a8a)) (q (w 0xc561188333073e 0x1fbc18a80f11091 0xd9c1b98b8310f6 0x237451b835106ba) (w 0x1694226844319b2 0x112c65782ef0136 0x87446a8ccf119a 0x3c63a38949137e))) (q (q (w 0xd9c6688a59146d 0x191c320887b11ba 0x234218ac21d15a2 0xc5442482311346) (w 0x112c65785a501e2 0x23542f38ccf119a 0x266c2fc40f1905a 0x156420f8b8e862b)) (q (w 0x1b1c4df86f9083f 0xf9a216c5450d86 0x25e443d8b8306ee 0xe1431e88dd0b7a) (w 0x212417f842d13aa 0x112c226847f0886 0x23442be823f043a 0x17e42c688b30b12)))) (q (q (q (w 0x8fe177848108f6 0xd441ae8cc51705 0x17e4225844d0886 0x2372216c48108f6) (w 0x24b222ac60b1842 0x11ec2fc857d085a 0x20b411f84550902 0x32bc17785a501e2)) (q (w 0x235466788cd0896 0xd9c6238b8281e3 0x112c226844306ba 0x1154496882d06a2) (w 0x3304468857f05de 0x2e0c5ad88dc847f 0x110c24086110c16 0x10b6225844d08fe))) (q (q (w 0x2ff222accc11809 0x48c10282510666 0x8fc2f3842d08aa 0x234446682ef0b4a) (w 0xce45b2423f9982 0x32bc1b3887b0c8e 0x3c42f382510896 0x81446a8ccf05de)) (q (w 0x10042fc4455905a 0x2354177848108f6 0x1fbc62182008803 0x100443d882d06e6) (w 0x11542fc858d1166 0x11ec22184810246 0x234417785a5089a 0x8fc42488cd1982)))))) (q (q (q (q (q (w 0x333c2258caf01e2 0x2242100c35111aa 0x24f432a80bd15e2 0x9444787970416) (w 0x189c22b86f1105a 0x26fc4a48b830ab2 0x183c30689450d7e 0x1d143a887470c22)) (q (w 0x110c3048123125a 0x223c239844b089a 0x23442bf85450b4a 0x8fc42488cd1982) (w 0x115663486f08803 0x189c1bd84570fde 0x25245c1893d0ab2 0x183c30686bf137e))) (q (q (w 0x1d1c10582130c22 0x1824091892d0ea2 0x112c2268443105a 0x1514447879708e6) (w 0x212410084010afe 0x3c466088d1047e 0x112c657809b0b4a 0x26e46a8ccf119a)) (q (w 0x218a078c367146d 0x12da100c47d08fe 0x25e211fc47d08fe 0x8646644401860e) (w 0x17dc3238b628a8f 0x120443d858d05f2 0x152604d88d508f6 0x25022dec58d16c5)))) (q (q (q (w 0x19042fb863d05ae 0x235423d847f0902 0x6cc29f45e78136 0x11fc16b85ef07a2) (w 0x169c46645ef88f6 0x21ee2d6892c90c7 0x13445d080a51315 0xf342c982bb08b6)) (q (w 0x18bc3168a371616 0x2374305839114ca 0x223c3cb84730bce 0x7cc05e82149193) (w 0x1e5c23989d51122 0x18fa468c021111e 0xc4442488d1070a 0x183c306842d11ba))) (q (q (w 0x189c3118b0b1446 0x251435f8949112e 0x18243a287510e8e 0x15f41b3847f0902) (w 0x12062de88d4885b 0x24da2dec8630de5 0x110406a88d18416 0x1e5c23988630de6)) (q (w 0x1bc24a0c45b111e 0xc4444d886390c6 0x223c3cb84731282 0x15724a0c45b06ce) (w 0x226c39685b1104e 0x223c3cb83110c06 0x197c397455d81a2 0x154c43a85b10176))))) (q (q (q (q (w 0xac437b807303f2 0x1574102830d0556 0x2acc1c58b8306f6 0x134c49784d10fde) (w 0x11342218941087e 0x1e5c22580990126 0x15f404d888f0f36 0x17bc4df852704fa)) (q (w 0x182c4c288d509c6 0x179c46e80f108b6 0x218a0fcc94906ce 0x23122aec88f08e6) (w 0x22cc2088875097e 0xac42c6856d00e6 0xdec28682230556 0x13443f78cc70c56))) (q (q (w 0x1a842ae843f125e 0x226c10280050e66 0x2e0c3018303060a 0x7e454d83130632) (w 0x24c226847f0886 0x1e5c23e844b0132 0x15f404d888f0f36 0x235427185ef0e4a)) (q (w 0x182c4c288c91092 0x179c46e80f108b6 0x1f32049c94906ce 0x14ec0ec80998402) (w 0x11fc221892f0fde 0xd9c225844d08f6 0x84c466409b89c6 0xc6406d85bc83f3)))) (q (q (q (w 0x116c049809b03f2 0x25242f388dd01e2 0x1d443a3893b0d7e 0x120429386090e8a) (w 0x223c239827d085a 0x152441683670afa 0x252434888cc8127 0xd9c3a887470d7e)) (q (w 0x20b4049880f0c12 0x2ea2049c5490afa 0x24c46c409b86ca 0x7e607e832c8127) (w 0x22cc261823f1189 0x24e04c8093138a 0x189a04cc7c70631 0x7cc32b420189da))) (q (q (w 0x34c06c865e847f 0x110e0eb8b08885b 0xd54225c3870795 0xe2c1a983cc889b) (w 0x13f427a8bb288e7 0x322c5c5447b8ff6 0x1f9440284f509fa 0xc4223ec37306e2)) (q (w 0xa4253447f9586 0x120610c8253005a 0x241a25fc8270abd 0xd9c3f245499546) (w 0x129a2aecac50ff6 0x179e07585bd8816 0x27d444383711009 0x2cac01a81848bdf)))))))) (q (q (q (q (q (q (q (w 0x241a32bc0790552 0x2152396c81d06e2 0xd9c441472f956a 0x24c48c479791fe) (w 0x276049809c8f37 0x1e3a3e3c09313a1 0x24c4f9478f8126 0x203e049895e8f9b)) (q (w 0x28aa416c09312e5 0x24c52548498126 0x21d604989ca90c7 0x27ea447c0931675) (w 0x24c4e048b38126 0x23260498a00918b 0x2b72466c0931429 0x24c4e648d58126))) (q (q (w 0x23760498ae291b3 0xb8200bc093002d 0x24c3a542e18126 0x1ab604986ac8e97) (w 0x5248cc09316cd 0x24c00640158126 0x25060498a56801b 0x319a4afc0931889)) (q (w 0x24c52349738126 0x266e0498c0e92f3 0x29424e0c0931659 0x24c64949c58126) (w 0x1b8604986e09397 0x32821ebc09307ad 0x24c50e49cd8126 0x27ce0498ade93a3)))) (q (q (q (w 0x2da2058c0930161 0x24c5d849fb8126 0x43608684b68127 0x129a500c415165d) (w 0xe145094a1589c6 0x28ae3cd8b0c943b 0x12f2523c5d10139 0x1c42525c049009a)) (q (w 0x10242534a51802e 0x19ee2c3867a94af 0xc42551c5871559 0x13f42f34ab594d2) (w 0x5c006873e8bcf 0x5c1fd4ac3802a 0x5c3bd4ac5802a 0x1d02568c015001a))) (q (q (w 0x2b760068015002e 0x3400a83fd096d 0x7ba4e6c4f7139a 0x5fc0c1819f0156) (w 0x2b8e0a38ad095bf 0x2bc647b85851179 0xccc4e2804b1935 0x25a42d68a34938b)) (q (w 0x2c361a9886e946b 0x1f8a054c0a90fc1 0x221a595c36506a6 0xd9c42c4b0d961a) (w 0x15d2586cb0d178e 0x2732596c5890b9a 0x1fa42b949cd89e2 0x1734620457b8af6))))) (q (q (q (q (w 0x2cbe2788ae08fd3 0x2cee0ef84f916a5 0x1f0a5a9c51b0c75 0x37c3a94b6393f2) (w 0x2d9e2c98bce96cb 0x4ac46c8035049d 0xcb25b4c059166a 0x4ba5c7c3370462)) (q (w 0x18404e4ba983aa 0x2e060dc8b809763 0x4ba030c0611751 0x23544594ba980a6) (w 0x7544b54bc79902 0x250448a42f585ea 0x16002873692d7 0x1cd239bc80916e1))) (q (q (w 0x20260068015002e 0x2725e7c1d50139 0x4a4097810300be 0x301600a875a97fb) (w 0x247a607c51b0c6d 0x40c04e491f8b12 0x7840e7809c9843 0x311628d863e9883)) (q (w 0x95a391c7230c41 0x272623c2310dc2 0x8c43704c678a3e 0x31a62498afa8dc3) (w 0x324e19b8231064d 0x39402981d5024d 0x3400b8c0480a7 0x1be0378184980b)))) (q (q (q (w 0x328640d837d0ff5 0x18ea5c0c0bf1701 0x278439f4c6798ce 0x1944d4812b01d2) (w 0xcdc0828be70832 0x331632088fc9983 0xcc25decbbd17b5 0x286211bc2370762)) (q (w 0x3943a04bdb81fa 0x26ac5214cc981be 0x331c377862a9357 0x2fe45868838998f) (w 0x20841aa87fe999f 0xdac3ff4355940a 0x3724fac9f51072 0x26418840018002))) (q (q (w 0x6d40de865c8133 0x336601f8868940b 0x15ea66dc1bd0cc1 0x2c0c04e457b85a6) (w 0x2ec2581c00f028a 0x10443f54bb1808e 0x337e0e4817a99bb 0x2e6a5ffc21d17fd)) (q (w 0x7245e74ce18c2e 0x492671c125179f 0xf2a672c05f03aa 0x24ec1a084731702) (w 0x185c3a287510d9a 0x841a983010716 0x2c562be8b149703 0x338e02c80e519c5)))))) (q (q (q (q (q (w 0x88a673c0df0ef5 0x273a674c6530d3a 0x3946734ceb8766 0x29416c81c699cf) (w 0x93a676c3cd0796 0xd943f84cef845a 0xbb404e4cf1905e 0x85c1278cf385be)) (q (w 0x33de39885c299eb 0xf324d5c9ab08e5 0x24ec317852b8a56 0x33e63a28751130a) (w 0x2b7267dc1b3024d 0x102401d4add8b3e 0x33fe22c855099fb 0x4ac09480af10e9))) (q (q (w 0x2a943f84d01820a 0x50466f4d0391ce 0x2a6c5c08a4299bf 0x10c25c0c7510d7e) (w 0x28b41884d058926 0x1b5c36c89851246 0x17f414e4a2d879a 0x1304472429d8c02)) (q (w 0x3f406f812a9a0f 0x278407283fc9a13 0xcdc0828d0117ce 0x34364ff89ba9a17) (w 0x20ba682c58d1a09 0x3843a04d0f8982 0x250402d8d0c9a23 0x342a686c0650b1a)))) (q (q (q (w 0x342e19b8d0101be 0x324c4f08b6907f9 0xcdc0828be714fe 0x29e41e64a7f8462) (w 0x4ba53cc7511276 0x219406889fb016a 0x81416b89ab0cc6 0x15f4032867104ae)) (q (w 0x6fc53c86091226 0xcdc67887f1105e 0x1d4a53cc4c10462 0x4ac4d48d1381d2) (w 0x3456032833713c2 0x29fc68bc4c110f9 0x26a407483fc9a33 0x278420c80651a37))) (q (q (w 0xcdc0828d0117ce 0x4a467288749a3b 0x239268fc0e7066e 0x4ac63680491a1a) (w 0x244c07380651a12 0x347420d83370982 0x23843a489a29a43 0x33c44718d030eba)) (q (w 0x33c668e8d210982 0x6cc64a89ab10c9 0x19c4097809d040a 0x20bc032858b00c2) (w 0x347c08084c11226 0x29fc53c833701ce 0x18619b8cf11902 0x4145f38d150831))))) (q (q (q (q (w 0x1843c58d191a2e 0x31b468688ee80c3 0x106c48980651a12 0x1e8c19b8d0b01ce) (w 0x384074877a94f3 0x41468089e119e3 0xbbc4ba4d03866e 0x204c477885d0b1a)) (q (w 0x1d1c2d686bf1292 0x15fc304892d0ea2 0x340c489806511d6 0x182c1b38a790fe6) (w 0x231c19b88ed11e2 0x20c443f87a11132 0x15ec384491380c2 0x3f4080877b013a))) (q (q (w 0xcdc02c805f065a 0x23ba2bdc2310f46 0x15ec196810112d6 0x1e8c489823114fe) (w 0x33ea030c33700c2 0x83c18c457b81de 0x840f9867c8f47 0x25d626388c09227)) (q (w 0x2f9c68089e11a35 0x29e60328337020a 0x1844798975142e 0xe441c5883c80c3) (w 0x33ee0d083c094ff 0x2d9250cc0ff1431 0xcc2064b6581ca 0x10402183229a07)))) (q (q (q (w 0xdb44a68b0a8647 0x342606f8a18929b 0x10ba685c2c30639 0x2c441e64d0d8072) (w 0xaec5f5831c9a2b 0x51c0064beb856e 0x51465480149a33 0x34760d381509a37)) (q (w 0x25360df84eb1299 0x261418f8ac11565 0xdb41e64ac1928a 0x34741a64d1f837e) (w 0x182c5ce4d1d868e 0xf5c3a94d219152 0x2afc4484d239a12 0x344a692c945130a))) (q (q (w 0x15745804d1381c2 0x1f92580c0d101ce 0x221c0738b0109d6 0x349e16f8cb89603) (w 0x34a623c84770c61 0x2a1a695c9ad0561 0x61c0f64a878afe 0x94c34180b501ee)) (q (w 0x3442be81270ca6 0x2f4102802103e6 0x30dc49e860901de 0x2514491874917e2) (w 0x1b5c36c86db043a 0x6fc1b2809b153e 0x61e1c8811302aa 0x34aa54fc0590255))))))) (q (q (q (q (q (q (w 0x21f2695c0730432 0x26044414d2d9302 0x24ec2958ab29a5f 0x14ae3ab8763130a) (w 0x14a4296897b1565 0x2624bdc52b0c46 0x316e33a865d18b6 0x2fc449e80bd1225)) (q (w 0x1d444a286bf19a2 0x1f9c3378a530e8a 0x214a489c2ff0eea 0x1d743a489a3197a) (w 0x213c2718cbb1616 0x14b42948a2c94a7 0x182451b8b0b0aaa 0x14ae3058cf90a56))) (q (q (w 0x26142be898110a1 0x16b43ab892d0246 0xf5c4008c63041e 0x14ac53f8a190eaa) (w 0x213c5298c270812 0x131c422860b01ce 0x2144500852e945b 0x1e0462d89a3014e)) (q (w 0x213c0df88471082 0x1afc3a4871707a2 0x1d841ca83931276 0x2a944a687630eba) (w 0x28b43f084eb037e 0x215439784c7108a 0x28b626388be9403 0x864039803b0812)))) (q (q (q (w 0xf5c50c877700b2 0x15742f78b0d01ce 0x14ac45c4a5386ce 0x32ee1c884c7117e) (w 0x281e07781b3140d 0x251449d8bf1079a 0x32f61c887450ea2 0x279c55d8d051841)) (q (w 0x268c48188ff082a 0x244c65e87b311f2 0x25ea489c0650226 0x244e1c889130c16) (w 0x253445487b1030d 0x12a465d80651226 0x1845008a530722 0x244e2638828830f))) (q (q (w 0x864039803b0812 0x28641eb874300b2 0x1f7c0738bf913ea 0x25ec41c8391129a) (w 0x20e440f860b0722 0x239a0c3c061030e 0x28061b3897b8982 0x1304473852b11c1)) (q (w 0x343c48583911402 0x21da0c3c061030e 0x10544bf452b898e 0x18242be857f1106) (w 0x14ac69288810e8a 0x242e43e88870c16 0x348c10c8409176d 0x9744b44a0180ca))))) (q (q (q (q (w 0x221c40285ef04bb 0x15f42bf8d2e9433 0x1d744c287490c12 0x1f942ae8aa50eae) (w 0x21dc4408a191402 0x242c1cb8859098e 0x221c30582ff10fa 0x20fc41184c11602)) (q (w 0x94a0c3c061030e 0x18b2485c2170456 0x261439e8cd10ace 0x159e17f8391128a) (w 0x237a500c57f11d5 0x22445598ac1095a 0xbfc1c88945130a 0x3c42aa88ea9433))) (q (q (w 0x1d143ab8c370c12 0x28661b38a190d6a 0x159c44884af1565 0x182c1c88945130a) (w 0x18450c884c895f 0x20c40c388f110fe 0xadc11f4187830e 0xf2c1e689d5014a)) (q (w 0x24044d188fa847f 0x230444880ef13ce 0x285c26389450e92 0x23cc04d86d70db6) (w 0x224405e823e8acf 0x91c60e423f8042 0x329250ccbfb186a 0x1ca2529c9690b5a)))) (q (q (q (w 0x15543044ac18176 0x1d1461b86271603 0x1b0c4a289231292 0x224450387fc976f) (w 0xea2b3c567079a 0x864204809d00d6 0x12ec394810301d2 0x2ce4518826915de)) (q (w 0xe1c4388349068e 0x1ede03287b7070a 0x279c3a489a31201 0x22442b380ef0db6) (w 0x1945db87b70acf 0x285c263881d1182 0x23cc47d82ff14a6 0x22444d18a748f6f))) (q (q (w 0x1b5c36d89450e92 0x9d42c04a07879a 0xd1c68481470e52 0xe141c388710692) (w 0x23042038409140e 0x285c263852d094e 0x138c27587fd01ce 0x1ede47988fb0f6e)) (q (w 0x189c4f5892f0f0d 0x1afc4a48897186e 0xbfc52987510e8e 0x3fc20487288f0f) (w 0x24045588a9113ce 0x1e1c30489a30afa 0xe1c438837b0ffa 0x2edc40e80650ace)))))) (q (q (q (q (q (w 0x131c46088fb14a6 0x236c45687b5142e 0x159e3db82ff11e6 0x24cc36d875d1431) (w 0x21c41bd881d12d2 0x23ec503838d070e 0x285c263852d1182 0x13ac27484e50ffa)) (q (w 0x152417f87b70ace 0x241c46d88ad0f6a 0x2224030885711e6 0x1860c3883b030e) (w 0x61e30a85030c5d 0x17d2123cc35048d 0x157c44e45038b7e 0x93a2b3c3f907e6))) (q (q (w 0x187a30acc891282 0x16fc4f747879406 0x27be08484ba8f6f 0x281e0a28adf019d) (w 0x285e014803717d9 0x15a2518c0cb069d 0x268253ac3f507f2 0xb6c1e749a18b1a)) (q (w 0x28f21e7c369037a 0x268447e4adf8b4a 0x2ede20d89a095df 0x16344a08bdf0139) (w 0x41c09f80ce97bf 0x2f7c1168250820f 0x8fa09fc58d1282 0x13ec68d4bf98316)))) (q (q (q (w 0x30860a2817f09e6 0x5fc03981450e85 0x1562644c3d7030a 0x892652c3f307f2) (w 0x32f619f8cbb83f6 0x6140a280730031 0x6dc5dc4cf982fe 0x63e0c781c69773)) (q (w 0x2942682c1dd0f99 0x892528c015001a 0x1daa687c6df0d3a 0xf5c67c4c1b9836) (w 0x333e1e28cce99f3 0x30da691c2df0139 0x2fc41e6893d17f2 0x1d444a2893b0d7e))) (q (q (w 0xc141894bf98e8a 0x34c602f824e9a5f 0x2c7a234c4691a05 0xdec68d4b1f83c2) (w 0x2f6e0718bda9a07 0x2f1a4e8c64313a1 0x4467a4bc7866e 0x338e0038ce299eb)) (q (w 0x32b2610c37b1841 0x32044fd4cad87ae 0x2da60038b6893f7 0x294a581c37b1605) (w 0xdec6444a5386e2 0x33e61bd8cf89913 0x311a23ec36708f9 0x320430a4c478666))))) (q (q (q (q (w 0xa36047828c8c2b 0x91a50cc36b1431 0x162c548424786d6 0x1a461b886909523) (w 0xa32231c61108c5 0xb64123428d888e 0x8fe187823e848f 0xf341e580a5031d)) (q (w 0x32060988164831f 0xc1c30b8cbd0801 0x2e84300831e997b 0x51439f4ba18316) (w 0x216c30b8ba69a37 0x34ce1188330974f 0x268269ac5ab0ab1 0x1a8c39c4d3780ca))) (q (q (w 0xb0c2cd8cbd0a1a 0x26142008a2f0c5a 0x1a8e18389450d9a 0x11602280430ad9) (w 0x34e62c1857f1171 0x340a69dc45b17b1 0x281c69ec4fd09ea 0x38c075875a940f)) (q (w 0x2c9465b8c049a7f 0xffc62a4d4186f6 0x3a45d44c558622 0x350e07480189753) (w 0x19453b8a81176d 0x19f418c4bb7866e 0x351e01c83fa9a8b 0xab252bc0e914ad)))) (q (q (q (w 0x3526234840d08ce 0x25324abc5ad12ad 0x11a4253494d8722 0x185c55f89c69a97) (w 0x6255fc985128a 0x27c41e64d4d81c6 0x1dea4f8c1bb01ae 0x8526a7c0e301d6)) (q (w 0x3c44f5892f060a 0xd9c49189490626 0x35461058213041e 0x1d8c32e86bf1831) (w 0x6126a9cc6305b6 0xd9468a4d5581d6 0x288268ac1bb01ae 0x34c69d4d5781ae))) (q (q (w 0x3c44f1819509b2 0x25241a08ab312a2 0x1b6436689851246 0xe2c1b3860b0dae) (w 0x35c5ca4d3b8602 0x19cc3854d598376 0x2e7469d4673880a 0x3564180860b0dae)) (q (w 0xf4460c8bb89a77 0x1d8c6a9893b0d7e 0xe541b38c63041e 0x83c4ab4d5b8726) (w 0x354c49d8bb49abb 0x83c5a2876305b2 0x14ea5a2c36718c6 0x16a437a4bb5892a)))))))))) (w 0x116c3794d538b5e 0x28dc5858c351abf 0x116c2688b669ac3 0x5b3ca371616))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,10182728842672787832839),(2,13540207406371123019780),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,131952268165252),(19,129659803073003585993244677),(31,837725059920863261),(34,1612345848116297735),(40,1459208065542299652),(41,707149264204210309),(45,1044945627757355141),(48,139653010686105),(51,900803498022609028),(55,66498484090639526938181777),(70,14942214005766452543494),(73,9445602263284059447430),(74,103366643687583),(76,983017480915942727563134345222),(77,11806353092076257058845),(78,95668115996806),(84,869298094389772316),(88,77378373745326614822183049),(120,14020097521898660306997),(123,10256777031044749778962),(124,10256777044239291965458),(125,102815008759955),(131,824246153520513171),(134,7932991764487086465170),(135,963857191877664914),(136,963870386419851410),(143,55617081703874596701413527),(145,59380540940324),(156,1391671665398423588),(157,2150158270771006118226433197432850),(159,72845197051661986773057670),(183,9445818464106941358256),(195,1720444883154198590),(196,792376530320781445275872280607),(199,435577382321772702863963788039392172638214),(225,1008892082800304153),(227,1947304454500553425822304321011718),(252,828762947891437715),(256,14020088505351476314141),(266,1393944955634238029669111417706056277599240196),(273,1324087980348203042),(274,1324114368627269666),(283,1040434330542137494),(284,1035927981531652258),(287,3568541194861193425228125765881074310231269382),(290,752189108969980052),(291,517249968732870609721648218416342255255558),(302,38388006913679454955257901),(303,314474552636862094993137106964),(304,7121289991997915218074),(305,2150098839976533167854894152990724),(313,1058452027922145455),(315,9408839381174296338594),(316,7084410011900531949695),(317,486445391383273517),(326,4219248810406530747288944932692101),(330,13134568225872584187940),(334,37178453918299658996064292),(335,1950094376739184676),(355,66498041368780108037496965),(368,58337570675921678262050950),(378,8892235962171398496401),(382,1148524020469555370),(388,14499438109751106387972),(394,13873104597441314422960),(395,93091900251240875354857492),(401,170428463505415),(407,7010591510957521100953),(426,102266124640317),(452,8707732492637753811089),(483,517249968874847473924858459855352206852102),(487,11806208975237772714001),(491,102815948365981),(504,89070240825411),(509,887298196832829572),(510,109412279795844),(512,1396185707433091110),(514,12913153249393756520478),(518,112163609419908),(521,179226167279687),(523,14362935495),(524,15436677319),(525,15436792007),(527,7261984084060103718817456974274598),(529,8560329692229294932105),(534,123615100264523036400721926),(544,269902968788186869195566759980),(545,7121298999746791448729),(546,923326993851793540),(549,11806208974139200823344),(550,11806208973589176516653),(551,986377388634980484),(552,1058434982672908420),(554,144294678971646624732074203901694396383236),(561,13909408013969573388314),(564,13423386765),(566,4482927561080443612780695676723345),(569,11806488200064876847136),(573,128657692524572),(574,596756922555961711857020411957),(575,38388006873147058308923428),(576,8560280138887887896709),(587,1080987069898653896),(588,1008921229187940496),(589,1080987069898653840),(592,1787978535861379090),(599,1022576860456646808565098930229),(604,999917328065290393),(607,107602515179686554009092132),(622,995415926924345531),(641,8892393620597372223599),(642,38387305919409498479984711),(644,1153061707843117231),(645,12913288357382577635358),(646,1648378493627318318),(656,1008928926708973726),(657,1144037465621479582),(658,1144036915530088606),(661,109964048474176),(675,8707709976289488380037),(676,1144019866924589109),(680,22972247214591635689095172),(686,105563585749045),(691,195720318050340),(700,1071983719337238694),(701,689132115975217175),(704,1144042962843959422),(720,14429634655),(732,16108069036),(734,120960037585029),(736,14093884496543895527471),(737,1648386740300103726),(738,900820541996081253),(746,1153061708111528111),(748,1144046262788374758),(749,1080995317913796782),(750,1144045712696983726),(755,13758603397),(759,105564659490869),(771,1945622115810689074),(778,8892159406475895406728),(808,247607956756579826726766428164),(809,14499438098204019703812),(810,14647012050793696116740),(811,507612242114560930430376452229),(812,14794586003383372529668),(813,123709756498079),(814,14610172612439680614406),(815,15089733908562725355524),(816,15089787958356128956422),(817,19647258416743740181053460),(818,309517654655852345188011122724),(819,65893320078453872773988488),(820,14351918195407746891782),(821,3514653),(822,3547417),(823,25234210844),(824,8560329682331475583112),(825,29017724957496356041375762),(826,14462598659850004201478),(827,7674638256168252833925),(828,1837518131762454546),(829,1148550411634532553),(830,163418362088262686699541282820),(831,3252501),(832,3350805),(835,3350807),(836,148568824826174063128862687240),(837,3449113),(838,139651399745662),(839,10293688548984243838994),(840,14020912673430744506413),(841,3350811),(842,846779546565206189),(843,3547421),(844,4237314471934450431324449309025285611068719110),(845,108312365498509),(847,3252519),(849,1022576860345961826778983391287),(850,2251510887994791519974630409420804),(851,3350827),(852,3481901),(853,3547437),(854,842273746370896019),(857,3350833),(859,828762947018973320),(860,1391681010508718133),(863,3547445),(864,123709756727494),(866,3449143),(869,3547447),(870,3383611),(871,3416379),(873,3547451),(874,89070240825351),(878,468410099401359392),(879,14499618272979467206722),(880,8523265057399088816262),(881,3252549),(884,3252551),(886,968378385838825619),(887,33551602663466231138893870),(888,14610298737421724516418),(889,262472305979671133941301526556),(890,15053020595190753755202),(891,1878068121400131634),(892,3481959),(893,3514711),(894,3252569),(895,3318111),(897,89070240825423),(900,104465954168995),(903,126456052408487),(904,900808995714924616),(907,3514721),(908,774708206148550700),(911,3088741),(912,3449189),(913,309521886043808464729033637924),(914,3383655),(915,3449191),(916,1144003375592931454),(918,1144008871808311349),(919,864791188107345973),(922,89070240825444),(923,8191340761511590469789),(925,729668911339962396),(926,1860053722890649650),(927,1035916984536039526),(928,963859390498111574),(929,89070240825396),(932,3449209),(933,869292046472691846),(934,2924648),(937,864780198695960640),(938,819744202422255670),(940,3121505),(941,729666712316706840),(943,13208332683068834390054),(946,1085496718383702214),(947,3144083010451462239192467322085426),(955,89070240825468),(957,1008895386771816544),(963,1724947384947802204),(967,6899906537417474179206),(971,1035933474257084469),(973,1013405584475791494),(977,11363649245956354187284),(987,8892375593002575192173),(995,869299743993495686),(998,6936818033366131671174),(1012,1148550411634614487),(1014,386269332112014665571836854288),(1015,1053962173263609884),(1028,128657491853412),(1031,1013416030708703366),(1043,14765162565),(1046,1013405584475758726),(1057,65893984305373307922112576),(1060,6899906537417474154630),(1070,63144577091456966753701091441725644806),(1073,1085473624947933318),(1082,828762947555868816),(1085,4612235514763310235693),(1094,8080516166485946712196),(1095,1085464828586475654),(1096,1396149973036736534),(1097,980563363679057017564230549533),(1099,15385147558008749203476),(1101,14647012061241271173124),(1103,71636086715060426458071173),(1105,1062973220876525708),(1107,118207836004499),(1109,72845197015620544632070284),(1111,109961364119576),(1113,855784544783171718),(1122,77378373745326614822183056),(1124,1148524020670529670),(1126,1148522920890466438),(1128,144296506903534699018170883200149044117508),(1130,1148522920622030982),(1132,105015240040582),(1134,869299743725060230),(1156,16108011625),(1157,8560329678483788947592),(1158,14362542177),(1159,123159665246304),(1160,117661166739542),(1161,13422567476),(1162,8892371076209278582920),(1163,1044941228704391304),(1164,65893984296366659362726035),(1165,584365431650461100515561529484),(1166,23575861470594266571079686),(1167,9445818464107210006701),(1168,9445818464107209531497),(1169,3416373),(1170,468407350286786596),(1171,128106594926636),(1172,1697925787183579228),(1173,3121256),(1174,563017030879215676),(1175,1711436583984922653),(1176,1711436585125773371),(1177,3449141),(1178,15034024088),(1179,2150158270771006118228631549427716),(1180,1396198901773951026),(1181,3547457),(1182,1387141674270367764),(1183,3481957),(1184,132503030710406),(1185,1697892797807820832),(1186,3383607),(1187,2629943),(1188,3416445),(1189,3121473),(1190,4686035998006323896349),(1191,1004400035360940166),(1192,1387177408666705940),(1193,3121461),(1194,8892375579807764914321),(1195,314474552747727231760134938660),(1196,3375208),(1197,572014331240570918),(1198,8892375584755567329433),(1199,869290396399935622),(1200,8892235963821135560743),(1201,123158724870169),(1202,900799649261617176),(1203,11363649245956354228269),(1204,11363757354887399489581),(1205,72846303856306408943321222),(1206,2531432),(1207,14362935448),(1208,9445818439365110784153),(1209,72846303851786315970445446),(1210,139651399532641),(1211,1153027620230865041),(1212,633902378027486218912896761990),(1213,14362312801),(1214,999920078253711519),(1215,574474000999981869804061909045),(1216,115460976102897012328882298),(1217,100065961246871),(1218,3383679),(1219,37782916774043986845630496),(1220,1445689568937787414),(1221,2150158270771006118235229424582662),(1222,14093884496543291498551),(1223,1004422574141300882),(1224,9445818464106941382849),(1225,1441240395807178812),(1226,9445818464107210014913),(1227,1013416031379726471),(1228,725163659357847616),(1229,9445602263833748152454),(1230,9445818456959310438560),(1231,56631627382820),(1232,1085491218744918152),(1233,25233776741),(1234,101715093749812),(1235,109963377836086),(1236,828746454143230088),(1237,4685765761137155276832),(1238,11878793260),(1239,8892235962172002566280),(1240,15636955188),(1241,1044962121573015718),(1242,14020088513049668321325),(1243,14764515349),(1244,1148524020469555354),(1245,70125113858429536483459204),(1246,8560118009301235204228),(1247,3416421),(1248,64986884076261718455615622),(1249,828759099466383399),(1250,106115422937245),(1251,1396185707433091094),(1252,106115154436246),(1253,77378373754336014710841478),(1254,1053966022762799319),(1255,855785096552407190),(1256,77077913200374232416256134),(1257,465518653890705178656339263620),(1258,1396149973036736550),(1259,257522057164172485525500239908),(1260,1153061708312879287),(1261,1387138925356941332),(1262,468404601373360148),(1263,8560118002701748928556),(1264,101167352012950),(1265,1711436584052023349),(1266,14020097521898190503981),(1267,127008023060630),(1268,855786745148776602),(1269,1711436585059000380),(1270,633893310308972270357711093904),(1271,122060220588179),(1272,19647332235247981189898265),(1273,106114751643782),(1274,11543257149),(1275,8892375579808369000584),(1276,684582881582293016),(1277,842274297670320272),(1278,869297544769233046),(1279,1044936280432205960),(1280,123152349585504),(1281,3137917),(1282,119686534126683053747314694),(1283,4543735177019473144369941534900371),(1284,842274297670394006),(1285,1148520721666203798),(1286,139652339056737),(1287,14093884498192760496190),(1288,7221003337553885376090680167538786),(1289,1153061707440644286),(1290,13154549853),(1291,8892375602350102061189),(1292,34714232175998011382568290275386300969195655241734),(1293,1040453574143320214),(1294,1153061707440644159),(1295,846779546565075101),(1296,2287666511357753344020),(1297,1711436584052031539),(1298,15034138776),(1299,725165861937872960),(1300,9445881516150992011439),(1301,633902377437140868958155677830),(1302,13422788705),(1303,94905362591999278646181930),(1304,855786744947318931),(1305,1058450378654703789),(1306,37783433323407698110595117),(1307,1711437685778645052),(1308,995382389537726610),(1309,9408911454712460968123),(1310,1603340847884836900),(1311,1744450650320982405170890815881220),(1312,1013431975908999325),(1313,1387144423317872676),(1314,9445818456959444320401),(1315,9408924976504311513222),(1316,11363757328498919055396),(1317,1761415),(1318,9445818463005819084976),(1319,1148550411701772471),(1320,1053962173263970376),(1321,4612140932570844381229),(1322,127558852591799),(1323,120959769190533),(1324,3121463),(1325,3137845),(1326,1391682112235339836),(1327,3121467),(1328,130857454854307),(1329,8892344074404401520793),(1330,11806488200064943972400),(1331,1711436585126092860),(1332,93394131737694472273100836),(1333,67402300479527328521109564),(1334,170427993702407),(1335,968375087236694169),(1336,128655344099495),(1337,71334187369106840803901597),(1338,1612349146718330947),(1339,118210252169369),(1340,118210990366873),(1341,968378385838825625),(1342,11806208975238779346969),(1343,837769594772398143),(1344,127006345199799),(1345,1008895387174584452),(1346,9445602261634255159359),(1347,1612349146651205702),(1348,1873533183275270176),(1349,468407350152544276),(1350,11437373172956055093273),(1351,11363757329598632009764),(1352,1040449724913057945),(1353,7121294495598011400220),(1354,1711436585125814331),(1355,1387141124380139545),(1356,1396146124611698710),(1357,1387144423317872660),(1358,77380144853462115059105968),(1359,828746454143238277),(1360,139652339056665),(1361,1148550411634417862),(1362,14020097521897922068509),(1363,1711436584387567645),(1364,109961968525449),(1365,148569429399764337084931948552),(1366,1148550411701772486),(1367,8560194574893215695001),(1368,127006143783075),(1369,1720444885033271358),(1370,309517654655852327595355291684),(1371,8560194574893215694993),(1372,1085478023464272017),(1373,16175128751),(1374,7564011834922329342092),(1375,15237978948627123888183),(1376,1144003374653358099),(1377,1053968771273293926),(1378,8634058123378244501636),(1379,9445818439365110988960),(1380,14899929111),(1381,37783433282875301598502932),(1382,140203303690415),(1383,131949784834093),(1384,1053965472738410592),(1385,828750302635262097),(1386,77380661380305078736986272),(1387,7674638256168789745804),(1388,131957100593356),(1389,7932928714642595979400),(1390,8744738593318530015318),(1391,1603411766384828452),(1392,633898146455031147735736197296),(1393,70730425507637967457575008),(1394,905324690909896854),(1395,121510733471942),(1396,1067482317055295675),(1397,9445818464105129156753),(1398,104465954169007),(1399,8486515694336759365734),(1400,16107765865),(1401,1396220897979195442),(1402,9445602263833278415001),(1403,77380661380310575825158317),(1404,7674750854956036792460),(1405,77380661380308376802107568),(1406,1396170314471628838),(1407,77380661164111403284799648),(1408,206715501715493),(1409,463042169349179571497212215443),(1410,1400689311489966142),(1411,7010609527555657932954),(1412,7121298999746791473305),(1413,1711437685778513980),(1414,105565599014965),(1415,1153061708111863998),(1416,1445688469426184212),(1417,77077913394053208803385520),(1418,828759097587081255),(1419,1153061708246114494),(1420,9445818464105330507885),(1421,14765555733),(1422,837755300986986549),(1423,869278850789572753),(1424,7121298999747462693024),(1425,1153061708514549950),(1426,1058450378587480221),(1427,905324690909896852),(1428,1044936279761125521),(1429,837755296960454709),(1430,1148550411634393254),(1431,633898146455049163783513120944),(1432,1387199404939075637),(1433,8892344075504718520480),(1434,828750302635278469),(1435,716157013416116371),(1436,855787295844180131),(1437,1148541614467588253),(1438,9445818456959444811977),(1439,77380661380305079072645321),(1440,881506399244266231986502672420),(1441,13208945174268498165798),(1442,172884213631987387314530034325492374642694),(1443,6936768500367971164203),(1444,8781690615065086386346),(1445,8892344074403931758752),(1446,1744450644276205706123557501714436),(1447,1071984270166909129),(1448,9445881507354093740192),(1449,1153061707037991102),(1450,77077322904561674620371104),(1451,77077913200372033326022816),(1452,2150185509078721673959301611405318),(1453,1148548761762881719),(1454,123157517369398),(1455,963859390900879492),(1456,8117450202425389965459),(1457,864774695432921112),(1458,7084279393766033498176),(1459,7707630123940640747250698320052273),(1460,7047484989758218879109),(1461,8043748790673033355410),(1462,72544183140416739050102917),(1463,7121285486199130292377),(1464,999920078253678749),(1465,102816619536547),(1466,9408852908468268949664),(1467,93697912953314442981335090),(1468,9408924968811890999441),(1469,4543497451725481344975262858739716),(1470,56523776100114064710279313),(1471,117659959255191),(1472,7646782886665987351421507783270406),(1473,1053962173263855674),(1474,1053962173263740972),(1475,1819515279467397166),(1476,2875675),(1477,1053962173263904832),(1478,128657491853364),(1479,127005875183766),(1480,1053962173263822902),(1481,119688341966159519812812806),(1482,4685765761137155244052),(1483,1391648023146627120),(1484,120960976674843),(1485,14093884496543291547707),(1486,227057338966066),(1487,210015244730447),(1488,115463853326514027334213663),(1489,14462679751585358856222),(1490,11806208974139200626713),(1491,1860088912900251715),(1492,828750302635237509),(1493,94905178138070439944429594),(1494,13208945208903181590626),(1495,1720497661725851710),(1496,905319193217540233),(1497,128657491853436),(1498,8892344075504718184593),(1499,8892344063957833015449),(1500,119686534126683053747281926),(1501,1396149973305188374),(1502,28683330126454147512456834814838543505086860197911),(1503,1148524020201087126),(1504,141295700705376),(1505,628911625031406149845175746576),(1506,14093884496544365240375),(1507,140200014717072),(1508,8892402627246401446051),(1509,262469585527588075253608267780),(1510,1153061708514549982),(1511,783714856385847430),(1512,8523404677778193956936),(1513,1720506457818873950),(1514,15237560105068705497138),(1515,1040449724912951443),(1516,234973840395912376422046390803157348393671558875545618),(1517,842273746169569427),(1518,14093884496544365551703),(1519,72845197051657038970732678),(1520,77378373727307819138678941),(1521,140202833797318),(1522,1058448727910678691),(1523,118210789040281),(1524,56826376503412194704334981),(1525,115463853326514027334344751),(1526,8892375602350102446216),(1527,127008023060663),(1528,11437553318590417379350),(1529,855787295844049043),(1530,11363649242107861958661),(1531,72846488485888830138253452),(1532,62642445360522420075634699030449528838),(1533,11806353092076122857503),(1534,64986551989819749617008774),(1535,15237762763203378167878),(1536,8560194574893215678617),(1537,1391679361644118066),(1538,1053962173263577112),(1539,106389051217826614904102941),(1540,11806479192865823391789),(1541,15385471825980966084706),(1542,38388006945207401595723808),(1543,1153061708313092311),(1544,21103644591356310488466182758950109190),(1545,7416482938120404344968),(1546,1144045712898310318),(1547,3434420939639543337634424304236807586849013764),(1548,8052879221495280078494403244793862),(1549,3137640),(1550,3568263527607189239452275158109090302256349190),(1551,8032775075259351722838073734086716),(1552,68008977214817165452148883),(1553,1711436584387829820),(1554,869295893689606294),(1555,120959433679001),(1556,15385071003414905503812),(1557,9445818460806795624557),(1558,262472306053471621035021844508),(1559,837764097080401978),(1560,767592948843667946359604264982),(1561,11363464594523139924003),(1562,1711436585058664493),(1563,1387141674270367780),(1564,8560226109437932765329),(1565,9445818464105330712752),(1566,1153061708514181295),(1567,140203907358895),(1568,869290396399902854),(1569,9445602263833278390425),(1570,1148548761561784510),(1571,70126220802705889611022470),(1572,20771398466877200190775678618201882630),(1573,8892253984817319018653),(1574,1085496718383702182),(1575,1085496718316462281),(1576,91882088771732427979923472),(1577,982954919004746136508650536964),(1578,881506402527786677106802860068),(1579,881506399096678750456002289700),(1580,11252991316006586122306),(1581,419244659132234346855631746457575073382406),(1582,127006345191577),(1583,982944340424173133789904551940),(1584,13208337187768711389231),(1585,14020097521898190544941),(1586,3539048),(1587,77380661263192244219936902),(1588,77380661380308376332140689),(1589,10883930309550351187974),(1590,828749752879448200),(1591,1148550411701772454),(1592,77380144830929271703249072),(1593,11543224379),(1594,8560118009301302313093),(1595,8892371075659052818568),(1596,824246703410585736),(1597,1044936280230731909),(1598,1044936280432230533),(1599,140200082071727),(1600,85839452097665674579779596),(1601,1153061708312830135),(1602,1720444885033402462),(1603,105563317313560),(1604,66497819940298878983766068),(1605,1085496718316232877),(1606,8032775075259351700320075597234236),(1607,66497819940297229112336524),(1608,1878069771338743868),(1609,1040435979809398934),(1610,102816686727343),(1611,66499000599488434212601996),(1612,89070979162164),(1613,869297544769233062),(1614,8560194579841554874513),(1615,107598235323386771469148165),(1616,869298640253190172),(1617,64684320570944889342279825),(1618,1603340847951945795),(1619,8560194582588790284424),(1620,1058449279075852442),(1621,855787295844196525),(1622,628940037776913478527738871934),(1623,1085497816955330684),(1624,77380661380311127191584943),(1625,14020088501504527933500),(1626,1144014367621652543),(1627,986392784616775837),(1628,56826413396900891879309452),(1629,1324114368627302439),(1630,52178487109482210287297264083838361646),(1631,2580791),(1632,1035946124077375590),(1633,8670825501939333456026),(1634,1157565307403640934),(1635,7748194942241065255946335701008450),(1636,7895936133009253769302),(1637,9445881516151193452734),(1638,9445818439365111021728),(1639,12482781245),(1640,11437553318590417379366),(1641,11437229051169768382483),(1642,170159296342070071981092706858645609037828),(1643,8892199942722308997280),(1644,102258474131485),(1645,1012658528587207463445446500358),(1646,7379400247656378327068),(1647,56826413320329801267052684),(1648,1720444882952659003),(1649,6789185531782209126533),(1650,6789108968389319229585),(1651,8264871014483444801632),(1652,163424407381511107640194809860),(1653,6899911046515062464662),(1654,435577381976939552254095751695084300730374),(1655,6789226074625692434568),(1656,1008895387241717856),(1657,97318390186118),(1658,6789181033131055235208),(1659,1765480330611736622),(1660,72543666586538431497871508),(1661,9371810785588483047585),(1662,7416329789343385321605),(1663,32945885226412326380421124),(1664,968375087236587668),(1665,8043699253277296402579),(1666,68009014171356257410302086),(1667,16107880545),(1668,968376734759198867),(1669,11437481259347111985199),(1670,8560194582589058646149),(1671,2150187984958800258229001829802018),(1672,7895936130809961939030),(1673,864780199165861952),(1674,2398355982999265452057),(1675,117660629868608),(1676,8633995063634928296069),(1677,69520134439794206617665638),(1678,8043627195683057139858),(1679,11806479210458210877469),(1680,227057674510386),(1681,797232252404760710),(1682,124829523547186384442155061),(1683,6936818041063988297868),(1684,210015244378174),(1685,71333560112243892222951468),(1686,7748454942596049057018824895414336),(1687,1387141674135879699),(1688,6789194543930004414609),(1689,127006345191574),(1690,107599010100150317097787460),(1691,1085491218744918169),(1692,13422633063),(1693,794795893228024235897945235481),(1694,995398333597196435),(1695,729669461498568728),(1696,61662227405362346151051288),(1697,1080952981279645842),(1698,419238843394637221287680329752819869466628),(1699,887299847174111366),(1700,60453559790625153881505924),(1701,120959702040717),(1702,1080952981548081284),(1703,1008895387510153312),(1704,4649878258107266912397511789840967672558419974),(1705,123315045777652445849600045),(1706,8117414157133615825029),(1707,18740564061042715864014870),(1708,4685765761137155219481),(1709,172884213631987387314530038829092002013190),(1710,314474552747727231760135004205),(1711,269902968640626434001976442908),(1712,63140905975317195086855746815768502300)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2292856,get4 s2292856 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2292856 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27c26b1c2050631 0x167c1a649f186ca 0xe541c9891c9acb 0x1f7c1bd87fe9acf) (w 0x2cbe59789ec9ad3 0x201a6b5c0d11279 0x1d526b6c7e706f6 0x1d5640083d71a06)) (q (w 0x205c1eb8d030e7d 0x2d166ad8b449adf 0x58a6adc6030abd 0x317445d41638262) (w 0x331a62ec57f0b0a 0x35c65cf86df1746 0x35ce00780070eb5 0x6f40da8beb1239))) (q (q (w 0x34a419183cb079a 0x34a61b288388647 0x25144c286db0645 0xc8e49e86b51266) (w 0x35d641a8415105d 0x29226bbc555146d 0x35e632a889b040e 0x18b2281c5030c55)) (q (w 0x1d8c3b78a370f6e 0xf5c39f4d7b8c16 0xc0460189509afb 0x34a61b68d289807) (w 0x640038cf30a8d 0x323c03c8d0299e7 0x35fe0a687ee991f 0x235a6c0c2c30c59)))) (q (q (q (w 0x31625cfcb9f0c16 0x316648e82dd0f1a 0x262a6c1c5af0c4d 0x263a4c5c8950f3a) (w 0x263a51dcb5b1476 0x1464523498f89be 0x291e320863b0c72 0x324c5c8c31315)) (q (w 0x8442ad4b5b996e 0x219c1c3884c8ab7 0x12341468a729b0b 0x27465b8caf111e) (w 0xd240a0834704d2 0x361e320885294e7 0x205a6c4c3b50651 0x362e43587ab0f1e))) (q (q (w 0x2cfa56ac64115a9 0x147431d4b3f8c82 0x300e3088c028a3b 0x363617f83011079) (w 0x2932523c8d5148d 0x233461e4a4d8926 0x86401d4c3d813a 0x146c25d405580aa)) (q (w 0x60c055817e9b1f 0x24e64a289389b23 0x314a13bc277068d 0x251c4484c538426) (w 0x28a45154947879a 0x2a3c1068c169457 0xa5260bca8f040e 0x34c6bc4295841e))))) (q (q (q (q (w 0x83c61b4d938626 0x364e44d8d929b2b 0x365e378860f183d 0x366627e84f515a1) (w 0x25426cdc4f515b1 0x2cb26cec9e312a6 0x252c68f4b2d8462 0x9426cfc387154e)) (q (w 0x24f2594cb291a46 0x13e45154d2381ae 0x33f2515c58d091e 0xbb45f44cfd80ba) (w 0x14ba0f7c1ef0122 0x9bc1544be98a16 0xdec039803b16da 0x33f60398cfc9b43))) (q (q (w 0x13d464b4da38432 0x281e1bd8a06992f 0x2726d2c14702fd 0x13f402a8185012a) (w 0x1cc69380070816 0x106204ac37b0432 0x2f344e68b3f0fd2 0x251a3f4c51517c6)) (q (w 0x3bc4298837143a 0x1fe24e6c5150976 0x6cc0dd8b5109f2 0x27363f489f5139a) (w 0x287626284ed1315 0x28745a8c4c50fe1 0x287631086270c1e 0x30226d3c4c51095)))) (q (q (q (w 0x20426d4c38d05b2 0x13144724dab898a 0xb6c6158a1c9b5b 0x1d741e88c3505ae) (w 0xe341c789330db6 0x1fc406b8d15127a 0x25bc247858d1456 0x1314089879f105e)) (q (w 0x1fc4515896e943b 0x6ec26281130f3e 0x83460c4a1d943a 0x28746d34c2b9b26) (w 0x27344fa8dab1b5a 0x287626288e6939b 0x240a6c9cd910f99 0x27364e68a1d0fd2))) (q (q (w 0x1cf26d3c4c911d9 0x13244774dab8186 0x123420384329b5f 0x147c04e8ad100c6) (w 0x18ec2e485d10a36 0x163452583850c72 0xf3408a8b10891b 0x4645104b11928e)) (q (w 0x1234588cb11022e 0x44c26489351062 0x12364e689f51b5e 0x12346d7c1131449) (w 0x27340898b5d139a 0x234c60b8836891b 0x18224e6c7ad114a 0x248c20a87471212)))))) (q (q (q (q (q (w 0xb6c4e6c9cd117a 0x23da60bc38f071a 0x1b6449188371b2a 0x7044e64db187a2) (w 0xe341c78c171b62 0x20da4e6c4cb17c6 0x273632089cd1622 0x369a60bcd951781)) (q (w 0x1824475857f0cf6 0x20c460b89230e8e 0x273432784c9126a 0x123431483c50226) (w 0x19ee32088188c9f 0x193c33d84c91025 0x36b2327c9f5091a 0x193c2468daf0c82))) (q (q (w 0x361c0898b5c8c9f 0x15b2246c48d0c9e 0x182208c4110b06 0x2242327c1e31882) (w 0x79c523467b8332 0x24724e6c2f916ae 0x6241e582b50502 0x1d44366893b067e)) (q (w 0x1844304892d0e8a 0x43e0cf810e8503 0x188c3138611185d 0x2d5e26487d4948f) (w 0x29aa5aec57f0e69 0x12542a1854109c6 0x293e2c48a4e94d7 0xd2260bc22919e9)))) (q (q (q (w 0x281a14dc34f0536 0x114c2dd4a0781c6 0x131443e4c2f888e 0x369e32087e91b0f) (w 0x97a6d7c58918dd 0x97e40288870bde 0x22146d384c910fd 0xafc3164da78f86)) (q (w 0x221215fc399067e 0x24fc51e88831b5e 0x97c35d85ad1112 0x7f410b8319100a) (w 0x38407387530aba 0x208c01a80d1040a 0x369c0fec8871102 0x220c69688768733))) (q (q (w 0x15f42bf8585098a 0x248c4c287470c12 0x38c2ae83190d6a 0x182c12f82170ea6) (w 0x7f43e183991112 0x208c01a80d1040a 0x1f0a0fec8871102 0x9d41a3425f8992)) (q (w 0xca455c88d484eb 0x173411885788733 0x268c26087d50f9e 0xcdc3e88935066e) (w 0x19f42a98daa9a5b 0x2a9c31082130416 0xc043088a4312a2 0x1c846ad83109b4f))))) (q (q (q (q (w 0x27943b1875d0d7e 0xda41e84d5b8b5a 0x9a41304dab837e 0x2ba2130c37b12be) (w 0xd641884db18f8e 0x18ba1acc301041e 0x6561cd8341032a 0x1f5a1cdc3a11955)) (q (w 0x13c427b8c05189a 0xe441914db38afa 0x6bc29d432386ca 0xc8c3df8d330342) (w 0x1784451807b04fa 0x27b455d8573013a 0x285c07680630192 0x101c2538bed01a2))) (q (q (w 0x15f40aa83c50ee6 0x1f243eb848f1b66 0x356c3ec407b8b0a 0xc8e10784a707fe) (w 0x228e49a84151449 0x162c11889b31449 0x27e45fc49b3926a 0xe443e587c50ee2)) (q (w 0x1f64305897e93db 0xe444f686090afa 0x1ef445189b30f7e 0x2fc458287d89147) (w 0x12f425b80ef0a02 0x1f4a4bfc7bf0722 0x10544d9c7c90b0a 0x35dc188497f92fe)))) (q (q (q (w 0x2aca4f6c6b50eae 0x25144c2831f095a 0x27b43e949f98722 0xf143ec8b6313f2) (w 0x1efc4bf87cf05fe 0x2fe24bfc7bd0c12 0x1f143b887bd16c6 0x1efc1c883c50f96)) (q (w 0x2d9c1e5497f92fe 0x24ec4a48ab30c5a 0x1d143a88747130a 0x179c22249f98c16) (w 0xdec6a083d717e6 0x1dcc3e98c630f76 0x1f041c287471292 0xf1464389f90716))) (q (q (w 0x285e3e285630fb2 0x84c10584551aa1 0x1f4c4a4885d13d6 0x116c50b87b9125e) (w 0x1d1c35f89491616 0x1dc4304892d0ea2 0x1ef430587cb0f8a 0x11561e287d9190e)) (q (w 0x1f042708ab11119 0x16fc315838b0a02 0x17d424089851af6 0x217417786b50d7e) (w 0x169463185550f76 0x1f2c3e28771146e 0x123c643860b0ee6 0x1f243eb8c4d180a))))))) (q (q (q (q (q (q (w 0x1f4c03d83c50b0a 0x11544bf82310afa 0x285e45187d90f7a 0x169c2d580990de1) (w 0x180c25f40998aaa 0x12fe18c831101a2 0x272211c423094d 0x3243e082370cb6)) (q (w 0x108c06880ed12a2 0xbbc240825300c6 0x12fc102820f0f76 0x1d7435f87210132) (w 0x301450b84cf0ec6 0x1ec3e487d7189a 0x1dc40aa87d30b0a 0x1ef43b987cb0f8a))) (q (q (w 0x15f41e287d9190e 0x25fc45184550462 0x25246bb831880f7 0x18ac3b787690d7e) (w 0x123c3cd8a410a02 0x1dcc3e987d70b9e 0x1f6464387bd0c16 0x29842df80d1078a)) (q (w 0x15f403d87b91a7e 0x11544d988a308aa 0x5f41508252846f 0x1eec26f85e502fe) (w 0x1e6c1918a41133a 0x1f5c2e385cf180a 0x108c20384210fa6 0x129c2bb85731366)))) (q (q (q (w 0x8c403d87b9046e 0x228c3b984550afa 0xf1464387bd12fe 0x18241188db280f7) (w 0x138c311875d0e92 0x1f643058c8700f6 0x1ee4bf88a3078a 0x27e211bc3d70f75)) (q (w 0x17e2191c38b06ae 0x169c30f44238926 0x254c4b444558c1a 0x1dce13e8d2a8bcb) (w 0xa3e1a4828f069d 0x1e6e102820f13bd 0x168a451c37104b9 0x185c5e2497f8596))) (q (q (w 0x277e1cb8abe9367 0x2ad414e86030e45 0x1c7e38f8558853b 0x1c8e43e84c50f85) (w 0x182250bc3630f45 0x8744ea471f8e3e 0x2ad60798d569483 0x2afe41c83610fbd)) (q (w 0x1e2c3bf83670f65 0x2c164c7834a8f17 0x2b1620484071589 0x2a125b1cd8d0621) (w 0x140428b862f13e6 0x7cc3524a858a82 0x1004517862d017a 0xafc0108397138e))))) (q (q (q (q (w 0x7d405f82628d4b 0x28bc1a0862d0b36 0x1f52131c2bf0042 0x65c07b407b80f6) (w 0x34d22cdc321063a 0x127c24e8bcb16b2 0x12764df86f7193e 0x1f1a24fc1e107dd)) (q (w 0x2f161f783e703c2 0x1825f6c0ff0979 0x1b0625b86c10a36 0x30841bd81451a09) (w 0x1d1c06a889697f3 0x84c1058609042a 0x188c306892f0aaa 0x1cf2643c6270b5a))) (q (q (w 0x1bcc2a98c9f89a6 0x278c4f5862108b6 0x25243a286110602 0x34ae1ae8d058e8e) (w 0x34d6032858b04a9 0x5fc03981450ea5 0x2d941bd83d7030a 0x2d9658685ef07ae)) (q (w 0x364a697c0d31a5d 0x101c6134d41828a 0x314c60c4d5789fa 0x364e26986f69aef) (w 0x36ce480860b11fd 0x36d61bd82610301 0x36de476806116ad 0x2b2a6dcc4c511c5)))) (q (q (q (w 0x23fc06b860b06e6 0x2b2e27184f90fee 0x1bca6ddc4cb1175 0x18242d5854d193e) (w 0x1d1c4f586211616 0x1ad449989230eba 0x153630582ff127a 0xdcc3cb8b3b0fed)) (q (w 0x19043f44b3b91fe 0x1d1c3048909193f 0x2cee59d893d1246 0x35c40cd8199063d) (w 0x28dc49785ab198e 0x25144c2875d13d6 0x24f42a686b51266 0x182c17f88cf1142))) (q (q (w 0x13e45a588fc998f 0xdcc3cb87f703be 0x12a459d8901198e 0x149c41a88f511fe) (w 0x2d2e0398d549677 0x2d2c39f80e31841 0x21ac0ef84f907ae 0xd743cb88170fee)) (q (w 0x23fc1a8837106e6 0xd0452f86209aab 0x30dc11f831294bf 0x1b3449d86bf0312) (w 0xc1c3a28751128a 0x2946358cba9b7b 0xc7419f8189056e 0x1b2c369844b079a)))))) (q (q (q (q (q (w 0x31ae1c383071276 0x24740e3892f048d 0x29408b818b0a5a 0x116c22583cd056e) (w 0x18441ab86210c46 0xe1c183831d063e 0x7ec2ca8d0e822f 0xd0419f84d5057a)) (q (w 0xc7408b86d70d9a 0x188c22d8387060e 0xd5c63587630c42 0x56437941fb8c22) (w 0xf3426a85950a5a 0x1b3c36b8341067e 0x116c0fd86c3128a 0x31ac3b186230c42))) (q (q (w 0x18441ab8387060e 0x233c45087a9057b 0x2acc5b3862c9977 0x26441a4b678c16) (w 0x233c45087a90882 0x1afc47a89eb06da 0x116c1238b670ede 0x1ea449786230c42)) (q (w 0xdb430588cf1142 0x13c45624b67836a 0x22ec2478b330852 0x101425484c30836) (w 0x1ce42868591087e 0x140415d86610e26 0x1d5c4c28ab30c5a 0x1eac3d488fd16ce)))) (q (q (q (w 0x182c476857d119e 0xf240da81bd0366 0x18a41e280610a4e 0x23d45db8c5c8e27) (w 0x31142f0863a8e73 0x16cc2da8ac30a36 0x247462489868bc3 0x13ac0df836d11ea)) (q (w 0xe3404f82f50fee 0x1064428809d071e 0x363c25b81050206 0x233c45087ab0f52) (w 0x174428d84cf04fa 0x23fc47e8385188a 0x2d9e6848d7c9667 0xcdc07e8ce5178d))) (q (q (w 0x8a46988bc6988b 0xd941e84c49866e 0x18a46db4c5d837e 0x131425d88e29a13) (w 0xfa41d489f29a1f 0xbe447e4d3187de 0x23b432388fc9b1f 0x36fe17283e69b6f)) (q (w 0x182c43583a51201 0x185c4c64dc18c22 0x183c272861e931b 0x161469b88ba9b87) (w 0x16d42d98ac29a6f 0x325c66f888f0562 0x37161bd80e70f56 0x1e46b788cd196d))))) (q (q (q (q (w 0xdec3d5807300da 0x2d9c4714d6f902e 0x35bc6e284c10432 0x13a450c4b67902e) (w 0xbfc2d68a531b86 0x23d46ca89531b52 0x233c45087a916ce 0x2d5c65d886b106a)) (q (w 0x129c24384fe96cf 0x1c3c156869b0866 0x1634032809f04a6 0x149c46787a9123a) (w 0x22ec26487d505ae 0xd3a27fc817098e 0x1af4136866b02c6 0x3a407083130e7e))) (q (q (w 0x229a0b1c83501a2 0x1af439f866b1902 0xc4410c82170142 0x58c27f8205123a) (w 0xc6c40b85e11666 0x1f54275886b05fe 0x238c1c683850992 0x32ec3fb81bf0982)) (q (w 0x1ea4467883511fe 0x13fe52988f482c7 0x3174275809b02c6 0xbfc47f8b670fee) (w 0x26e480883517f6 0x58e1e285271a11 0xc841c780bd1699 0x194129821d063a)))) (q (q (q (w 0x3654105881705de 0x15f43ea88bb11ea 0x8410284c9098e 0x24f461b84c10c12) (w 0x1b6c4a289230e92 0x58c04d86d70db2 0x20d445087a905fe 0x238c66087d48137)) (q (w 0x26c42884c10992 0xf143cb88348137 0x3bc4d4409b8136 0xc041a141638642) (w 0x178603288ba8687 0x984134816b055d 0x131c45d466b92be 0x190c4bb8bc68d37))) (q (q (w 0xa84018821a914f 0x22ac63c809c8543 0x245c62083e50542 0x1942c6825913fe) (w 0x26c441833305f2 0x4b2150c69b0f56 0x131c45d8ab9064a 0x23741d3864f00be)) (q (w 0xccc3d582a10756 0xa865ab809b1106 0x16342fc8c151499 0x2c0a34dc4930122) (w 0x9841d083a301c6 0x220c3d5814517e6 0x1fdc1ae886b06a2 0x20d41b8881706e6)))))))) (q (q (q (q (q (q (q (w 0x257c27a8b4a9353 0x16d42d98d271586 0x1cfc3b9821900e6 0x1fdc40b83d71352) (w 0xd741b9837110d6 0x23fc41a87ab06a2 0x2b0a4d4c09b1106 0x2d2c2da85b309ea)) (q (w 0x34f40bf4b338ee6 0x1cfc0a280e3169b 0x2b0a599c3d71666 0x9842da85b3028e) (w 0xbe43d58b330cd6 0x27b43044b339106 0xe5c3514b678e8a 0x163419c879a982b))) (q (q (w 0x22ec3ea847f00ca 0x23d426384c909d6 0x190c48088ff05fe 0x214441a809b1106) (w 0x1fda640c9a90542 0x21ac64083771666 0x97440b8b67182a 0x23fc480860b1352)) (q (w 0x23d404d88830c86 0x20d4150885105fe 0x15f42f082589353 0xc443048205098e) (w 0x1d8c3ae86bf0e92 0xddc5e245e1906a 0x205c2f08aa710d6 0x13ac3ea8a530672)))) (q (q (q (w 0xbe447a87ab0992 0x26a417f809b1106 0x2cce1508851106a 0xdf46e089b5102d) (w 0x75c62185e107da 0x220c17c88f50672 0x20d44d482ff0136 0x2ccc3fb82a110a2)) (q (w 0x319a150c8ff16ae 0xce45e245e19192 0x20d41ae88fe936b 0x26d45ab4b338542) (w 0xd4417c8b3310d6 0x26c44189a90542 0xd74188409b8f56 0x2d2c68d42a18602))) (q (q (w 0x35f24d4c3d702fe 0x35f2599c0eb01c6 0x1f1a072c0df01ca 0xbc61f783e905e2) (w 0x1bc25abc16904c1 0xce412c4c6798a6 0xdec4d44c8180ca 0x75c19c8b269353)) (q (w 0x346e02f8bc69a13 0xd1a04dc09b11f9 0x12940974d6f873e 0x98e30b82629afb) (w 0x31026e2c6170d49 0x1940828adb1392 0x36de04d8db695b7 0x23b43d58c95101d))))) (q (q (q (q (w 0x21ac17f88510136 0xfb26e3c8350602 0x21ac1cf8dc71b1e 0x20d417f830110a2) (w 0x203c5634d8f9b6e 0x1eac1cf8c951212 0x2b1e6db809b11da 0x240424886171509)) (q (w 0x1eac1f68b5511ba 0x343a542c09b11da 0x26c476810b0a2e 0x2d563ea84c511c6) (w 0x1bb43848c7d0e7d 0x2a1440783a7045a 0x2b1c4358b5513e6 0x36dc04d88ed0f56))) (q (q (w 0x131447184cb1176 0x21421d3c57d0faa 0x22ec30483a71676 0x132c4c2874711c6) (w 0xe9e35a8923098a 0x26c4768d8f0626 0x26f2376c8350faa 0x1094213851713e6)) (q (w 0x14f447188bb0812 0x131426584a70a86 0x1f5404d88ed0f56 0x1fdc0ef84f91b6e) (w 0x23b437680d101ae 0x109e41a87d50136 0x2a5a376c1df17c1 0x1bb43fb80d7074e)))) (q (q (q (w 0x23b46db842705d6 0xe9e41a87d50136 0xfbc1f381e70f8d 0xbac1d3886b06ee) (w 0x26c47687ab084e 0x23b441a8d551b6e 0x261415f43a78136 0x27b40e0891d0d9a)) (q (w 0x23d45d284730796 0xc8c69d838b0c12 0x1f5446788a10f52 0x109e30888350602) (w 0x1904376c7e91b71 0x109c48087d5101f 0x20d404d88ed1aaa 0x23f41d3888311fe))) (q (q (w 0x203e4078900950b 0x18445428a3511e9 0x26c4768d550602 0x1fda51ac8ff106a) (w 0xc6425f80d709f2 0x20d43ea809b11da 0x46c0cb80f8897f 0x35c0dd893d079a)) (q (w 0x2fe439f4a859a5e 0x2a143fb8b3307ae 0xbbc12c804f00ba 0x83c32988170d06) (w 0x12fc10282130416 0x1c8445d8d2f098a 0x161449d86bf0cda 0x24b43b1875d0afa)))))) (q (q (q (q (q (w 0x22843d587a90c42 0x26c4768d550faa 0xe9c44188ff106a 0x1cfa25fca3510d6) (w 0xdec4d485471a82 0x1eac27c8b3307ae 0x1d1a542c09b11da 0x24dc30484e7112e)) (q (w 0xc6418182130aaa 0x169c2d58d2f0626 0x35c44804ac781ae 0x238c16e8b3f010a) (w 0x1b7c26288bb0d5e 0x24bc26582b909c6 0x1d741e683d10c46 0x1ad449989850db6))) (q (q (w 0x2a143fb81bb158e 0x16b42d3881705de 0x1ea425f85a50b56 0x35543ea88cf1142) (w 0x23fc41a809b11da 0x28d443583a71106 0x182c407408591fa 0x26c47687d5010a)) (q (w 0x21647a88fd11fe 0x1f521d3c33310a1 0x26c47686470dda 0x1abe16985dc897f) (w 0x191c3ea899d1b75 0xe9a376c09b11da 0x26c47688351596 0x12fc48080850faa)))) (q (q (q (w 0x203e1998084874f 0xdcc2628cc711e9 0x20d43ea80d70136 0x1fdc407885111fe) (w 0x24041d386ed03be 0x23f404d88ed097e 0x26a40ee8d8a874f 0x2141d3833b04fa)) (q (w 0xcf404d88ed09f2 0x28ac2c288ba897f 0x16b4480829d0c82 0x1eac3d48b45041e) (w 0x26c47688cf1142 0xe9c44183670faa 0x36ea376c8fd106a 0x109c48086411456))) (q (q (w 0x1f5404d88ed0f56 0x20d41d3888306ce 0x12fa213c6ed11fa 0x205c213886b1666) (w 0x2cba213c8f50dda 0x2504247858d0d36 0x1fa42658b551176 0x23f4042833b0f56)) (q (w 0x1314471809b11da 0x12fe3ea83a7084e 0x42451c898f0a75 0xec41348331069e) (w 0x1bb60f4809d045a 0x314c6a88b931511 0x35c1b38d2f0632 0x359c1e847e98376))))) (q (q (q (q (w 0x24cc35f86db1af6 0x1634376809f0fd2 0x205c45d8941091e 0x2d1443584cb16aa) (w 0x12fc3208901172a 0x6ec47a84c511c6 0x23f421387f701ae 0x22843d587a906ce)) (q (w 0x1f5404d88ed119e 0xe9c19d8883106a 0x32c2042c8ff010a 0x25b41ac42e385c6) (w 0xe9e0f18a448677 0x23b420c8d3711e9 0x2b82213c0850136 0x2cf42a084f111b2))) (q (q (w 0x18242be8427091e 0xe14466890113f2 0xf143cb88a10f56 0x2141d3883511fe) (w 0xd2a25fc09b11da 0x13c413489191472 0x150429c882d03a2 0x1eac655882c8ddb)) (q (w 0x1f56042809b11da 0x188c5618ccb1b65 0x1f5429e84e309e2 0x109c30487471292) (w 0x1eac25f86ed091e 0x23fc41a83c50f2e 0x21404d88ed11fa 0x24641378b04897f)))) (q (q (q (w 0x2c1c04e46ed9586 0x1eac376865b09be 0x240232dc09b11da 0x196c1c288cd13f2) (w 0x123c24a84270c12 0xf143cb88a10f56 0x23b447e883511fe 0xc52213c4bf0136)) (q (w 0x27448082d313f2 0x1e5c45087ab119a 0xe1441a88ff078a 0x24046d98a6a862b) (w 0x150c2788ac315ee 0x6bc447831503c6 0x1e5c47f87ab070a 0x26c47683c5106a))) (q (q (w 0x78c2a14315810a 0xc54376865b09e2 0x23b447e84bf084e 0xd2218ac0850136) (w 0xf2a213c6ed09be 0x24ec25fc3cd0e26 0x27e455986090ede 0x109c1c286331202)) (q (w 0x1e5c04288a10a02 0x23fc41a87f7078a 0x12fc0424427862a 0xf143cb89f90c12) (w 0x12fe41a88ff1142 0x164c27680990881 0x18b44978b0b146e 0x1b644c289231292))))))) (q (q (q (q (q (q (w 0x27e430484bf0dae 0x22843d489010c16 0x20d41e28797119e 0x23b4662809991fe) (w 0x196e1c2827d0136 0x1bb604d8cc511d9 0x5342788bb50139 0x28cc1a4882d1586)) (q (w 0x2641c888510d2a 0x196c37689010c96 0x23b43d58315084e 0x1fdc1e280850136) (w 0x3a42de409984fa 0x27402f8126829b 0xd2413480cd105a 0x1cfc07080fb068e))) (q (q (w 0x1eac27b8b39029a 0xc56042809b11da 0x23340f1848b16e9 0x23f42da8920884f) (w 0x240435789f90c12 0xe1427b865b084e 0x1eac04c8449062a 0x21404d88ed1142)) (q (w 0x20d447f83c50f2e 0x318c47a40998fee 0x23fc25f86d91292 0x78c5bc88fc862b) (w 0x109e04d88ed010a 0x138c41a84ff11fd 0x233442882ff084e 0xe1418a8901076a)))) (q (q (q (w 0x242218ac8350f56 0x83c2d6829d0e72 0x21404d88ed11ea 0x23fc41a83c50f2e) (w 0x1fdc04c8817062a 0x1904509841a884f 0x97449289011a6e 0xbfc47e88f5041e)) (q (w 0x26c476842710a2 0x20d43cb88ff010a 0x26440b8315078a 0x130c45d40998fee) (w 0x23b453b8bb711c6 0xc5647e80850136 0x321c10584ed126d 0x24f461b80db01aa))) (q (q (w 0x224a213c9eb125e 0x1c0437e86df0b56 0x34dc20d84a9099a 0x248c3a386090b0a) (w 0x1ea449789eb084e 0x26c47688cf1142 0xf143cb80850226 0x1332245c8ff106a)) (q (w 0x197c20d87050952 0x35410585851a6e 0x24f461b860901b6 0x1d8c3ae86bf0e92) (w 0x23b445087a90916 0x1e5c04281130136 0x122e47a8835078a 0x1fdc47e831510a2))))) (q (q (q (q (w 0x1fdc24588fc862b 0x196c53588fc8917 0x2404416809d0c16 0x21441da83b10766) (w 0xe0c18a83850916 0x23b43d587f70132 0xf143cb80850136 0x61204cc83511fe)) (q (w 0x308439f807309f2 0x7641bd80e507ae 0x26404d88ed010a 0x22ec56a841a81cb) (w 0x26c47685851a6e 0x39440b4315810a 0x1d1c35f89490d22 0x76418a86090ea2))) (q (q (w 0x23b447e88350132 0x23d447f80850136 0xc561078d5a81cb 0x26a41ff881711ea) (w 0x240427c80e7094e 0x23b404c81d901ca 0xf143cb80850136 0x2bba04cc83511fe)) (q (w 0x32ec4288a790836 0x23fc04c886b00ca 0x396042809b11da 0x290c10585530939) (w 0x1d1c2d388e30d7e 0x18244968cc10ea2 0x1ea465d858510a2 0xf143cb8085119e)))) (q (q (q (w 0x21ac30888350602 0x39445d88ff0132 0x355441a409991ea 0xe9a072c09b11da) (w 0xea466088dd0a4a 0xce41f687ab139a 0x2140f2864705f2 0x264441809b11da)) (q (w 0xe0c49e88508707 0x370431187630d7e 0x79419c82f907da 0x20d447f80e5010a) (w 0x26444188fd0c8e 0x26c47684f109c6 0x296444843a781a2 0xe146e080ef0c46))) (q (q (w 0xe0c1f6812910a2 0x13c41d3833905f2 0x39404281e509c6 0x23f4323883511fe) (w 0x264441809b11da 0x1a8c5b388f48707 0x21444358d8d1202 0x370446e87c71192)) (q (w 0xce417c83ed070a 0x20d447f80e50f56 0x191c1c18a63092a 0x23b404c888303ca) (w 0x21647e80850136 0xcb204cc9a10f5d 0x2d7c024804b066e 0x292c008800f000e)))))) (q (q (q (q (q (w 0x11c04c404b8f06 0x16143d3409b809a 0x265a04dc09b0f2a 0x109c3d340e58672) (w 0x252409381d90e76 0x1d443a380d10d7e 0x1e2c04d86091516 0x3c3bf82ff01ca)) (q (w 0xf400880070092 0x12c02387910f32 0x2643ca403d8f66 0x4401e8d730996) (w 0x2a2a01ec04d008e 0x12e1b9804785fe 0x1dec26084bd0f3d 0x1c024800f007a))) (q (q (w 0x2fd2003c04d0022 0xce4097400f81b2 0xf60c583cc8023 0xbfc4b3820f0271) (w 0x1361d286388093 0x106204cc9150109 0x158c2c7409b8ac6 0xe0e2b185dc81cb)) (q (w 0x2121d3c5630835 0x158c48444198b9a 0x122e2b185d88837 0x21224ec5710109) (w 0x15cc04244bf8aee 0x15c62ba808489ff 0x176a11cc5630471 0x158c38745738ac6)))) (q (q (q (w 0x15de2c380848aeb 0x2122c3c58b0109 0x8c404245898b12 0x162e2e380848463) (w 0x2122c7c5d30109 0x173c04245bd8bae 0x105620a80848b8f 0x21211ac2350109)) (q (w 0x15bc042422b8456 0x8be11780848adf 0x212119c2330109 0x2ab404245cd93ce) (w 0x174e52a80848b9f 0x2122ebcafb0109 0x2d2404245d9959a 0x177655d80848bb7))) (q (q (w 0x21232dcbc90109 0x2f4404246959626 0x1abe5eb80848d47 0x212338c6710109) (w 0x313c04246ed989a 0x1c164b980848e03 0x212387cb4f0109 0x1424042471392f2)) (q (w 0x15e62bc80848a13 0x21239cc9810109 0x286c042473f9562 0x1e0e64580848eff) (w 0x2123c5cbef0109 0x311c042447d88fa 0x1e565c780848f23 0x2123cbca910109))))) (q (q (q (q (w 0x2c3c04247999546 0x1e9e64980848f3f 0x2123d4c96b0109 0x31a404247ab923e) (w 0x1b8637080848f5f 0x2123d9c90b0109 0x298404247d59502 0x1fde69980848fd3)) (q (w 0x2123b2c7650109 0x2cb4042480f98ee 0x20b66378084902f 0x21241acdaf0109) (w 0x34d40424851949e 0x158e2b1869a810b 0x1a6e2e883ad0c79 0x4361fe810d0979))) (q (q (w 0x35c435c3731279 0x22862c485d29107 0x22ee2c684931871 0x2d7a467c9f307d5) (w 0x238e1fe8a8317c6 0x15fc388878b0219 0x44c30484cb16be 0x28dc0aa8d5e91db)) (q (w 0x238c253872901da 0x1c0c1f883fb0992 0x23d600384e30226 0x774176849115f1) (w 0x2a6c5c1878f1092 0x1c222844f08a2 0x248c3a388ec91fb 0x1cd45a2871911fa)))) (q (q (q (w 0x1c44086872901a2 0x2d7c471873b094e 0x138c27384cb1506 0x1c0c36a83f107f6) (w 0x1ce2476c0070226 0x15f4388872916ba 0x18242658b5f11c6 0x1d5c3ae89850e92)) (q (w 0xd9c08988ed0c46 0x27ac47a48ed8c1e 0x1c6447e89330eba 0x3440768735168a) (w 0x129c388810d0e52 0x132c5418b5f11c6 0x1b541f883fb09c6 0x23b41b381130e06))) (q (q (w 0x2d74387410d800e 0x18ac30485bf0afa 0x1d7428089850e92 0x182c58584b70eae) (w 0xff45af88e30e52 0x1c4408683670226 0x4363bb87430996 0x28fa1f8c0a9107d)) (q (w 0xa3404e46d58082 0x195c158891b04d2 0x1cc0a0816d0e96 0x1c1bd845f08d6) (w 0xcee20d833a91c7 0x35e2476c4c90fad 0x24f4449820d01aa 0x1d1c35f8949151e))))))))) (q (q (q (q (q (q (q (q (w 0x130c45e48f58ea2 0x21b41bb85b891fb 0x137456c48ff910a 0x5a446744dd88d6) (w 0x119c5b084a7131e 0x137c0d48ad908d6 0x22141d289b9162e 0x22141d2863b000e)) (q (w 0x6a600389f282d3 0xa4c5b6846b094d 0x167c1d282770b6e 0x23b213bc00b131e) (w 0x16e213bc27701d2 0x119c5b048cf84da 0x64446801508d6 0x2413b4901800e))) (q (q (w 0x167c1d288cf1202 0x27413485b884ef 0x233e00380eb058e 0x64480c3d70b71) (w 0x50456c846b119e 0xe9413b8bf3196e 0x27213bc59f11de 0x1c3e3409d800e)) (q (w 0x1e3e003878e8f8f 0x253a3e6c0070f99 0x1c42448cf800e 0x218e00388629093) (w 0x22ca447c007111d 0x1c46448b3800e 0x233600388cc9193 0x236246ac00711a9)))) (q (q (q (w 0x1c46e48d9800e 0x1116003844491bb 0x1142170c00705c1 0x1c4dd4451800e) (w 0x113e003844e9213 0x1d2a1fdc00707f5 0x1c446474b800e 0x242e0038940911b)) (q (w 0x1c1248ac00712bd 0x1c3894705800e 0x246e003899a8e27 0x272a48fc0071381) (w 0x1c4e84921800e 0x24e00380929283 0x1ea23c8c0070f21 0x1c5fe47a9800e))) (q (q (w 0x257e0038c40929f 0x4fa370c0070dc1 0x1c5ef413f800e 0x25ce0038b2892d7) (w 0x29ca4bcc0071879 0x1c5e24981800e 0x265e0038d46931f 0x2f3a1ccc0070731)) (q (w 0x1c562499b800e 0x9860038260933b 0x35024d0c0071b61 0x1c32749a9800e) (w 0x26ee0038db48c9f 0x1782335c0070cd5 0x1c4da45e1800e 0xbc600382f0936b))))) (q (q (q (q (w 0x2b6a4e0c00716ad 0x1c69849cb800e 0x273626388bc800f 0x191417e82770691) (w 0x21b41d288ff02d2 0x34444f4169910a 0x2bc435f805d0626 0x2db451b892d0ec6)) (q (w 0x16e417f83730526 0x182c2cf85a5106e 0x11ac0a642779206 0xc4c06b87d70b6e) (w 0xdcc51b87630d7e 0x53648185a505fe 0x1fe442982771209 0x10cc23085b684ef))) (q (q (w 0x24b42be84cb117a 0x169407480290fae 0x2414481860b0b3e 0x119c2db489f894e) (w 0x9a448a8b4a91ff 0xdcc1b887f91032 0xe7c26e8837113e 0x13762cf88ff1206)) (q (w 0x3ac2cf88ff094d 0x227c2358d9a913f 0x167c44284dd04ee 0x214c0a6890484ef) (w 0x325c2358ad8829b 0x1fe40758069058e 0x20dc3e3839f029a 0x1a613b8885068e)))) (q (q (q (w 0x1fe41b98a5d1ad5 0x34720a6c90501d6 0xb1c4d044dd88a6 0x1f5c0778052913f) (w 0x26841c284c91122 0x1d5c4a2883715d2 0x138c27c88ef0c3e 0x182c00484dd113e)) (q (w 0x240c41b814d120a 0x1a42d28d6f10a6 0x3472029c88504ee 0x24f2034c0191202) (w 0x20dc06b837314ba 0x169403481450ff2 0x167c6b7885308a6 0x2c7a034c9031aca))) (q (q (w 0x2c7a0a6c0cb019a 0x1d5c4a2889101de 0x39c40c8371146e 0x53400c8d1d07ae) (w 0x214c22985a5106e 0x35944d0859f1ade 0x1a43eb8ae9070a 0x3472034c903120a)) (q (w 0x536009826d07ae 0x2bc2065c0cb094d 0xdcc496857d193a 0x26ec14c87c70ff2) (w 0x64065834d0692 0x11ac2378467029a 0x20dc2dc85b7088e 0x240c30580690b4a)))))) (q (q (q (q (q (w 0x9de4428053120a 0xdcc496806315e1 0x1f1c1ec87f90172 0xd341a489bb0526) (w 0x11bc23084670196 0x20dc2dc85b708d6 0x2414481860b0b4a 0x532065c0690032)) (q (w 0x32c2dc85b7088e 0x21b4029806904ee 0x2b5a029c169110a 0x73c3a5406985ee) (w 0x33e2065c2f1131e 0xf5c335801901c6 0x9de1b98aa482d3 0x8fa149c22f0139))) (q (q (w 0x40404e403d807a 0x21214ccce3047f 0x1f52042c3370462 0x5040d443d9866e) (w 0x6a2233c3e50692 0xf7619c83dd065e 0x229a237c36f0f45 0x23741f644dd8756)) (q (w 0x1f5402f88dc8b6f 0x1e8e02f812c8b73 0x3bc1d688c912be 0x227e19c83851442) (w 0x1a562be857f0d29 0x1f42453c7c70691 0x25b450b48ff8996 0x26dc4cf49018afe)))) (q (q (q (w 0xd6c188496d9202 0x26c5f3498f8602 0x121c4b149a194f2 0x232428e809c92c7) (w 0x26de2c485708a3b 0x2fb24e8c4190c6d 0x73c43149e7882a 0x284e1ae893093e7)) (q (w 0x1d2c14881411375 0xf5c6a7429185c2 0x8645be4a1b8fe6 0x5ec58183450ef6) (w 0xde41eb806d1436 0x1f1c0ed83a30742 0x5bc2dd4a1b8fe6 0x28d620c86389457))) (q (q (w 0x1b0c491896711d5 0xbfc478881306e2 0x134422d86ee9473 0x18b461a8b0b146e) (w 0x1bbe1b8860b1566 0x182c3ae876b1b02 0x1f444ae8060947f 0x29241898205022a)) (q (w 0x20d44798a3f1266 0xdc444c88ef0b12 0x257610e82ff11e2 0x12251fc339155d) (w 0x2b42522c3710b5a 0x17562ea85d102de 0x27544ae8a4511d5 0x23c44098a39063e))))) (q (q (q (q (w 0x336c1e8495d85fe 0x21fc1c7838d048e 0x115c32186f50de6 0x183c479855f146a) (w 0x188412e8a530bfa 0x231c44c87a1186a 0x1d7436d86bb127e 0xbfc4b48a451266)) (q (w 0xdc41c285ad041e 0x257447788eb11e2 0x117c219425d9026 0xb142e1446588ca) (w 0x2ae446e87d492bb 0x205a51cc2310666 0x2d1409188f3082a 0x35c3f989c510fe))) (q (q (w 0x83c1ac831910ce 0x1e8447788eb0b5a 0x23c41b888c71132 0x2d144794a498fa2) (w 0x28e420a887f102e 0x1e842d6820f147a 0x23ac47888c71132 0x292435d893f0fa2)) (q (w 0x204c4778a25126a 0xa72524c25d109a 0xdc42d6820f0afe 0x204c47888eb1497) (w 0x8341038cd4949f 0x30d450980bf09aa 0x118c4f189510542 0x1d1c43386bf1292)))) (q (q (q (w 0xcdc3048a0b0ea2 0xdc446388990f42 0xcd44e5446391e2 0x10543cc88ee9397) (w 0x22dc2c284628f33 0x118e47581050f32 0x97442687951491 0x19420b4795949e)) (q (w 0x1e6619b88170f52 0x1e54080846311de 0x9744268813149e 0x1943c844639492) (w 0x41448787918b0e 0x15fc2a28d5c8f2b 0x1e54475881786e2 0x34418b479591e2))) (q (q (w 0x27f446e8867163e 0x205c3b187a70d7e 0xcd43ca88eb13ca 0x292423188f300c2) (w 0x23c41b8825d109a 0x17c12c425d9026 0x118e2c38738862f 0x25041f381e11191)) (q (w 0x23244b8809c8f2b 0xbe412b87af045e 0x22dc47780650c86 0x1e9e2be857f0b0a) (w 0x20d2409c1e115a5 0x15fc43d490f8456 0x27f6305892c9283 0x20c24a0c60b1281))))))) (q (q (q (q (q (q (w 0x161c49a425d84ba 0x132c3514a498226 0x174e52485d3098a 0x3bc48e80a31555) (w 0x24cc36d85cd07a2 0x289449a838f071a 0x174c4268d15127a 0x97413e88c70f42)) (q (w 0x23c41b681c30226 0x70e3f9883101ae 0x180435f8ac71259 0x15fc3048a8b0ea2) (w 0x23ac2e9c0d706da 0x70c3d08899118e 0x70e47887f31062 0x60c64b814303dd))) (q (q (w 0x167c6cc8ad11696 0x1cc07585470552 0x3614588414384ba 0x7be42688f106ce) (w 0x9741eb8a070ef5 0x1d44695829e8d47 0x29262bf878a940f 0x281c3048a25126a)) (q (w 0x231c44c886703de 0x20c4475815511e2 0x50a527c1130386 0x293c1bd86a31896) (w 0xf1412e88ef05de 0x1aba0a1c1c30226 0x182445b8a250afe 0x219c0f78a070996)))) (q (q (q (w 0x8643bd88310d46 0x5544758143042e 0x231c44c81130386 0x50e1e2825d11e2) (w 0x21341188d2d03f1 0x23bc30481170afe 0x251436d875d0e8e 0xa8435a89331246)) (q (w 0x1dec41888eb00c2 0x1e8410282170432 0xf1412e88c71132 0x23c443381430fa2) (w 0x36142bf87d48387 0x1d1c19f8609070a 0x333c35a89230d9a 0x7be47888670c22))) (q (q (w 0xc4c18880d518a5 0xdfc155825b03de 0x333c1e288990f42 0x1fcc12e82ef0386) (w 0x22644f586f11062 0x188422d85a5118e 0x333c49786110c46 0x7be43388f10fe6)) (q (w 0x23ac0f783011061 0x163460041ef90ce 0x1d44682829e86ff 0x8e2351c5850c12) (w 0x1a8c4754a4f85a2 0x554418837f116e 0x231c44c82ef03de 0x1f4466781c304ba))))) (q (q (q (q (w 0x23bc47888670286 0xbbc1bf88b683df 0x182447588ef0b0a 0x29560a187d104ba) (w 0xcdc4268a010579 0x22643d08a550c12 0x23c40e18867118e 0x36f20e1c1430fa2)) (q (w 0xcdc418884d1b0a 0x70c3a3894903de 0x333c46388990f42 0x219c30881430fa2) (w 0x3f450541c391e2 0x95c10e816283df 0x16144a288b700ca 0x30dc49286b50afa))) (q (q (w 0x1dec0f7884d05fe 0x97410282170432 0x1f4403083670386 0x58e47883c50286) (w 0x1dec67180731a4d 0xf5c67288cd17e6 0x1dea52cc25d06f6 0x8745f9824f00b2)) (q (w 0x3bc4488321070a 0x1fcc1eb837b14b2 0xbfc49e842701a2 0x97446388990f42) (w 0x18447883670386 0x25141e281430fa2 0x25243a886bf0e8a 0x29560b18a550e8e)))) (q (q (q (w 0x29ec52cc4c311bd 0x22dc52a884d076a 0xbbc0e1816306fe 0x50c3e8806104ba) (w 0x142e14163878a 0x15ac4f5838d017a 0x1c944a489d50642 0x1d1c010820b128a)) (q (w 0x18244928a8b0e8a 0xbfc1b3857f0a8a 0x109c05e867c800b 0x251435f89490642) (w 0x1d443a380210416 0x18244928a8b0e8a 0xd9c46388990f42 0x247252ac2ff11e2))) (q (q (w 0x68c1e881ed013e 0x1b6c5bb81b31336 0x9f446387a11266 0x50c3e883c504ba) (w 0xc840cb88f106ce 0x8744ea838d05fe 0x84213867c94bb 0x29861b38c370416)) (q (w 0x27c04e81a316ed 0x297461b802116f6 0xc840cb838d017a 0x8bc17f836713aa) (w 0x18a4475821d000a 0xf140a187d100c2 0x3443d0889911e2 0x9140d6809c832f)))))) (q (q (q (q (q (w 0x109c3f9899b05ea 0x65c36189231292 0xd9c12e88c701a2 0x213410e8005045e) (w 0x1843148163066e 0x23c41e281430fa2 0x161445b87a11132 0x33c452e419791d6)) (q (w 0x65c18986b5128a 0x1064117863f14aa 0x1e8410e8005121e 0x18431483671132) (w 0x213417f88f1078a 0x1f444758163066e 0x19445b40058286 0x65e2be858504a6))) (q (q (w 0x17a404e899b0ced 0x151c1298cdf1a4e 0x2fcc3bd805900e6 0x109c3f983d706f6) (w 0x1d1c06886bf1292 0x65c3048a8b0ea2 0x231c44c87a1000a 0xd9c12e82ef0386)) (q (w 0xcdc42682ff11e2 0x50c3e888eb02c6 0x24ec01e831e800b 0x2a2c3a28751128a) (w 0xf617f8609124a 0x1b0c4918949084d 0x87417a89d50fe6 0xf42c28197116e)))) (q (q (q (w 0x1e840028385119a 0xbbc0e188c71132 0xf14030836704ba 0x58c19b884d11e2) (w 0x160a187d111d6 0x8ec492857f1069 0xcdc4268005040a 0x23c41b388eb02c6)) (q (w 0xf140a187d100c2 0x5fa002c8ef1062 0x1d9a030cd910f9a 0x18440c2817b09c6) (w 0x1a920a1c30106ba 0x1d5c4a286cd130a 0x18444f18d9d08fe 0xa820b1c30106ba))) (q (q (w 0xb2c49982ab040a 0xd0404e85a50da2 0x5fc09881a714be 0x23cc426816309c6) (w 0x50c03688c911ba 0xdf413e88990f42 0xd74308838504ba 0x284a0a1c30111e2)) (q (w 0x1b343ae833f168e 0x254410b86b51266 0xc040a180d119ce 0x286c433861106ba) (w 0x289c2218831070a 0xdf40aa82eb11e2 0x65e12e800510fe 0xd042ca84d50de5))))) (q (q (q (q (w 0x231c44c8385067e 0x23c41ae861102aa 0x23ca0e1c45b0602 0x15342bf88ef121e) (w 0x21343048d4f11d6 0x231c44c83e50666 0x21fc1be815505d6 0x344478825d000a)) (q (w 0x64c26a813a85eb 0xcfc1a180bb0b4e 0x85c12d877b11d6 0xbd40b982b1055e) (w 0x169422d85470386 0x248c3ae87471426 0x3444a88d9d1266 0x55417588c71132))) (q (q (w 0x974002887f06fa 0xc04478835d0c22 0x58c616898c8277 0x34ac35f82a082e7) (w 0x1f542bf86090ea2 0x26140b9884d0666 0x23bc32188f316ce 0x22643d085ab0b4e)) (q (w 0x1443f827d118e 0x23c41ae815504ba 0x19e20c9c8eb0602 0x1cf46258ad1099e) (w 0x289426288ef0e02 0x24b449a857f0a9e 0x814475820b0cbe 0x34bc4a882a101b2)))) (q (q (q (w 0x284c3ab87630d7e 0xdf444c87a10326 0x1f4412e800510fe 0x23c41ae8611032e) (w 0xf7c0a141c38602 0xbac09d81c305eb 0x4ee12e800510fe 0x284c06882f50325)) (q (w 0x1b34499875712a2 0xbac478813b0da2 0x20c412e800510fe 0x254406881428277) (w 0xd7419f86d11266 0x96c16589151062 0xc1c478861105d6 0xdf409d891b109a))) (q (q (w 0xe14002887f04ba 0x2d9c2bf8c148287 0xc1c30889fd0327 0x4544a841c386ba) (w 0x1d8c4a286bf063e 0xaac2d28a130eae 0xc1c0cb87d105d6 0xdf409d891b109a)) (q (w 0xe14002887f04ba 0x96e47881431062 0x17cc47985bf1365 0x97403682a51192) (w 0x1dfc28d88f2854b 0x16cc51e81c315a2 0xa9415785a50b6a 0x132c45b88ef0b1a)))))))) (q (q (q (q (q (q (w 0x24fc4c288eb05d6 0x237c18f80ef0d76 0xa8435a8945151a 0x23c40a18831040a) (w 0x246c4268307070a 0x1443f837d0276 0x97412d81970fa2 0x169c4c281728287)) (q (w 0x23ac0e18b670b56 0x9f446388990f42 0x246c426830702aa 0x9741be883106ba) (w 0x23c4002887f0276 0x237c28d8ad082e7 0x312c15584b10b66 0x8ec39e856d0642))) (q (q (w 0xb542bf8545043a 0x23c418386110bb6 0x1a6c48d884d1242 0x23ac0b988f30ba2) (w 0x4ec0a183eb122a 0x1443f82eb06fa 0x70e392894504ba 0x2b442ea824b1895)) (q (w 0x9ac512825d0a36 0x1a6c49081970386 0xbac0a183eb122a 0x1443f825d06fa) (w 0x70e09d817311e6 0x16342f985a51425 0x70c3ab84cb116e 0x24540cb87d10ba2)))) (q (q (q (w 0x20c447882eb07d6 0x9741be813b0286 0x5cc479800510fe 0x16cc571413b91de) (w 0xdf433582610b6a 0x36646d2414384ba 0x353c2da85b315a2 0x2d320b9c25d07ae)) (q (w 0x151c3bd8197828a 0xbac0a18d4f02e6 0x9741eb887f06fa 0x1409d886711de) (w 0xc7c4a28b668277 0x21fc58f80ef11d6 0x4ec3f98373000a 0x35ea0a1c2ff11e2))) (q (q (w 0x1afc2be89350926 0x1f4406b893d1516 0x213417f88f106e6 0x5cc678814282e7) (w 0x1f1c4798649109a 0xbac1c283a5073e 0x1fcc12e800510fe 0x260c1a441438276)) (q (w 0x2a2c50081c38b9a 0x213417f8a25126a 0xf943e8833301ae 0xddc17581431612) (w 0xdcc002887f04ba 0x50e478813b0fe6 0xe7c3e3817311dd 0x2bfc1f588f3070a))))) (q (q (q (q (w 0x1fcc1758143136a 0x21fc12e83770276 0x13c6534143800a 0x3bc0cf868903d6) (w 0x15f450085cd082a 0x6cc5458935144a 0xdcc3e880d705fe 0x2134478813b0fe6)) (q (w 0xddc1cd404f8286 0x974002887f02e7 0x1443f804f12be 0x358c158404f8286) (w 0x27f43a885a50d7e 0xbac475857f0c12 0xdcc12e800510fe 0x8ee478813b0fe6))) (q (q (w 0x26e42b980cd1475 0x8ec4798643177e 0x78405587d101ae 0x28cc09d87f30122) (w 0xbac1cf83e70faa 0x21fc12e83770666 0x67c195423b800a 0x92c45981ea8497)) (q (w 0x13c1cf83330476 0x1443f813b0286 0x28044fe404f9062 0x20c20a1c8f10b4a) (w 0xaac479814306e6 0x1cfc10b826d05fa 0xbac4788377009e 0x1fcc12e800510fe)))) (q (q (q (w 0x24bc468404f8276 0x1d1c35f89490542 0x169c06d80d50ea2 0x24b454586090b56) (w 0x50e18083610c22 0x15fc2c28a39116d 0x231c44c87a10286 0x1fcc002887f11e2)) (q (w 0x23bc02788670276 0x64c0a141eb9062 0x50e18383610c22 0x22643d081eb109a) (w 0x23c40278867118e 0x20c4479813b0fe6 0x29c4129419391d6 0x7ae05680b3055a))) (q (q (w 0x1f4211dc6bf152d 0x14744b88ad112c6 0x17240f588c9013a 0xbac17185f30bf6) (w 0x21fc321804f04ba 0x2720f5c193000a 0x132c3e88971187e 0x7ac2c688b70c86)) (q (w 0x64c002887f1192 0x1be45a185f68497 0x275415686c7015a 0xe14127821d0aea) (w 0x13744bb805f109a 0x190c26587d10672 0x97417581930d2a 0x16242a2800510fe)))))) (w 0x7ac2c688b711d6 0xf5c8310496 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10182728842672787832839),(2,15033172033),(3,9445602263833815474336),(6,128657491853445),(7,11363649242107861999621),(8,869282699281596552),(10,128657491853459),(11,128657491853475),(12,131952268165252),(19,129659803073003585993244677),(30,2109563737375576623040527958712326),(31,837725059920863261),(34,1612345848116297735),(35,468407350286786580),(36,32644797613770723289374765),(37,4612154423028761206804),(38,1153061708312879291),(39,15033917536),(40,1459208065542299652),(41,1080994215313801274),(42,7231902881003271716997),(45,1044945627757355141),(48,8117414171977022914708),(51,900803498022609028),(52,7674714817362455044236),(55,66498484090639526938181777),(61,684616969194315800),(66,905324141422518374),(70,14942214005766452543494),(73,1153027620029792413),(74,7564007338469527552133),(76,8892159406476566265958),(77,13423403111),(78,11678236816),(84,869298094389772316),(88,77378373745326614822183049),(101,77378373745328265700417689),(114,131957033336935),(120,14020097521898660306997),(123,10256777031044749778962),(124,10256777044239291965458),(125,102815008759955),(131,824246153520513171),(134,729663412841750553),(135,963858841145106578),(136,963870386419851410),(139,63144820938417278664254574895078760454),(143,55617081703874596701413527),(145,59380540940324),(156,1391671665398423588),(157,15033671776),(159,8892235968220457369758),(161,21104029984373460365516191634693529606),(166,981888085410554019),(177,2576175532481312576006844515188742),(180,39881627066965892874516031786752123012),(183,9445818464106941358256),(185,106115422871725),(195,1720444883154198590),(196,792376530320781445275872280607),(199,435577382321772702863963788039392172638214),(201,17047486560),(202,945881095376892745279219318815),(203,56826413383381845586116755),(212,12953460894),(225,532374972425758680878779924582),(227,1947304454500553425822304321011718),(245,1085497267602096224),(247,9408681751889541537939),(252,828762947891437715),(253,6287856492972325566014228819009542),(254,105564190449728),(256,14020088505351476314141),(266,1393944955634238029669111417706056277599240196),(273,1324087980348203042),(274,1324114368627269666),(277,11208515686),(279,11745419366),(280,12282290278),(281,96218475946086),(282,100616522457190),(283,6899816456628497383448),(284,819750800901554279),(285,1950091077801451545),(287,824254399589310608),(290,752189108969980052),(291,517249968732870609721648218416342255255558),(302,15033794656),(303,105563317608512),(304,7121285480700766822554),(305,4259869748675034944385513616801067344997818374),(313,1058452027922145455),(314,1058450378654703779),(315,14020097521897922011165),(316,7084410011900531949695),(317,486445391383273517),(320,20771296997876383748600649995941707782),(326,4219248810406530747288944932692101),(327,855786745417277594),(328,8117436689976502100125),(329,91819825299558),(330,107598382906348209667743789),(332,55617339994316576826458245),(333,855786745148686477),(334,37782916828106973583417380),(335,1950094376739184676),(336,1387177408666705956),(350,309515840307734590580920344582),(351,945881095376892745279219318831),(355,66498041368780108037496965),(368,7121285482900595490973),(376,77378373745328265700417696),(388,14499438109751106387972),(394,38388006913683853471555629),(395,8560118009300698472593),(401,113945944534679554886213691),(407,7010591510957521100953),(413,8854901081671500996653),(426,102266124640317),(428,1387164214527172653),(447,8892235968219987607705),(449,1144045712696524903),(452,8707732492637753811089),(460,9408924955615335735462),(467,14362927207),(483,517249968874847473924858459855352206852102),(487,11806208975237772714001),(491,102815948365981),(492,104465886814310),(494,9482495749231985606809),(504,846776789799190556),(509,108312768168068),(510,109412279795844),(512,1396185707433091110),(514,12913153249393756520478),(518,112163609419908),(520,13208332681419566948390),(521,179226167279687),(522,118210990497894),(523,14362935495),(524,140203907735654),(525,16106987623),(527,7261984084060103718817456974274598),(529,77380144857964063338397841),(534,123615100264523036400721926),(544,269902968788186869195566759980),(545,7121298999746791448729),(546,112710814679172),(549,11806208974139200823344),(550,11806208973589176516653),(551,120407396073604),(552,129203489095812),(554,1711436585059000412),(561,14094280856743424508006),(562,1044956623343788168),(563,58337681405933413941379229),(564,13423386765),(566,4482927561080443612780695676723345),(567,11363649242107526488084),(569,11806488200064876847136),(573,128657692524572),(574,596753899171478966924388835381),(575,38388006873147058308923428),(576,8560280138887887896709),(581,1144046262788374631),(582,9408659227290441883673),(587,1080987069898653896),(588,1008921229187940496),(589,1080987069898653840),(590,130857454583910),(591,77378373745326615895941265),(592,1787978535861379090),(599,1022576860456646808565098930229),(604,999917328065290393),(607,127556637737062),(622,1148550409084133529),(639,130857454321766),(641,7748477227029057238599161948880990),(642,38387305919409498479984711),(644,1153061705292832870),(645,12913288357382577635358),(646,1648378493627318318),(656,1008928926708973726),(657,1144037465621479582),(658,1144036915530088606),(661,109964048474176),(675,8707709976289488380037),(676,1144019866924589109),(678,172884213632031956782758651341324480118804),(680,22972247214591635689095172),(685,107598382910851810972770309),(686,105563585749045),(689,77380624486803734560645223),(691,195720318050340),(695,131404995551334),(696,1071984267951915110),(697,1080995317913337959),(699,132506789159014),(700,1071974922304405606),(701,689132115975217175),(704,1144042962843959422),(707,15638012006),(708,16175145062),(709,132507192090726),(711,140203773485158),(717,767606847874486693312988381202),(720,14429634655),(731,77378373727311667630702736),(732,7121271975398905815142),(734,140203772993638),(736,14093884496543895527471),(737,1648386740300103726),(738,900820541996081253),(739,132507191599206),(742,118210990096486),(743,1148550411701502054),(745,20771276772415951060567933526737100806),(747,77380661380295731948421222),(748,140203303231590),(749,8781505959783715651686),(750,16174669926),(752,9445881501854723326096),(754,14056981989648994025517),(755,13758603397),(759,105564659490869),(771,1945622115810689074),(778,8892159406475895406728),(807,1144009973669503121),(808,247607956756579826726766428164),(809,14499438098204019703812),(810,14647012050793696116740),(811,507612242114560930430376452229),(812,14794586003383372529668),(813,8892402610752518905958),(814,14610172612439680614406),(815,15089733908562725355524),(816,15089787958356128956422),(817,19647258416743740181053460),(818,309517654655852345188011122724),(819,65893320078453872773988488),(820,14351918195407746891782),(822,3547417),(823,25234210844),(824,8560113499103262998630),(825,29017724957496356041375762),(826,14462598659850004201478),(827,7674638256168252833925),(828,1837518131762454546),(829,11437409201753074081823),(830,163418362088262686699541282820),(831,3252501),(832,3350805),(835,3350807),(837,3449113),(838,139651399745662),(839,10293688548984243838994),(840,14020912673430744506413),(841,3350811),(842,77077913394031764634935397),(843,3547421),(844,4237314471934450431324449309025285611068719110),(845,9445881516150320799919),(847,3252519),(849,170157966911220478956603065253517718888476),(851,3350827),(852,3481901),(853,3547437),(854,842273746370896019),(855,968384433085374566),(857,3350833),(859,828762947018973320),(860,1391681010508718133),(863,3547445),(864,986406529183252633),(866,3449143),(869,3547447),(870,3383611),(871,3416379),(873,3547451),(874,212945636025510547506212257796),(878,468410099401359392),(879,14499618272979467206722),(880,869295345275969638),(881,3252549),(884,3252551),(886,1085496718383169638),(887,63478344428853673239700496770534850605),(888,14610298737421724516418),(889,262472305979671133941301526556),(890,15053020595190753755202),(891,1878068121400131634),(893,3514711),(894,3252569),(895,3318111),(896,1085496717242605670),(897,89070240825423),(898,8892154886382385430630),(900,104465954168995),(903,1071984269093052518),(904,900808995714924616),(905,77380661380291881979986022),(907,3514721),(908,774708206148550700),(911,486445941139456068),(912,3449189),(913,117660630319168),(914,3383655),(915,3449191),(916,1144003375592931454),(918,1144008871808311349),(919,864791188107345973),(922,89070240825444),(923,8191340761511590469789),(924,115460976030831716743463014),(925,729668911339962396),(926,1860053722890649650),(927,102815948365926),(928,963859390498111574),(929,89070240825396),(932,3449209),(933,106114751766686),(934,2924648),(937,864780198695960640),(938,539803519245128170964003504172),(940,3121505),(941,729666712316706840),(943,13208332683068834390054),(946,1085496718383431782),(953,8707709974639146999872),(955,89070240825468),(959,999917328266346598),(961,1085496715363328102),(963,1724947384947802204),(965,118210990366822),(967,842273747243344016),(968,905329640255725670),(970,633902378027315074980767989913),(971,968384433957838950),(972,77077913294947074067079270),(973,70124486552012696202944549),(975,1153061708111528038),(977,828750302635278481),(979,631417127002714318335346778208),(980,8892159406475358306406),(981,9445818464107209531494),(983,77380661380291881979748454),(985,8560081978854344818790),(987,8892375593002575192173),(995,106115691405456),(998,846779545088639120),(1002,104465954168934),(1012,130857454297190),(1014,386269332112014665571836854288),(1015,1053962173263609884),(1019,104465886789734),(1028,128657491853412),(1031,8892154899027104694374),(1033,869295893421129873),(1035,4686036001307274682413),(1043,14765162565),(1046,1148550411701239910),(1057,65893984305373307922112576),(1060,842273747243344013),(1064,140203907276902),(1070,63144577091456966753701091441725644806),(1073,132504104607902),(1077,11363757329598631878676),(1082,828762947555868816),(1085,4612235514763310235693),(1089,11363757329598631878681),(1094,986391133604241540),(1095,132503030833310),(1096,1396149973036736534),(1097,980563363679057017564230549533),(1099,15385147558008749203476),(1101,14647012061241271173124),(1103,631407757753685665945309585428),(1104,132504440201318),(1105,4686036000204541804589),(1107,869298094726135952),(1109,72845197015620544632070284),(1111,109961364119576),(1113,104465886814352),(1117,1085478024404041873),(1122,77378373745326614822183056),(1124,140200686117008),(1126,140200551866512),(1127,122607426191521),(1130,140200551833744),(1132,12819243169),(1134,106115691372688),(1137,547231461933678811951114969221),(1142,16107372641),(1146,513166580694902718003281835758956858023942),(1150,16107765847),(1151,123155503644745),(1152,3800484178484217094164),(1156,8560194562796574277764),(1157,16174686366),(1158,14362542177),(1160,117661166739542),(1161,13422567476),(1162,106114550341789),(1163,1044941228704391304),(1164,65893984296366659362726035),(1166,23575861470594266571079686),(1167,7932969247590541803664),(1169,3416373),(1170,468407350286786596),(1171,128106594926636),(1172,1697925787183579228),(1173,3121256),(1174,563017030879215676),(1175,1711436583984922653),(1176,1711436585125773371),(1177,3449141),(1179,2150158270771006118228631549427716),(1180,1860069663393112114),(1181,3547457),(1182,1387141674270367764),(1183,3481957),(1184,4686036001307274739757),(1185,1697892797807820832),(1186,3383607),(1187,19647332235249081842401302),(1188,3416445),(1189,3121473),(1190,4686035998006323896349),(1191,7932928709694793654420),(1192,1387177408666705940),(1193,3121461),(1194,8892375579807764914321),(1195,314474552747727231760134938660),(1196,3375208),(1197,572014331240570918),(1198,1648386740300103743),(1199,106114550341785),(1200,8892235963821135560743),(1202,900799649261617176),(1203,11363649245956354228269),(1204,11363757354887399489581),(1205,8892235968219853389982),(1206,66494720562983088825933860),(1207,14362935448),(1208,9445818439365110784153),(1209,8560118007651565338782),(1210,139651399532641),(1211,1153027620230865041),(1212,9445881516147971702928),(1213,14362312801),(1214,999920078253711519),(1215,1071986469458403503),(1216,4888568327327072827818845402079356),(1217,100065961246871),(1218,3383679),(1219,37782916774043986845630496),(1220,1445689568937787414),(1221,529870376669163829950157144080),(1222,1720444882952609847),(1223,1387141124380196893),(1224,9445818464106941382849),(1225,1441240395807178812),(1226,9445818464107210014913),(1227,108312969625746),(1228,725163659357847616),(1229,95668317429913),(1230,128657491828933),(1231,56631627382820),(1232,118209782161511),(1233,25233776741),(1234,101715093749812),(1235,109963377836086),(1236,66497856896837970941870227),(1237,4685765761137155276832),(1238,11878793260),(1239,8892235962172002566280),(1240,15636955188),(1241,1720444884026351671),(1242,9445602263834016743577),(1243,1085498365368909926),(1245,66498041364285305107202188),(1246,8560118009301235204228),(1247,3416421),(1248,7121285480700766822549),(1249,828759099466383399),(1250,106115422937245),(1251,1396185707433091094),(1252,106115154436246),(1253,968384433756758169),(1254,16107765857),(1255,855785096552407190),(1256,1153061708514443366),(1257,465518653890705178656339263620),(1258,1396149973036736550),(1259,257522057164172485525500239908),(1260,1153061708312879287),(1261,1387138925356941332),(1262,468404601373360148),(1263,1860104852127309879),(1264,101167352012950),(1265,1711436584052023349),(1266,14020097521898190503981),(1267,968384431072108646),(1268,855786745148776602),(1269,1711436585059000380),(1270,1020100980378085062910801256498),(1271,122060220588179),(1272,2398355981898612973593),(1273,1085473624947957913),(1274,11543257149),(1275,8892375579808369000584),(1276,933445177628094913627862581308),(1277,842274297670320272),(1278,572025879401398332),(1279,1044936280432205960),(1281,3137917),(1282,119686534126683053747314694),(1283,62642404852657522002701816564122296348),(1284,842274297670394006),(1285,1148520721666203798),(1286,139652339056737),(1287,14093884498192760496190),(1288,7221003337553885376090680167538786),(1289,1711436585125765173),(1290,13154549853),(1291,11363649248705133256724),(1292,34714232175998011382568290275386300969195655241734),(1294,14362312729),(1295,846779546565075101),(1296,2287666511357753344020),(1297,1711436584052031539),(1298,15034138776),(1300,9445881516150992011439),(1301,633898146676464143011992174764),(1302,13422788705),(1303,94905362591999278646181930),(1304,855786744947318931),(1305,1058450378654703789),(1306,1153061708514181222),(1307,1711437685778645052),(1308,1085478024068391014),(1310,1603340847884836900),(1311,8560194579841018019993),(1312,1396207697866973237),(1313,1387144423317872676),(1314,4612149944718035689517),(1315,14020363260116339490876),(1316,968384433085030501),(1317,563006585048571949),(1318,9445818463005349118097),(1319,1076460377708183655),(1320,1053962173263970376),(1321,4612140932570844381229),(1323,120959769190533),(1324,123159664394313),(1325,3137845),(1327,309521886043619291002078380058),(1328,34714098371527484569408704389298336398500687921158),(1330,11806488200064943972400),(1331,1711436585126092860),(1332,93394131737694472273100836),(1334,170427993702407),(1335,968375087236694169),(1338,1612349146718330947),(1339,118210252169369),(1340,118210990366873),(1342,11806208975238779346969),(1343,837769594772398143),(1347,1612349146651205702),(1349,468407350152544276),(1351,11363757329598632009764),(1353,7121294495598011400220),(1354,1711436585125814331),(1355,1387141124380139545),(1356,1396146124611698710),(1357,1387144423317872660),(1358,77380144853462115059105968),(1359,828746454143238277),(1360,139652339056665),(1362,14020097521897922068509),(1363,1711436584387567645),(1364,109961968525449),(1369,1720444885033271358),(1370,26296424243129542303260697),(1371,8560194574893215694993),(1374,7564011834922329342092),(1375,85766001090612),(1376,1144003374653358099),(1379,419248647445063060559848084315150544478214),(1380,14899929111),(1383,131949784834093),(1384,1053965472738410592),(1385,828750302635262097),(1388,131957100593356),(1390,8744738593318530015318),(1391,1603411766384828452),(1392,633898146455031147735736197296),(1394,905324690909896854),(1395,121510733471942),(1397,9445818464105129156753),(1398,104465954169007),(1400,16107765865),(1401,1396220897979195442),(1402,9445602263833278415001),(1406,1396170314471628838),(1408,206715501715493),(1412,7121298999746791473305),(1413,1711437685778513980),(1414,105565599014965),(1416,2398355985748178935833),(1418,828759097587081255),(1420,9445818464105330507885),(1421,14765555733),(1422,837755300986986549),(1423,869278850789572753),(1424,7121298999747462693024),(1425,1153061708514549950),(1426,1058450378587480221),(1427,905324690909896852),(1429,837755296960454709),(1432,1387199404939075637),(1434,828750302635278469),(1435,716157013416116371),(1436,855787295844180131),(1440,881506399244266231986502672420),(1442,21104029984373460365543212132409221126),(1445,8117414164280642871429),(1448,117658213384217),(1449,1153061707037991102),(1452,2150185509078721673959301611405318),(1453,70729687574825176061419653),(1457,11364032118995359801380),(1458,544751651628574076001489231925),(1459,124524045456307010006327346),(1460,7047484989758218879109),(1461,8043748790673033355410),(1463,7121285486199130292377),(1464,999920078253678749),(1465,102816619536547),(1467,93697912953314442981335090),(1471,117659959255191),(1472,7646782886665987351421507783270406),(1474,1053962173263740972),(1475,1819515279467397166),(1476,2875675),(1477,1053962173263904832),(1478,128657491853364),(1480,1053962173263822902),(1481,119688341966159519812812806),(1482,4685765761137155244052),(1483,1391648023146627120),(1484,120960976674843),(1485,14093884496543291547707),(1486,227057338966066),(1487,25636626511),(1488,115463853326514027334213663),(1489,14462679751585358856222),(1491,1860088912900251715),(1492,828750302635237509),(1493,94905178138070439944429594),(1494,13208945208903181590626),(1495,1720497661725851710),(1496,905319193217540233),(1497,128657491853436),(1500,119686534126683053747281926),(1501,1396149973305188374),(1502,28683330126454147512456834814838543505086860197911),(1504,141295700705376),(1505,628911625031406149845175746576),(1507,140200014717072),(1509,262469585527588075253608267780),(1510,1153061708514549982),(1513,1720506457818873950),(1514,15237560105068705497138),(1516,234973840395912376422046390803157348393671558875545618),(1517,842273746169569427),(1518,14093884496544365551703),(1520,77378373727307819138678941),(1522,1058448727910678691),(1523,118210789040281),(1524,58493130969887786238063657035741003806),(1525,115463853326514027334344751),(1528,11437553318590417379350),(1529,855787295844049043),(1531,72846488485888830138253452),(1533,11806353092076122857503),(1535,15237762763203378167878),(1537,4612127416274806808596),(1538,1053962173263577112),(1539,106389051217826614904102941),(1540,11806479192865823391789),(1541,15385471825980966084706),(1542,38388006945207401595723808),(1543,1153061708313092311),(1544,21103644591356310488466182758950109190),(1545,7416482938120404344968),(1547,6789226072975619637384),(1548,8052879221495280078494403244793862),(1549,3137640),(1550,3568263527607189239452275158109090302256349190),(1551,8032775075259351722838073734086716),(1553,1711436584387829820),(1554,869295893689606294),(1555,120959433679001),(1556,15385071003414905503812),(1557,65969186582489334403057685925934080006),(1559,15906594988),(1560,767592948843667946359604264982),(1561,11363464594523139924003),(1562,1711436585058664493),(1563,1387141674270367780),(1565,9445818464105330712752),(1567,140203907358895),(1569,9445602263833278390425),(1570,9408663722645611774099),(1572,9408663733091710558361),(1576,91882088771732427979923472),(1577,119989614136321549866778630),(1578,881506402527786677106802860068),(1579,881506399096678750456002289700),(1580,2150158270771006041674036698923024),(1581,419244659132234346855631746457575073382406),(1582,11806353092075653038109),(1583,982944340424173133789904551940),(1584,13208337187768711389231),(1585,14020097521898190544941),(1586,3539048),(1587,17614319690372888063741562890643193862),(1589,8782585446581245311371742926004230),(1590,828749752879448200),(1592,77380144830929271703249072),(1593,11543224379),(1594,8560118009301302313093),(1596,824246703410585736),(1597,1044936280230731909),(1599,140200082071727),(1600,8560194579841018003609),(1601,1153061708312830135),(1602,1720444885033402462),(1604,66497819940298878983766068),(1606,8032775075259351700320075597234236),(1607,66498963701488990584733843),(1608,1878069771338743868),(1610,102816686727343),(1611,8080520683829603762316),(1612,89070979162164),(1613,869297544769233062),(1614,8560194579841554874513),(1615,140203907621079),(1616,869298640253190172),(1617,64684320570944889342279825),(1618,1603340847951945795),(1620,1058449279075852442),(1622,628940037776913478527738871934),(1623,1085497816955330684),(1625,14020088501504527933500),(1626,1144014367621652543),(1627,986392784616775837),(1628,56826413396900891879309452),(1630,52178487109482210287297264083838361646),(1631,2580791),(1633,8670825501939333456026),(1636,7895936133009253769302),(1638,9445818439365111021728),(1639,12482781245),(1640,11437553318590417379366),(1641,11437229051169768382483),(1643,8892199942722308997280),(1644,102258474131485),(1646,7379400247656378327068),(1647,56826413320329801267052684),(1648,1720444882952659003),(1649,6789185531782209126533),(1650,6789108968389319229585),(1652,163424407381511107640194809860),(1653,6899911046515062464662),(1654,435577381976939552254095751695084300730374),(1655,6789226074625692434568),(1657,594282552417094778594260131986),(1658,6789181033131055235208),(1659,1765480330611736622),(1660,72543666586538431497871508),(1661,9371810785588483047585),(1662,7416370330537265627269),(1663,32945885226412326380421124),(1664,968375087236587668),(1665,8043699253277296402579),(1667,16107880545),(1668,905329638510895252),(1669,11437481259347111985199),(1670,8560194582589058646149),(1672,7895936130809961939030),(1673,864780199165861952),(1675,117660629868608),(1676,8633995063634928296069),(1677,140200014717065),(1679,11806479210458210877469),(1680,227057674510386),(1681,11363464595622852796441),(1682,124829523547186384442155061),(1683,6936818041063988297868),(1684,4362575901),(1685,62642404852657522002701813265184628764),(1687,1387141674135920659),(1692,13422633063),(1694,995398333597196435),(1695,729669461498568728),(1697,1080952981279645842),(1698,419238843394637221287680329752819869466628),(1700,60453559790625153881505924),(1701,120959702040717),(1702,1080952981548081284),(1705,123315045777652445849600045),(1707,112713432015001),(1708,4685765761137155219481),(1712,63140905975317195086855746815768502300),(1716,851283137400242204),(1718,851283138406875164),(1719,869298094726373546),(1720,519972560624343503476501620839113801875486),(1722,905332933354242100),(1723,65969186582499912540895320075426480134),(1725,8762597706001829352324231034552380),(1726,8154348190872022229128),(1727,70729687561298432180314140),(1729,14020088496555383291949),(1731,117660629598233),(1732,1148520721666203814),(1734,102266795630643),(1737,15385134050510616879154),(1738,11363649245956488470573),(1739,8032775075258761386484872887418940),(1742,563000534916046868),(1743,4612122903329330618397),(1744,4868241347650213009140000257802373),(1745,905318643394576517),(1747,37729248574440299677323383114466944186193438507014),(1748,11806479192865353621549),(1749,11806353092075317469213),(1750,16107880473),(1759,9445602264933595545775),(1761,1711436585126076507),(1762,34896853230242714295130581202346624021084325978118)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2292856 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x190c5128c3f0bc1 0x1a6c28d8a588497 0xdfc4b888b7013a 0xbac464824b0672) (w 0x2b44002887f0c86 0x9740f585b30b6a 0x17a405c425b8326 0x78402f82a704b2)) (q (w 0x23fc32182eb0f2a 0x21fc12e896b116e 0x2440f58193000a 0x2eb20f5c25b011e) (w 0x17e4129857f0a8a 0x163403184930f5e 0x132c35a88b70e4a 0xce441887d1152e))) (q (q (w 0x974175825b03d6 0x13c433813b0fe6 0x64c002887f0c86 0x2b7c3d7413b91d6) (w 0x22dc12581eb949a 0x190c17587d10996 0x23ac0c9800510fe 0x20c415086bb127e)) (q (w 0x219c09d820504ba 0x1822125c8f1009e 0x1d1c12583390f4e 0x81441882a11246) (w 0x1443f88eb0276 0x23c40c9804f10ce 0x16e404c400591de 0x8b408f89c8809f)))) (q (q (q (w 0xb7c04e411f92be 0x1d2c65c413b85da 0x64e1bb81cb122a 0x92e1bb82e10551) (w 0x32a12dc3570895 0x2a943ed40cb86ee 0x13243dc425d8992 0xa96633844084d7)) (q (w 0xaae23a84790ad1 0x6c2170c2f9147d 0x6c60a0851f0206 0x2562171c36f12cd) (w 0x15fc15582ed8e4a 0x151446542f59196 0x131c45842f585ea 0x18242c288ca85fb))) (q (q (w 0xd0e5cf876b0e92 0x236c64f84170b9d 0xbd446985890686 0xd0e2638005083a) (w 0x1c0a1cdc415097d 0x109e00b8015001a 0x120efc1df0009 0x191c00244798c8a)) (q (w 0x7760ee80048927 0x120ecc1d90009 0x190400244f989f2 0x121624280048a3b) (w 0x1227dc4fb0009 0x122400244f789ee 0x145628a80048913 0x12288c5110009))))) (q (q (q (q (w 0x146400245138a26 0x14ce29980048a33 0x1228bc5170009 0x123c00245318a62) (w 0x12462488004891f 0x1224ac4950009 0x14d400245378a6e 0x7960f280048a6b)) (q (w 0x12278c4f10009 0x143c00244f389e6 0x74e0e980048a1f 0x120e8c1d10009) (w 0x79c00241cd839a 0x78e0f1800483cf 0x122a1c5430009 0x14f400245398a72))) (q (q (w 0x14fe29f80048a7b 0x1229dc53b0009 0x149c29040058a82 0x148e29385228a43) (w 0x126a24bc527092d 0x149c24c449b8a4e 0x7b629381ec8933 0x19222a0c5270c99)) (q (w 0x24432745278a4e 0x16e6321869a8aeb 0x1a2e7c3631b29 0x78403440078666) (w 0x175619c881280d3 0x13a170c58d05c1 0xce408f404f8672 0x19060218ce8823f)))) (q (q (q (w 0x6520c6c18d1741 0x185c15f41958c2e 0xc561b88314857f 0x297a322c60b10f5) (w 0xe5c65e46478c22 0xa061ab82808c93 0x17e2326c1e50a85 0x274431864f8b8e)) (q (w 0x1a2628a86368cd7 0x10c4217845d0019 0x1a96115839a8d37 0x17ea363c5150971) (w 0x14545e646f9891e 0x14f405b85388ecf 0x1e5620a84b68ef7 0x1e8624484f70a71))) (q (q (w 0x2e7a3d3c3431161 0x169446d860b0f0e 0x162c46c85f10c7a 0x138c278842715c2) (w 0x15dc2478539000a 0x235c46987a10f4e 0x18f446c8c3a8f0f 0x1427884270b92)) (q (w 0x234c3d0848f0a72 0x1c9c3b58b9f11b6 0x232c2bf85450556 0x12dc4c542ab8f0e) (w 0xaac45884c30136 0x10d40458089010e 0xaae3c3843d0876 0x4a2213cc1b173d)))))) (q (q (q (q (q (w 0x2674214472783ca 0x123c28784150e02 0x27945018b9e8f0f 0x235c485851911b6) (w 0xbe417785ef101a 0x13144da87ca8f4f 0x3c4430835110f2 0x1da44a48a130c42)) (q (w 0x236c2d2860b173e 0x230c3d385d70bf6 0x234c24785770f0e 0x20ac1a182f51162) (w 0xaae46b88cb0556 0x230c06780ef0965 0x1c0c4ce839b029e 0x1cfc3c184a70902))) (q (q (w 0x211c43080d10462 0xbfc180831905de 0x27b42aa880d0c0a 0x2c2c27188cb18c6) (w 0xbd41b380f11162 0x11dc23a882b0686 0x1dbc35f898511ae 0x1db437d87691292)) (q (w 0x192c213857d173e 0xd0e43c82ab0c52 0xd0c46d851d11a5 0x124c46943438556) (w 0x2ec2155c2ab0686 0x1734168842f0206 0x15dc1cd870f082a 0x109e26482aa8687)))) (q (q (q (w 0x13044c582f50685 0x10d40458089010e 0x1f2c155843d0876 0xaac46982fd084e) (w 0x279c115870285fb 0x10242c682f50736 0x1324458898b0f96 0x22404384c70982)) (q (w 0x10f421d84350116 0x21e46982fd0556 0x22624881e70009 0x962045c1d30139) (w 0xaae17b8c9d12ca 0x1d2a17ac515096d 0xbf61f483ef0752 0x150a1a1c06d0f8d))) (q (q (w 0x21c44944278912 0x8560438214886b 0x1bc221dc0870cb9 0x21c334443d810e) (w 0x236043808c88eb 0x198223bc0870ce9 0x21c37a45fb810e 0x192e04386de8c0b)) (q (w 0x110232ec0870de5 0x21c5c94441810e 0x19a60438bd88cc3 0x2ef233ac0871795) (w 0x21c1e346df810e 0x1bc60438c1c878f 0x2172379c087183d 0x21c5ac46f5810e))))) (q (q (q (q (w 0x1db60438c8c8e07 0x71a34cc0870d31 0x21c50241c7810e 0x1ebe0438b808f4f) (w 0x28623e5c08719d9 0x21c48e47d1810e 0x91e04382468fe7 0x63a406c08718b5)) (q (w 0x21c5dc418f810e 0x20ae0438c109027 0x3162418c0871ac1 0x21c49b4835810e) (w 0x21360438d52908f 0xa0242ec0871689 0x21c6954281810e 0x45e043811690c3))) (q (q (w 0x7ea433c08711e9 0x21c63541fb810e 0x1536043854c90f3 0x174a43dc087158d) (w 0x21c50345d3810e 0x1a8e04386a290ff 0xf2449c08714c1 0x21c0a1403d810e)) (q (w 0xaf604382bc8287 0x365a152c0870549 0x195421d4087810e 0x144371843c9133) (w 0x1e1a45bc4e91163 0x1e1e20a84b70aee 0x230e34688e9120a 0x124c0f381d30cd5)))) (q (q (q (w 0x1860a380608cd7 0x231e22d85930881 0xc1439e80c30625 0x1f1a465cc530aa6) (w 0xddc17883e703ce 0xdcc275847e85e3 0x1d74533855e88ff 0x30dc35d8933127e)) (q (w 0x234e48585f891a3 0x1be246bc5150c75 0x24ac55346f98b1a 0xf34052828091b7) (w 0xe1c3a8893b04b6 0xfaa12dc3070c12 0x12140c37903be 0x123c21848df892a))) (q (q (w 0x23be2d6812291d7 0x2a3a478c58d0be5 0xe4458848f3841e 0x74c0f3809c91eb) (w 0x243e44785f691ff 0x96a48dc36d14f9 0x56432e425b86ae 0x116c26a85950a5a)) (q (w 0x188c19f8341079a 0x25143b186cf0dae 0xe1c0fd88790d86 0x566183861106ae) (w 0x11021b0c361125d 0x18242ca845b0afe 0x1d2419f83610c46 0x1b6436d86cd1292))))))) (q (q (q (q (q (q (w 0xe1c18386110dae 0xef428c863a86c3 0x16561d781a88a5b 0x1a8426c86ff0809) (w 0xc1c30b86490682 0x23740f3800689b3 0x1a861af89308c93 0x1bfe2c682f915c1)) (q (w 0x28a243cc92b0c4d 0xbec2b1491d8b1a 0x16e404580048ac7 0x22e24785150112) (w 0x74e0e985170009 0x274218bc3170139 0x1f1c1a349218a22 0x24c60ee809c9257))) (q (q (w 0x195249ac3870079 0xad40fa88130042 0xf345218a9b1a5e 0x24ec35f833f0796) (w 0xc043a287510d9a 0xd8c62b41f586a6 0x13143ed4937841e 0x8c18c496380ca)) (q (w 0x41c04e4025804a 0x37e07e80df19ca 0x1bb2083c64b19ed 0x27da4b2c5890462) (w 0x15d404e498b845e 0x123c21949b5825e 0x50445349b98b1a 0x1bfa17bc1a905ee)))) (q (q (q (w 0x247a4f6c48f09e2 0x160248fc8dd15da 0x26ec4fbc4f509fa 0x1602502c8891403) (w 0x5140a387290cae 0x1d2c1bb8a05068a 0x1b41d089150746 0xe8e1eb88890f8e)) (q (w 0x23a41ff89630865 0x13ac3c3855f091e 0x1d7431086270bfa 0x241435d8933127e) (w 0x1614460857d0246 0x1c124b1c373053a 0x215c3ed8a0780ca 0xc6417f80d101ae))) (q (q (w 0x161446089630622 0xdcc482829d0246 0x1ea403288c092c7 0xcdc07d857f0b0a) (w 0x215c3a487db0c12 0x21c417f875d01ae 0xa8418886f50632 0xdcc48288ad0f6a)) (q (w 0x262e4c589b49433 0xe1413485c70bb5 0x6cc2ba83cd013a 0x177404e49b585de) (w 0xe3c5e1809f1437 0x3bc19088910582 0xce444489b5024e 0x18242be80fb1316))))) (q (q (q (q (w 0x203c42b82ff01c2 0x124c444432185de 0x21c455382bd0df2 0x19440788570642) (w 0x24bc17788ad0f6a 0x1314461432186e6 0xc843ed825d1187 0x18242bf85851182)) (q (w 0x251436d875d0e8e 0x286435a89331246 0x169c2d28373120a 0x258c2d6881d0b56) (w 0xe6c55087da84bb 0x8ae11587b300ca 0x10bc260841511d1 0xc8602e84091372))) (q (q (w 0x23ea115c2ef0455 0x1ed449e80d51126 0x25243a886bf115a 0x224e1b286090e8e) (w 0x96410286f511f5 0x1944498857066e 0x163445687b50226 0x1d4435f881d05de)) (q (w 0x224e30487471292 0x180447d887b1259 0x224c3ed80d70626 0x1ed430487510d7e) (w 0x2a82449c365115a 0x23ec2bf84c90f0e 0x16c07d83fa9317 0x29342b7809d085e)))) (q (q (q (w 0x26d611780650be6 0x123c218856f0be9 0x26d603289b50a82 0xf04090829b1155) (w 0x38407d80cf013a 0x28321e0c729111a 0xf0420489b90f2e 0x8bc4da85b50b02)) (q (w 0x1e0c39f837f04a6 0xf06032867105de 0x22ae10785ad12c5 0x215c15e83c110e1) (w 0x15fc3ed80650ce2 0x1ed4449858d1316 0xf14483827d115a 0x35438143c1840a))) (q (q (w 0x183c4df8a8b0ab2 0x1d1c30085fd0c1a 0xdcc2c28609125a 0x23041e089049127) (w 0x1ed44b1820b1126 0x35454543c1920e 0x252449782a5060a 0x224e2aa86090e8e)) (q (w 0x262e2d585a706e6 0x1d1c35f89490de9 0x8ac39449b58ea2 0x15fc12e88c10642) (w 0x26d4304857d0b0a 0xf04482898b0457 0x22b43da88ab103a 0x1ed4115425d920e)))))) (q (q (q (q (q (w 0x2414455881d115a 0x1ed42d385ab1126 0x8ae4558373115a 0x35422b87030aa1) (w 0x252454585590c4e 0x17f4306860f137e 0x182449687470c02 0x1324461432186e6)) (q (w 0x15fc4608c810fb6 0xbac190857d0b0a 0x258c102820b0426 0x1ed4455881d0456) (w 0x8ac12e88888457 0x12540ee85428457 0x123c0ec854284bb 0x1c0e107829c8783))) (q (q (w 0xac40398bf30e51 0x238c394489387ae 0x51c2c083d7028a 0xd2c14b8a009157) (w 0xf141d188ab06ee 0x1f1c1758892852f 0xa5e1bb82970712 0x22ac1e281791409)) (q (w 0x1cdc1a1817a8713 0x11ac2c084db0712 0xddc4558261052e 0x64c10c8728852f) (w 0x32b4130816b028a 0x2720c9c29707ae 0xac413484610172 0x1ca401a86570052)))) (q (q (q (w 0x1e40c081450282 0x1b4453426187ae 0x16040a389bb0687 0xa440c989c104c2) (w 0x92a0c9c377052e 0x340c39480730432 0x64c224845304de 0x2cc4127419387ae)) (q (w 0x2754077821d163e 0x1d444a286bf1122 0xce402f86090e8a 0x21c40c987fc8497) (w 0x64e1ae83730e5a 0x98619982311935 0x315a148c4931329 0x16b43814297937e))) (q (q (w 0xe8e24986488713 0xbe41d1849307cd 0x159401e43a38666 0xe44668862d13f2) (w 0x1d144c289450c16 0x124c0f283ec8c93 0x1c0e4ff8a4e8caf 0x1cb60bf802f0301)) (q (w 0x34fa39bc2e512bd 0x8de3e087b9046e 0x240c449c33919ad 0x162411782509157) (w 0x27e2174c2e90672 0x165c37b48c38722 0xa0c13145978c26 0xa844a88a13145e))))) (q (q (q (q (w 0x1f9c3f18b1d072e 0x1fd2141c2ff0eea 0x19bc3a886bf11e6 0x258e2ea87c691c7) (w 0x1f74175837707ca 0xbfc18980d111c6 0x1afc3a389490506 0x1d1436689850ea2)) (q (w 0x238e19c81e50cde 0x2754125805f1629 0xbac58483850f8e 0x238c1a883710fba) (w 0xa0c4a281e50672 0x1d4435f87471292 0x19bc3a286cd130a 0x1f942ae86488497))) (q (q (w 0x130433787fb0496 0x92e3ef87750fce 0x1ee2141c4931999 0x150a125c24b098a) (w 0x77c14187c7092a 0x1f02141c4f90926 0x122420648e3898a 0x39c2a184a7091e)) (q (w 0xdc44018b4b11c6 0x21bc27c81df1042 0xd44141849306a2 0xd743ec42838982) (w 0x132c45f48e38f7a 0x26ee2478542932b 0x13e44dd84c3117d 0x20a24e0c1df0926)))) (q (q (q (w 0x27041ae8a018986 0x77c27c82831376 0x1f1a141c4c10926 0x19543d349c1892a) (w 0x28362e788f6940b 0x2fc42568ab31205 0x1ad44c289450722 0x289605287f29433)) (q (w 0x3d41e583cd056e 0x1ad44a2889113aa 0x350a513c9330db6 0x9a42ed4a3b81c2) (w 0x74404e813b0b7a 0x106c39f45db83c6 0x194526c1271476 0xe140d9828f16fe))) (q (q (w 0xa3e16b83cb07a2 0x78c466841b0bb5 0x293e0328b7f149a 0x176c52acb7704a5) (w 0x1cfc1c28a3b13d2 0x15f417f841b144e 0x293c1b3828f00ca 0x2514452811710da)) (q (w 0x24cc3ae86db0d6a 0x22f450c89050f5a 0x182426287d70986 0x12a449187470982) (w 0xa3e481831b1032 0x176e20d85cd15e1 0x2a620d0c1a10139 0x286610e89e981de)))))))) (q (q (q (q (q (q (q (w 0x106c578839b0efe 0x251448285150afa 0x182414788e50d6a 0x176a3bfc9230e8e) (w 0x25143bf8bf101de 0x182414788e50d6a 0x1eca2edc9230e8e 0x16c08180190276)) (q (w 0x10542e689e700ca 0x132445e87d70836 0x18242be85db098e 0x248c3a3828f11ca) (w 0x3fc3eb428f9032 0x102424880190992 0x274031842f0862 0x6b41cd870f05a2))) (q (q (w 0x1a9420a85cd096e 0x10c62be841b15e2 0x348a2edc2b70fe5 0x184647477f86ca) (w 0x81467e80191a7a 0xbfc49e831101a2 0xd9c4814a4f86f6 0x6ac1a74a4f949e)) (q (w 0x29341378b7f0222 0x126c278853715b2 0x119401d843300d6 0x15f40048a570812) (w 0x252421a89028223 0x10ea232c8a50d86 0x2a644ea80f5071a 0x8bc04e809f08ca)))) (q (q (q (w 0x3ec09d8253043a 0x155462981110032 0xc4406880d5040a 0x293c3fc8365127a) (w 0x1cfc26287d700ca 0xbfc45287ad0636 0x15f447b828f1032 0x10c44728af10836)) (q (w 0x1eb415e89028223 0x106c088886d114a 0x11961a989348223 0xaa41a581410275) (w 0x25464b8ad904de 0xdec5f9801900e6 0x262c190409587ae 0xe1404a87f90a6f))) (q (q (w 0x344102820b0426 0xd9c49e8311007a 0x444232886d1206 0xbfc45287ad11ee) (w 0x10ea088c28f1032 0x272147c2db05b2 0x78c04e49358922 0x44452588f6949b)) (q (w 0x7c1328288949f 0x1443538da90006 0x1b8c30286a90db6 0x13b435d893311a2) (w 0x294c171820f086a 0x293c15e88f7159e 0xbfc20e88a50f5a 0xd9c61a87f9125e))))) (q (q (q (q (w 0x1afc50640038222 0xe08880030ec6 0x285c145815d07a1 0x23dc567820505ae) (w 0xcdc118867104ae 0x24ec1b3841b00ca 0x15f43b186ab0d7e 0x7e3ae87490c12)) (q (w 0x1adc10c82170031 0x106c03283370ce2 0x7c40c815d8afa 0x1fe43ae87490c12) (w 0x14da00fc00310a6 0x1afc37a82130416 0x23dc132c6090ea2 0x22943d6881902ba))) (q (q (w 0x7c00188530ff2 0x8c46c4886c8513 0x318c5258a13120a 0xa2419b88f7159e) (w 0xe0018853003e 0x444567820f11a1 0x23dc593833710a6 0x7640738c2707fe)) (q (w 0xe1b3800309f2 0x7640738cf910d9 0x9943fc86a309f2 0x182440c87471292) (w 0x1eb447b8af10712 0xc45e8367114a 0x7e0e8809c8007 0x130c47241d183c6)))) (q (q (q (w 0x1eb42e988f68513 0xa2e00187d7114a 0x1314218c43111c9 0x7432844358c12) (w 0x3bc43d82870236 0x7dc30087f70c42 0xc64189838510a6 0x246c1e8877f1a5e)) (q (w 0x24ec35f866d1292 0xa2c21a87510e8e 0x22943d680d70376 0x7de00187d706ce) (w 0xc4c0ee80d119f1 0xd9c31086010f1e 0x323c0e68cf2850f 0x3532145c37b19f2))) (q (q (w 0x10f4267828b01d6 0xa1e14385a50b56 0x2064088873f10a6 0x35dc4f5869110da) (w 0x252469788f710fe 0x10d43a887470d7e 0x1f5c1b388a50f5a 0x7dc3fc84f90006)) (q (w 0x27ac1eb82868517 0x25244368d2f1aee 0x1d1c43f88530d7e 0x182440c81110ea2) (w 0x1eb447b841b1496 0xc3eb8367114a 0xa2c0fb87f909f2 0x7de1bd80608007)))))) (q (q (q (q (q (w 0xa5a143c02500a1 0x18243a287471196 0x57460c87d68517 0x214c143828b0aaa) (w 0x206408886e309d2 0x1a443b686230c42 0xc47b84c7117a 0x5763d688a506ce)) (q (w 0xc30484c10861 0x13ac4c58626850f 0x3441da80950ff2 0x24144368853040a) (w 0x206408883110626 0x1a44300860b0c22 0x1d1c35f894902ba 0xc47b82870ea2))) (q (q (w 0x240c45287ad06ce 0x25647e88e48007 0x130445e89cb11c9 0x17c2db4111898e) (w 0x57619b824f023e 0x1b8402787910129 0x13e118833714de 0x270a04ac0e90eed)) (q (w 0x124c481428780be 0x130c460428b8982 0x17c46e88b2852f 0xcdc1ee824f0863) (w 0x175411f812887bb 0x239221ac95f066e 0x96401786770bda 0x4740d4809d0e82)))) (q (q (q (w 0xcdc07e8101020a 0x8b421a895f0452 0x247c688453787ba 0x14dc0968b3500be) (w 0x10d44af8229066e 0x1d0229bc3dd045a 0x130c29b467181d2 0x1a9c07087108d4f)) (q (w 0xcdc0968b3500ca 0x8b421a895f0452 0x22ec56c46a787ba 0x114422784450e22) (w 0x3a425483a707f6 0x3f429b8229009e 0x1a9c080809d086a 0x14dc26183dd045a))) (q (q (w 0x47e39b811e87bb 0x40419289770139 0x6a41e9832e886b 0x47c003833702ba) (w 0xf7421a400787ba 0x16da0aec007045a 0xf7419b805f0482 0xcdc0968007023e)) (q (w 0x19c2003c11f02ba 0x257c092411f81c2 0x22fa0aec3371392 0x864120c80b102e) (w 0x39426e88c11172 0x902197c007009e 0x7e41978711042e 0x22e4003823d066e))))) (q (q (q (q (w 0x13c07284dd1182 0x3f4070815c8483 0x9061208828865f 0x131c1e9c1e5025d) (w 0x9040038337006a 0x10d6236854287bb 0x195c24988dd092a 0x13c19b821701ca)) (q (w 0x11b60f280070492 0x195c24988df11b9 0x113c292801903ca 0xf4c63c80e708da) (w 0x92419b84c103ca 0x13c04d8be7000e 0x239a236c629065e 0x85c40888e1102e))) (q (q (w 0x1c2368741105e 0xcbc027809b17ce 0x137407243dd87ba 0x2f9c261804f11d2) (w 0x9041ee804f0136 0x10ac22f849a81cb 0xd452b83d30baa 0xb52120c3a70072)) (q (w 0x114c46e809d0916 0x20423c852500d2 0x35f407385430a76 0xcdc0f283d318f2) (w 0x7fc10b8111009e 0x9244cb8425080e 0x16344e58007047a 0xca2040c3370d6e)))) (q (q (q (w 0x10ac19b849111ba 0x44402789cb074e 0x272c2c682410102 0x1c19b823d01ca) (w 0x6a44ff4081809e 0xcdc02d8c791212 0xe9c197891712be 0x1d02072c04f1342)) (q (w 0x27fc38881118986 0x257c19b8c790352 0xcbc02789a1122e 0x205c14541ff81ca) (w 0x20a440588b91182 0x255c47342418986 0x238440885830a8a 0x90612088b511d2))) (q (q (w 0x112429085730c7d 0x90426e8497088e 0xc944bb83e506a2 0x6a404e82570cee) (w 0x8640ae83d30202 0x3940ff80350062 0x81402783371342 0x20448b895f000e)) (q (w 0xc60188676800f 0x22fa003c431000d 0x13e177880b0d22 0x20618180c119fd) (w 0x24dc1888a3d004a 0x1e4c107890106c6 0x1d1c4df87510d7e 0x16463a40e58c12))))))) (q (q (q (q (q (q (w 0x8a410b825082bb 0x394405815d0e22 0x252435f8337009e 0x18243a888b90e8e) (w 0x13e00388771a72 0x3961b18941117d 0xbec0f184950061 0x13e02788288063)) (q (w 0x2f1c26081e3025d 0x7fe19b8a6f116a 0x154435f83050621 0x182401184590ea2) (w 0xd8c4808123133e 0x34e40f882171016 0x81400388770f26 0x864072880a8483))) (q (q (w 0x2302072c00710ee 0x1c4401a80e503fe 0x22e411e824d0482 0x22fa027c829009e) (w 0x98c54d40e586ce 0x24dc0408a3c83ff 0x1afc107890112ce 0x18243a389bf0ea2)) (q (w 0x1fac4cd812e8103 0x93c11688bf04ca 0x394040880b05de 0x182407487471292) (w 0x34e419b801b00b2 0x20a445c888b0f26 0x206027800710ee 0xc041c581ff1485)))) (q (q (q (w 0x1afc624885f1182 0xbbc5b986cd130a 0x182440587450ea2 0x222c3c98d391496) (w 0x2f1a0ffc00710ee 0x22fa120cc4905f6 0x20438880e503fe 0x21dc45c8829009e)) (q (w 0x33ba027c8bd000e 0x282404e408185be 0xe2c5d540e58292 0x15d407241ff8c2e) (w 0x18a40ff885f0d5a 0x4c40038877066e 0x92607080fd019e 0x2cac1c289930249))) (q (q (w 0x2f1c622832b00be 0x38412488c103de 0x1d143a886cd1276 0x20a407e83370c12) (w 0x34e4027800710ee 0x4945958992809f 0xcac1c281ef188a 0x24ec07080fd066e)) (q (w 0x49602f86090ea2 0x4940f7c5750259 0x34e402f80fd066e 0x1afc1ac88fa824b) (w 0x4945e386090ea2 0x39406742499a72 0xcdc124887101cb 0x3840928bc701fa))))) (q (q (q (q (w 0x1d7c2a586508493 0xacc1df424d8822 0x7cc1938641034e 0x33c474824d043a) (w 0xcdc18d80db1342 0x1ed407e80bb000e 0x8b406f41a7915a 0x23a206fc33714de)) (q (w 0x69c3fe80df0986 0x3944388a9b1486 0x1c9435f824901c2 0x2f1c30487450ea2) (w 0x34e419b80fd024a 0xecc04e40df809e 0x8b452641259412 0x1d0402c824f025e))) (q (q (w 0xc19b890b0482 0x4bc0178676834f 0xb5c26381e30a66 0xa017c3650dba) (w 0x320c01781bf0a3a 0xed419b85bf0c7e 0xbc176856a805f 0x3624384821d0e82)) (q (w 0xc045e38865076a 0xbe68d83370c06 0x346c19b8c6d034d 0x1afc1888205098e) (w 0x2a2c06886090ea2 0x37c1b2804f1a72 0x13c69c802f0c52 0x1b1a017c62901be)))) (q (q (q (w 0x13c04d802f098e 0x1d0408f8a9e805f 0x2a6c0928864834f 0x4b4094805f01a2) (w 0x273c1c283cd0366 0x3252092c337034e 0x55c54d4249866e 0x1d14366847303fe)) (q (w 0x55e3a886bf1276 0x4bc124805f0139 0x17045024249866e 0xc643008305041a) (w 0x6cc12480d10626 0x2382124c1f106ca 0xb6c16c8395101a 0x204412486dd079a))) (q (q (w 0xd9444a879d16e6 0x1afc49d8745130a 0x18240ab88650ea2 0x15d464a809c8493) (w 0x1d0408f8059025e 0xcdc09281010492 0x1d4435f893b06ca 0x23a4304815710ca)) (q (w 0x4ac05780e4824b 0x49407e80e10d5a 0x18240ab8865066e 0x33ac3a040fd91d2) (w 0x39c6728ce3013a 0x49619b8a0917b6 0x3940f68ceb034d 0xcdc095812900be)))))) (q (q (q (q (q (w 0x7a072c125000e 0x394095812900be 0x7ba00fc3371412 0x273c1d9809d00be) (w 0x282c504801f023e 0x2404470401f866e 0xa072c00710fa 0x2dcc40880e50f52)) (q (w 0x34408f811d105e 0x404003887d066e 0x3f445040e5803e 0x19420b88b50b0a) (w 0x3f208fc00710fa 0x21f408f87050afe 0x31e43d440fd800e 0x2e5454581b30afe))) (q (q (w 0x34407288650602 0xd9419b80fd023e 0xc003887d11d2 0x20bc470800710fa) (w 0xaa464b8adc81cb 0x1cc2f382190a8e 0xf5c08087410276 0x39c00f8bdb06f6)) (q (w 0x18bc15f818e803f 0x1b344c2893b0f5e 0xe2c30b87450ea2 0xe2447340fd8602) (w 0x3f4432801f1022 0x20bc44a879d0c12 0x1c43e88e90226 0xa00fc0e50fe2)))) (q (q (q (w 0x16142bf88b5140e 0x21f4073882f003e 0x7e07287f1000e 0x21f400f836711cd) (w 0x7e470882f000e 0x20ba072c3370531 0xe9c118411f81be 0xcdc5e383991176)) (q (w 0x2392092c8e5003e 0x7c5e3808f0f32 0x9644888030831f 0x23c19b88e51216) (w 0xcdc4de403180be 0x23c472890b00be 0x2f1c018801f178e 0x47c3a04031803e))) (q (q (w 0x63c0188c1718f6 0x4945e3808f00be 0x18a4003887d066e 0x1a44473411f803e) (w 0x25243a886bf105e 0x15f447086090e8e 0x85c1204125823e 0x1cc02a80e4834f)) (q (w 0x1d043f880811992 0xcdc06f802f1a36 0x7c314800710fa 0x15600f81a7105e) (w 0x8f410c81f90e81 0x49440881a700aa 0x47c47285890b1a 0x18e202ac01f066e))))) (q (q (q (q (w 0x338c05c83250bda 0x964040899b01ca 0x37e1778337049e 0x37c3f8802f105d) (w 0x1d14392856b0b7e 0x34e42a2821d0c12 0xbbc04c837f049e 0x7c003887d066e)) (q (w 0x239402a803311c2 0xfec408801f1a36 0x1ada06fc055132e 0x37c072cbc700be) (w 0x7a06fc01f066e 0x33a072c33701ca 0x4fc47240cf81c2 0x1540728997066e))) (q (q (w 0x47e00f8bc7011e 0x1fc40ec84950171 0x1c43e802f1222 0x90c472882f003e) (w 0x9f45e3811f0062 0x7c68d823101be 0x15407283fb0066 0x265c30a88e4805f)) (q (w 0xcdc01781f91a36 0x20ba017c055003e 0x239430a820513ae 0x21940c785450afe) (w 0xbc1148d1b1b12 0xcdc470805507fe 0x7e00f800710fa 0x78c096402f94ee)))) (q (q (q (w 0x26c25c403180be 0x21d404e8ae5035e 0x29bc11682310062 0xbc00f8105066e) (w 0x1564a186088067 0xcdc53789a10461 0x130400fc01f01bf 0x95c17d883681cb)) (q (w 0x95c4858836823f 0x23aa092c22d066e 0x130c4d8418f80ca 0x49604e8125034f) (w 0xcdc636812f03c6 0x28020f7c0e5003e 0x7bc0fcc01f00ca 0x23640d3825683df))) (q (q (w 0x7c19b812d064e 0x3a407087430452 0x49211ec1f903de 0x7c0fc823d0202) (w 0x1d0c114811e824b 0xcdc0f780e901c2 0x7c0d3812503f2 0x10d40bc8542823f)) (q (w 0x78c02f80b9025e 0x5e6261804e824b 0x69e25383ff133d 0x2ea20f1c2ef06fd) (w 0x63a0f7c4091826 0x6a455b418f8b1a 0x7e619983a911ba 0x19a11ec1a509c1))))))))) (q (q (q (q (q (q (q (q (w 0x4c10d824f027e 0x43c0f3819f0012 0x19e199832707da 0x43e46e83d50ac5) (w 0x124c10dc8ff07d9 0x86e23c821a8483 0x31e06380f30941 0x1112121c0070f75)) (q (w 0x1eea124c0e301d6 0x147451a424d8992 0xa2e2c386a484b3 0x202a14cc4cb0f75) (w 0x141c32e42df8996 0x13143c58810864b 0x21fa194c6090afe 0x132419487510476))) (q (q (w 0x20143ff8807102a 0x206c265880b1006 0x2f1c17d880e8477 0x4fa197c57f1032) (w 0x31b440c82a1040a 0x2a2c3a880d10d7e 0xd54032832f0c12 0x201419b87ff0602)) (q (w 0x196c38c413f9006 0x26e42df83a70812 0x2064507862d031e 0x20741c58b67130a) (w 0x202c032813f0d6e 0x1ffc18083550986 0x201400f84a9066e 0x202a09fc8030c22)))) (q (q (q (w 0x4fc40a432f8986 0x4fe11d87bb1036 0x1ffa11dc4c3003d 0x163402d43558bde) (w 0xe9c11487191032 0xcdc35b801f0952 0x81462a435980ca 0x33fa1ccc255085e)) (q (w 0x2d041818305004a 0xe621eac31118ae 0x1afc4df8359124e 0xe9c30487510e8e) (w 0x12a419b87ff0afe 0x8ec4058065003e 0x255440c435986aa 0xd64118858713f6))) (q (q (w 0xcdc09f823b1016 0xc0c6194359902a 0x88a1cccd2f0c82 0x15b434e83dd8586) (w 0x103c10986530ad2 0x10a469783d50606 0x1c9435f89bf1516 0x1d1c2bf85450b1a)) (q (w 0x1e2c40c87450ea2 0x17bc25380d10652 0x2e144ce84f7090a 0x1ffc18d88070ef2) (w 0x132c40584c9102a 0xd643dd84c51022 0x8741028be48653 0x38c2b683d5021a))))) (q (q (q (q (w 0x1f7439286bf137e 0x174c3a287510e8e 0x103c40d85ef0c12 0x129c4dc842900ba) (w 0x163440288070ef2 0x1e1c2a2857f091e 0x204426484cb1016 0xf742b64411898a)) (q (w 0x1a7420983dd8ad2 0x1afc69786530dce 0x1d44109820b0e4a 0xd9c304899f0e8a) (w 0x15142bf84cb098a 0x10441ff881b084b 0x201440387790f0e 0x202c26288110992))) (q (q (w 0x1ffc18d88190996 0xd643dd8815027e 0x174c3c343298652 0x13e43ee881b1032) (w 0x204426488070ef2 0x1046265880b098a 0x1f7420a85d31035 0xca42878b71096e)) (q (w 0x132c408880b0822 0x201c3bc84c9098a 0x1eec09f88050ffe 0xf2a09fc81506b2) (w 0x17d215dc2c50576 0x14742eb4329891e 0x104615d85c286b3 0x15ac63082c10795)))) (q (q (q (w 0x1304408442b8a8a 0x190c31d85110a36 0x2042217c13f0756 0x23fc27b89bb065e) (w 0x90a197c64311ae 0x17245c2832f0992 0x190c1d58c3f13b2 0x90e40c842f027e)) (q (w 0xdcc3ee89c5027d 0x20744fe8c731006 0x9341d1432f8486 0x9021d1c13f000e) (w 0xccc3dd84c9192a 0x4fc1e28007135a 0x8b4120442f9032 0xccc3dd82510992))) (q (q (w 0x4fc1e28007135a 0x1afc15082051032 0x10bc4018a130ec6 0x26ea197c32f0afa) (w 0x10be24981df09f2 0x1324218c4930df1 0x206400387bb0b4a 0x10d609f83c5135a)) (q (w 0xa6609f80070531 0x1c3dd843505bd 0x202a16fc13f065e 0xb7c40d42998532) (w 0x8c42c381f885bf 0x206408783a283f3 0x17e2087c13f03f2 0x43c14c413f8b12)))))) (q (q (q (q (q (w 0x43e3ff824305be 0x35bc48a82c91935 0xa6624988188487 0x334a164c48f0009) (w 0x183c21e42df8616 0x3714150430b8c1a 0x1e846078b84865f 0x145428e8bcd0832)) (q (w 0x10d62788b848747 0x12dc04d83a31031 0x2044263841d0a2a 0xa6440243a38986) (w 0x11261b987fe8533 0x18243a389491616 0x117e2c2881488a7 0x13e440d87dd08a6))) (q (q (w 0x1f72229c4c709c6 0x34407387ff0096 0xa62025c10f1002 0x18243a28d250722) (w 0xe8c40e860b0ffe 0x2044263810f1002 0x11b640d845f0986 0x114e1d184531039)) (q (w 0x1174206802d0021 0xe4440281e50a86 0x1ffc30487451a4a 0x2074305804b094e) (w 0x107408788010746 0x204426587bb098e 0x117c229846d0986 0xa0c3ee40119036)))) (q (q (q (w 0x12e40d83730bde 0x1382141c0d50429 0x114e28784bb1306 0x115430f85ab0c09) (w 0x11b6008880a88bf 0x121600880651015 0x22441c281a907c9 0x39c242812e8917)) (q (w 0x163c31f448583ae 0x121619c8484892f 0x2052004c00902a5 0x1de415e84650afe) (w 0x43c400881b100e 0x116c33441538ffe 0x644062836109aa 0x7ec1a086210c46))) (q (q (w 0x2524366861106ae 0x1b5c4a2831f0db2 0x120c8c387060e 0xe3c18f41fb91b2) (w 0x126e1c68d0a86c3 0x1d9a250c59917a9 0x63c3dd44b98a3a 0x147451a848d074e)) (q (w 0x20641c28391103a 0x135608788011036 0x30dc361898b1921 0xadc3ff8a2713aa) (w 0xf3405281b50fe6 0x201c26084d50796 0x1de40878801102a 0x44405881b06da))))) (q (q (q (q (w 0x24f43ff44d59022 0x2074559876f0d7e 0x26ec29d851d0a02 0xdb41e681b302be) (w 0x2064275848f09c6 0x57e08788011036 0x1d1c4a482650ffd 0x28d42bf84dd8c12)) (q (w 0xe141c8881d0a3a 0x206426a84eb02be 0x200440a881b100e 0x444058779021e) (w 0x96440e44d58fba 0x43c40083850722 0x28a40e889ba8a0f 0x14ea290c48f0a3a))) (q (q (w 0x35ec28082e703a2 0xdb4290881d1566 0x14ce40d8819091e 0x16942e4851d0be1) (w 0x2c2c313899d103a 0x141c29984e309e2 0x123c3dd80651372 0x1304262857d0afe)) (q (w 0x26144a487490c12 0x1b5c36c86db1276 0xdb4008880b09aa 0x205440d87dd1032) (w 0x10d429c44d59022 0x147428a84b90f42 0xe440af8b0a886b 0x24ec4a48435103a)))) (q (q (q (w 0x15fc30487510e8e 0x20641b6848f0f0e 0x200440a881b0fba 0x4440584d5021e) (w 0x16c3f4871882bf 0x15fc20a89e70832 0x207426e85078afa 0x57c26487bb129a)) (q (w 0x1f7440c80111016 0x200440a881b100e 0x4626a8779021e 0xd520afc48f0869) (w 0x141c40c4355878a 0x1eec40887ff007a 0x201c3bc84c90982 0xd5440a810f1002))) (q (q (w 0x14ea21ac3a31016 0x13e426ac5430c66 0x233421a81dd0922 0x440a98803070a) (w 0x206221ac3a31016 0x13761d1880b02be 0x1eec40c851d0781 0x13e426e8811098a)) (q (w 0xf061d1880b0022 0xb9c485899b0361 0x19f416f821d04a6 0x82c4a2858d00ca) (w 0x24943a28021040a 0x1de42838609008e 0x20540878801100e 0x204421a835502aa))))))) (q (q (q (q (q (q (w 0x1ffc26487bb0982 0x441d1880b0782 0x4640c81531006 0x224455984ad1021) (w 0x2d9c4a289851a4a 0xe4430587ff05fe 0x20541aa8011103a 0x4608788011036)) (q (w 0x19ac61786ff1375 0x124c17c848f0df2 0x15fc2c288191016 0x54e00888050afa) (w 0x82c2a986750ded 0x16ac35f83110426 0x27f43a887470b4e 0x1de426081530c12))) (q (q (w 0x182c087880105fe 0x154c6c9843c82a7 0x25241888b0b1196 0x1d1c2d385ab0d7e) (w 0x182c30489fd0ea2 0x118c40541b196ce 0x20440d8857f0b0a 0x1de45b3898502a6)) (q (w 0x43c40082ff100e 0x54e40d88150c16 0x1a543cf84191455 0x7ac30488c90afe) (w 0x190c2c6893f0e8e 0x26b440c86bb1246 0x4440282050622 0x2054087880105fe)))) (q (q (q (w 0x13140af881083d7 0x163464087bb0992 0x444028819135a 0x11b40a9881d03d6) (w 0x57e4d688f082a7 0x14f42a185191269 0x124c4f641eb91fe 0x54e0a987fe86ab)) (q (w 0x185c1a08b991319 0x23221d1c307072e 0x22628a88d70112 0xa621e0c22f147d) (w 0x11240a942998022 0x1f74242824c886b 0x44402881b086a 0xdcc40d424d8532))) (q (q (w 0xa663ee81530ffe 0x132424884f90a85 0x200c12687c703b6 0x201424287bb18e6) (w 0x10d60a982990022 0x245429182cd0099 0x12ec17b83eb0502 0xd1c1a481411306)) (q (w 0x200c1268435196e 0x44402848518e6 0x54c1a88299021e 0x54c02588188023) (w 0x463ff80111022 0xb1c0a082730139 0x13e40ef80eb02fe 0x46008846c8097))))) (q (q (q (q (w 0x93a026c20f0ac1 0x132c3e1410f845e 0x90c1cf846682a7 0x13243e442438666) (w 0x54e0a98876849b 0x88a139c1cd1261 0x71423b42238582 0xcc3e241b98372)) (q (w 0xddc43742999082 0xb1e06b846e8583 0xfba166ca9719b1 0x36fa21ac3e90b2a) (w 0xce421a895f075a 0x13ac0df8986886b 0x118e2758c068893 0x42233c5190351))) (q (q (w 0xbcc008446d86ee 0x129c204810c890b 0xf5c64c8c891352 0x20cc4a086ae89bb) (w 0x28cc1a4801116d6 0x246c1c28391103e 0x34a431187631276 0x13e427b8b8d0fbe)) (q (w 0x20a426484e309e2 0x182c262882f0996 0x2e8c31545079072 0x17d449785bf0c96) (w 0xb5c1ca89851292 0x169c2d587450e8e 0x182436e80550b4a 0x1e1c2c6857f125a)))) (q (q (q (w 0x34a40dd8837091e 0x131441784c9104a 0x20e430584cb1052 0x132c26e88288a67) (w 0x14de3c3883689bb 0x444fa85479282 0x20cc29987df09ba 0x131441784c90a0e)) (q (w 0x137641c84cb1052 0x141e0ee84910a75 0x18f22a5c8cd0c7d 0x207c41b88d50a3a) (w 0x141c2a5882104b6 0x1d1439285690b7e 0x20cc2bf85450c12 0x103c41c877d09f2))) (q (q (w 0x18ea2a5c515096e 0x15441b83850a3a 0x34a428a88330afe 0x6ec414854b0fbe) (w 0x12dc6ba854b0fbe 0x132c41484c90a2a 0x20ca2a5c4c5105e 0x14ce2a5883b0a66)) (q (w 0x2f4a29bc57f0a6d 0x163432e85f509a2 0x20dc311848f05de 0x27f42d285a70b56) (w 0x182c41285470022 0x1d1c4a48745130a 0x14cc41985370c12 0x131441784cb1052)))))) (q (q (q (q (q (w 0x20e42a5883b0992 0xd4426e8cce8a67 0x13762a5883b0a66 0x442b181730139) (w 0x10bc0e987df06ea 0x18a4249848f0f0e 0x132c41484c9106e 0x137441184c5105e)) (q (w 0x10bc41b45339072 0x13242998821157e 0x137441184cb1052 0x27f42d284308a67) (w 0x124c24781d310c6 0x20a42648537106e 0x208c262882f0996 0x20cc299883909ba))) (q (q (w 0x14de23c80888a67 0x137441185331076 0x20a4262882f0992 0x13a43e845338996) (w 0x279c20487428a8f 0x15f42bf86a50f2e 0x63c500454b9066 0x28d41d3848d0f7a)) (q (w 0x9f428a851d105e 0x360a2b0c8370636 0x36a42b1c7d109d2 0x131c2a588288ad3) (w 0x15ce26486090f7a 0x36a46e185470c4d 0x1d443a3893b1292 0x20bc41985ad0ae6)))) (q (q (q (w 0xdac412877d0982 0x12540d984d48a8f 0x13561c288cd079a 0x147426a85610c75) (w 0x189c41d882109c6 0x20cc2d689e50d42 0x1d443a3893b1292 0x20dc411854706d6)) (q (w 0x318c5018ab289ab 0x14ec41d85010722 0x7444dc84a30a42 0x20cc2bf85dd00ca) (w 0x151c2618829091e 0x148629987bd0afa 0x151e41985851051 0x1ef4290882f0a96))) (q (q (w 0x20dc26a86090a66 0x74400244d59046 0x123c28e85388a43 0xf441c782468a97) (w 0x1812123c36b079a 0x17ec497884d0402 0xb6c1b58c350f96 0x11e41f642019812)) (q (w 0x119c31d456183ca 0x158210dc4790436 0x27fc11c44678672 0x12fe50c84be8ae7) (w 0xff22bac6b90541 0x165600b800d002a 0x284c4e384e90dbd 0x182c1cb835d13c6))))) (q (q (q (q (w 0x1ad4366894505fe 0x6022ccc9330eba 0x77c27981470686 0xbfc23f434386ee) (w 0x182c2d686248b6f 0x271c65f83408ba7 0x182c183839706be 0x175e247864c86bf)) (q (w 0x1d4a2ccc4e50b31 0xf5c27984fb1a06 0x17b60ec8b0d16ca 0x19ac2eb84db0009) (w 0xddc1f54625891e 0x231c31642f385e6 0xd0432386cf0ed2 0xd741cb860b05fe))) (q (q (w 0x191e1b3864886ef 0x192607580e30e69 0x1482326c11f103d 0xd9c4964521891e) (w 0x1ec2bf87bd0c16 0xc0c35f8d448cd3 0x6c43a889b5060a 0x100c3de83670c12)) (q (w 0x1f243b887c50aae 0x225c11b8a148807 0x1d1c180830d1316 0xd9c30481b1133e) (w 0x16b43b887c50f7a 0x1ec2bf86690806 0xac41bd87b88ce3 0xc04102898b0f82)))) (q (q (q (w 0x1f141b381b1133e 0x442d2857f0ee2 0x11a43de86778b5a 0x1ec2bf84030ce2) (w 0x19a42d6801105de 0x21243dc44038fae 0x4433b899f1316 0x6c418087c10b5a)) (q (w 0x1f141b3807b0afe 0x942a846718ee2 0xc1418186bf0ce2 0xd9c30481b10ea2) (w 0x1f14201841d0f7a 0x16ac03d857f0ee2 0x19a42d6801105de 0x191c3de44038fae))) (q (q (w 0x15fc20187bf0c12 0x1f4c03d87710f8a 0xd4c07e407b8fb2 0x12542fa435382ae) (w 0xe4c4fc42fb85f6 0x1d144c2860b0b82 0x19a62bb870e8807 0x19c628e851513a1)) (q (w 0xf5233bcaeb0021 0x15fc263820f06c6 0x1d1c4df87510d7e 0x1d5c08b46959346) (w 0x1a8636886cd0d8a 0x62415ac2b50fe5 0x112c05286a1067e 0xd5c3088191079a)))))))) (q (q (q (q (q (q (w 0x19aa0c8c307070e 0xf9a1abc48f0aee 0x1ec3e1444b91ba 0x1b344c28dc48cd7) (w 0x8742b846a5928a 0x15642e58b188ae3 0x2eca353c3ff133a 0x74421346a989ee)) (q (w 0x4b4064812e8d57 0x1ee407987f08193 0x4b628a84ba81e7 0x1fec6e184e90fd9) (w 0xfd41fc856c8d5f 0x14ce29987bc87eb 0x34220c9c1930a91 0x7c41f454981ce))) (q (q (w 0xa2c02d89088d73 0x279c20a80650b0e 0xaa615480108d8f 0x211426486c70f7d) (w 0x1b7e260884b098e 0x1b862bf89b50c11 0x13d4397875516c5 0x1b843f08d570a92)) (q (w 0x215452588410f02 0x15fc30487510d7e 0x13d43aa46e3909e 0x24bc14146e79aae) (w 0x1f841b98321112e 0x82c109883d0dce 0x138c371845513c6 0x215452588410f02)))) (q (q (q (w 0x15fc30487471292 0x84c1414321909e 0x225c313892f0416 0x13ac1b986e108aa) (w 0x18243a389491496 0x7dc3aa42838afe 0x20fc3978da7107a 0x1f840738d570a92)) (q (w 0x1afc4a483210506 0x443a287510e8e 0x213c2bf8a4b0c12 0x211426487bf10aa) (w 0x1b7c4208781098e 0x86467e87e083ef 0x215452580110506 0x1b7c0fb80e9109e))) (q (q (w 0x1efc42287811082 0x372074c4c9098e 0x1bdc37280c30d02 0x8c22c861b00a2) (w 0x27744cf812307aa 0x26fc3a886bf0a8a 0x1d144a28a6d0e8e 0x8e17f857f0c12)) (q (w 0x2294032821d135d 0x1463e283f51116 0x104c3078107150d 0xb7c37488cb0442) (w 0x14433e81b1010e 0x1afc39284c10b56 0x1d144a28a6d0ea2 0x814522801105fe))))) (q (q (q (q (w 0xc3c4f582130416 0x252426384c90046 0x1462bf86090e8e 0x15646e18ca5116d) (w 0xc3c4f580510c4e 0x1d1c4a489bf0a8a 0x8c109857f0c12 0x19ea011c4c70992)) (q (w 0xb144ea40518336 0x9a400840878586 0x25c0e7894e8187 0x2c9c4e640dd8672) (w 0x20dc001888503ae 0x240c1c48010820f 0x2214578835106fa 0xe14221419b8006))) (q (q (w 0x228c4a280111122 0x182448189050e8a 0xbfc0cd88c508f2 0xc442800710a6) (w 0x2bc4077805f106e 0x7645938129025e 0x122a083c8f7020e 0x41a0cdc0ef0206)) (q (w 0xc442410781ce 0x41c19c81cf906e 0x7de0018836820f 0x1822110c10711d9) (w 0x17344cf857f10c2 0x129c1ff840d11ee 0x1e44c184c511ca 0x77c0c2817f1696)))) (q (q (q (w 0x22941be822109f2 0xccc08387d702aa 0x1732110c1cf106e 0x22f447288f70676) (w 0x14f2134c4cb098a 0x260c13442c38a2a 0xccc08387d702fe 0x21b41108011106e)) (q (w 0x9a60e781df09f2 0x23da161c2c31b59 0xc3e48282c59146 0x77c13483e10586) (w 0xbfc08387d709f2 0x73c41b833310a6 0x21b448182210022 0x88608387d70992))) (q (q (w 0x22f4472841b0515 0x1f5c54584cb098a 0xccc42982ff020e 0x64134c1cf106e) (w 0x88406880e301d6 0x21b441b890306ba 0xf5c3b980188443 0x27427e806e8643)) (q (w 0x9c456c814101a2 0x32dc1a4826904ea 0xdc41f18019068e 0xf6c5f983210022) (w 0xcf40298903106e 0x8840e78379078a 0x3ac03a8abc8033 0x12c68c872c80df)))))) (q (q (q (w 0x6403784c909f2 0xde408387d707c6 0x346200cc221039e 0x77c025872d00de) (w 0x1be1bc84c909f2 0x14c1908d3d02d1 0x14e1e28379067a 0x132414083a5061d)) (q (w 0x6417b80530022 0xde4481806f05fe 0x73c41b833310a6 0x6611081070fae) (w 0xc44284c903bd 0x1be08387d7106e 0x132427c84790585 0x73c03781070fae))) (q (q (w 0x214c2a688f680df 0x1bc4828155114a 0x5a618082c480eb 0xdc403a89c510da) (w 0x8860378527120a 0x261445e8baf0a0d 0x1d435a84cb11ba 0x14c436835d12a2)) (q (w 0xdf41f28b4b070a 0x641108011135a 0x182c08387d7078a 0x149c0ef84f9120a) (w 0x5380de 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,10182728842672787832839),(1,16106659893),(2,1153043564357484640),(3,12953510041),(4,981886983952621701),(6,128657491853445),(7,11363649242107861999621),(8,1409068),(10,128657491853459),(11,128657491853475),(12,16107643037),(15,12282175574),(17,309516143387879327719340867605),(18,1387146622408237061),(19,129659803073003585993244677),(23,104465886814294),(24,828746454143213664),(25,100615582384214),(30,257511477845738724308579426310),(31,837725059920863261),(34,1612345848116297735),(35,468407350286786580),(36,32644797613770723289374765),(37,71031513192351460720943200),(38,107598382910851808959569965),(39,900820541056540744),(40,1396168114978594847),(41,77682339216676353193975828),(42,468410099535675424),(45,1044945627757355141),(48,8117553784117240504468),(51,348489191061327564644517185462611484016736),(52,936854835633987724),(55,17114726557),(61,83571407069208),(64,6789226074075802402952),(66,905324141422518374),(67,1396176911071617071),(68,9445881501855260352608),(69,77380661380299580239257696),(70,1823983139865886726),(73,1153027620029792413),(74,729667262273962108),(76,8892159406476566265958),(77,13423403111),(78,11678236816),(84,869298094389772316),(88,77378373745326614822183049),(97,102816082649132),(99,14647120164125271072791),(100,828750302635253896),(101,9445602263284059578521),(103,84672664223891),(110,968380033428299924),(111,14429905049),(114,12282175585),(116,100062068129845),(120,14020097521898660306997),(121,7895909108656132816919),(123,10256777031044749778962),(124,10256777044239291965458),(125,102815008759955),(126,62642445330811556716849713389496369158),(131,16107413657),(134,729663412841750553),(135,6789194548877806600294),(136,963859390498111561),(139,7708108024709140407901392850051078),(143,12282175540),(145,59380540940324),(146,633888171045929208693237358688),(150,140202162176096),(156,1391671665398423588),(157,11879686302),(159,9445818464105330507878),(161,2576175535201395670139760158154758),(166,981888085410554019),(169,109964048924736),(171,13909417024467765731357),(172,309517956813362631720034557958),(174,8560118009301302452357),(175,77380144857966262360735788),(177,2576175532481312576006844515188742),(180,8855009181256697421869),(183,9445818464106941358256),(185,106115422871725),(188,900820541056540759),(195,1720444883154198590),(196,792376530320781445275872280607),(198,14094708658021261910047),(199,1085478024403689568),(200,37781367125941306433830918),(201,1143983582973763637),(202,115464000900465517767573535),(203,56826413383381845586116755),(205,51511946032631956650964825115430674485),(208,105015038714000),(211,990873288795004964),(212,12953460894),(216,2576175536109381338463837878632454),(220,14462684238689358585862),(225,532374972425758680878779924582),(227,237698391407338813264566026246),(230,88521357631584),(231,1966272),(232,95668317397088),(233,9445701354021337686112),(236,88521223381088),(238,88521223315552),(239,106113677893728),(241,8892235968219786281113),(242,106113677860960),(243,106113677795424),(245,77380661285716290946056288),(246,7084274890716363227233),(247,60755828175034758819020933),(250,7646770497895939762241768792465414),(251,1966145),(252,905329640792842342),(253,9445732879218595209312),(254,105564190449728),(255,11585127271180362227738),(256,4237577169921611907014013183625775077092687878),(266,170159296342070068353503555246717845684228),(269,9408708776785907925088),(273,1324092928687398946),(274,1324114368627269666),(277,9371513511723756068893),(279,11745419366),(280,12282290278),(281,96218475946086),(282,100616522457190),(283,5608481266640972120088),(284,819750800901554279),(285,12282175561),(286,999920078253449367),(287,824254399589310608),(288,72844901930778955745706080),(289,869298094726373533),(290,752189108969980052),(291,517282369375181913734801562681486497546246),(292,112710814769301),(293,702631366697082908),(294,109961364119624),(300,1148550408882143328),(301,4612154428526722211846),(302,9445818454206303051872),(303,105563317608512),(304,106115422937190),(305,4259869748675034944385513616801067344997818374),(306,7707625165833253955718643559145478),(309,85772108308508),(313,95668317429856),(315,14020097521897922011165),(316,7084410011900531949695),(317,486445391383273517),(321,309516143387879333766654828550),(323,6789194542829754523687),(324,16107880521),(325,118210990202982),(326,4219248810406530747288944932692101),(327,14610114067294798987270),(328,8892402629997260972128),(329,91819825299558),(330,107598382906348209667743789),(331,139651399532631),(332,432392847724298264),(333,855786745148686477),(334,37782916828106973583417380),(335,1950094376739184676),(336,1387177408666705956),(338,18112881600839644942529369742768226310),(340,6936768498718703976492),(341,70124818809613445140906008),(346,1807979101248653754374),(349,1441212908016468015),(350,37782695296021511952326662),(351,115464000900465517767573551),(352,869298643542179898),(354,8855009181256294744109),(355,11363649242107526488089),(356,9445818455308767592544),(358,1387210943368503321),(367,1396146123604926483),(368,1085478024068251801),(369,11363649242107862163485),(372,8892199934474360922214),(374,2941032),(376,77378373740823016268734560),(377,77380144655278989422993568),(378,140202162569312),(381,8892402629997260578912),(382,77378373745326616365867168),(388,14499438109751106387972),(389,1783494180170465346),(394,4686036000205548462125),(395,70124486732196820183924889),(401,113945944534679554886213691),(402,2576128491969815615467283737493532),(404,72846562344937562421198944),(407,2341888177458337301102938705707531927768044833486210768902),(417,8080543201828814430304),(425,933445175451212475894826467334),(426,1085489019721621600),(427,8892235973166782791776),(428,77077913267935373115048032),(431,38388006724525521289560086),(432,11437274089915626545174),(443,172884213611742123165648722976015730966554),(447,8892235968219987607705),(449,1144045712696524903),(452,4612154448317998604333),(460,6247145584145779942067509968183300),(461,1044953324540182630),(465,945881098808424028986757570615),(467,14362927207),(480,70125113998057620223762534),(483,63140865341164277717481730080164151302),(487,11806208975237772714001),(489,7121271958905895845984),(490,7221300421399992341749969266704390),(491,102815948365981),(492,104465886814310),(494,886453928013460644046087569442),(504,846776789799190556),(506,1612345848116043814),(509,108312768168068),(510,109412279795844),(512,1396185707433091110),(513,113945944534659763609763887),(514,12913153249393756520478),(518,112163609419908),(520,110628518978460326656745532),(521,179226167279687),(522,118210990497894),(523,14362935495),(524,140203907735654),(525,16106987623),(527,7261984084060103718817456974274598),(529,77380144857964063338397841),(530,20771276772412928746018897505166761990),(531,9445818454209524400224),(533,7261894952981738081244976609984559),(534,123615100264523036400721926),(535,1085478024068178016),(536,8892393603553935360096),(538,1153061705292939417),(541,1783450743219552262),(542,1783483732595408962),(544,32947139744651717296799788),(545,7121298999746791448729),(546,112710814679172),(548,37782916796561984982482973),(549,77378373745326616365891728),(550,11806208973589176516653),(551,120407396073604),(552,129203489095812),(553,8117553798960311894112),(559,1010273924621969207202721513538),(561,106390084249006641032732701),(562,31434506572964503266697222),(563,9408708776785370882144),(564,13423386765),(566,106115557187628),(567,11363649242107526488084),(569,11806488200064876847136),(570,1751925545827958790),(571,1765436344710070278),(572,141304358510688),(573,128657692524572),(574,596753899171478966924388835381),(575,38388006895661207953637405),(576,8560280138887887896709),(578,132504104607788),(580,132505178579040),(582,9408659227290441883673),(583,132505178546272),(584,114912455172192),(585,141303418986592),(586,132505178087520),(587,1148547112495464550),(588,941364485729419361),(589,11437481260996379426863),(590,130857454583910),(591,77378373745326615895941265),(592,1860047676180676658),(599,1022576860456646808565098930229),(604,1148550411902967904),(607,93700311201179708464488501),(618,864759851623284781),(620,28685426421005134016463806547380510051389053190174),(622,4362502169),(632,14832853088),(633,121510732996704),(635,14832738400),(636,14832345184),(637,121509793472608),(639,130857454321766),(641,7748477227029057238599161948880990),(642,38387305919409498479984711),(644,1153061705292832870),(645,12913288357382577635358),(646,1648378493627318318),(647,122610245099616),(648,140202699612256),(649,122610244640864),(650,140202699579488),(651,122609976205408),(652,140202699120736),(654,141304358903904),(656,77380144785889425058111584),(657,1144036915529629793),(658,1144036915530088606),(659,141304291786849),(661,109964048474176),(662,1153061704621613152),(664,122610379268192),(665,1245236),(666,141302076940384),(667,1148536115969925216),(668,1153043565163184224),(669,999920077515260000),(670,1153043565162791008),(671,9445732885816805687392),(672,141304291393633),(673,1153042464845856864),(675,13422633012),(676,110513871888537),(677,9408924967162623893600),(680,22972247214591635689095172),(685,107598382910851810972770309),(686,105563585749045),(688,77076142299430157857005664),(689,4237577169921632248845041063192876212468162566),(691,195720318050340),(692,517282369375199249126591926659286647021574),(695,131404995551334),(696,1071984267951390759),(697,574459795531526292528644030567),(698,563000534916046884),(699,132506789159014),(700,1071974922304405606),(701,689132115975217175),(704,1144042962843959422),(707,15638012006),(708,16175145062),(709,132507192090726),(711,140203773485158),(714,128657491853511),(715,15385156575656518762546),(716,51344007512726369056915780211176808476),(717,767606847874486693312988381202),(720,14429634655),(731,38388006895662307666591773),(732,1148550411030372527),(734,140203772993638),(736,14093884496543895527471),(737,1648386740300103726),(738,900820541996081253),(739,132507191599206),(742,118210990096486),(743,11363649248705267540013),(745,114852638899389978756218925),(746,106113140949137),(747,77380144776882227078439008),(748,140203303231590),(749,1807979099049630498822),(750,16174669926),(752,9445881501854723326096),(754,14056981989648994025517),(755,13758603397),(758,3894651018610697181061669240414261),(759,105564659490869),(765,1841997538375368710),(770,1837526928123854914),(771,1945622115810689074),(778,8892159406475895406728),(786,5192893615759541298705412865704032),(800,19949268479188367631859716),(802,4686036001857030553645),(803,933445177627932783490850267142),(804,89070979162212),(805,1769972933713297474),(806,10268098612),(807,77380144830929269756911718),(808,247607956756579826726766428164),(809,14499438098204019703812),(810,14647012050793696116740),(811,72844901930778955745534048),(812,14794586003383372529668),(813,8892402610752518905958),(814,32040076413534073833144348),(815,15089733908562725355524),(816,14610393299268996825094),(817,19647258416743740181053460),(818,309517654655852345188011122724),(819,65893320078453872773988488),(820,1085498366510047334),(821,105563317854232),(822,3547417),(823,25234210844),(824,1148550410559864928),(825,29017724957496356041375762),(826,32039744327097051387052036),(827,9445818464105128927276),(828,1837518131762454546),(830,163418362088262686699541282820),(831,3252501),(835,3350807),(836,1153061708313059424),(837,3449113),(838,139651399745662),(839,10293688548984243838994),(840,14020912673430744506413),(841,3350811),(842,31133566534264492118089734),(843,3547421),(844,517250301749810843667092567156061236232198),(845,70730720718601240926290053),(847,3252519),(848,792376832662921319723829747718),(849,20771236195215832207098768447079096348),(850,562167572986611031660386899395931000709126),(851,3969881134529593413537943217472750934731563106),(852,1053963823470313568),(853,77380144776884424826626144),(854,842273746370896019),(855,63141494123108762222466108541636935696),(857,3350833),(859,828762947018973320),(860,864775246866546742),(863,3547445),(864,986406529183252633),(866,3449143),(867,118210990121062),(869,3547447),(870,3383611),(871,3416379),(873,3547451),(874,212945636025510547506212257796),(878,468410099401359392),(880,309516143387739715030239911942),(886,1085496718383169638),(887,63478344428853673239700496770534850605),(888,435579043897361967101744708191226041860102),(889,980563363679120083354256949308),(890,7708078258234492957876059268947974),(891,1878068121400131634),(892,9445818463005349118048),(893,3514711),(894,3252569),(895,77380144781395173561671873),(896,1085496717242605670),(897,591805463265170990919442301031),(903,1071984269093052518),(904,900808995714924616),(905,77380661380291881979986022),(907,3514721),(911,486445941139456068),(912,3449189),(913,117660630319168),(914,3383655),(915,7121271958906030162016),(916,1144003375592931454),(922,89070240825444),(924,115460976030831716743463014),(925,729668911339962396),(926,1860053722890649650),(927,102815948365926),(932,3449209),(933,106114751766686),(934,2924648),(937,864780198695960640),(940,3121505),(941,729666712316706840),(946,1085496718383431782),(950,980563363679120080605477879868),(955,89070240825468),(957,1153043565162668128),(961,1085496715363328102),(963,1085485721185992800),(965,118210990366822),(970,122060220735590),(971,968384433957838950),(973,70124486552012696202944549),(976,1153054010657841248),(977,828750302635278481),(979,14610114065644726231046),(980,8892159406475358306406),(981,9445818464107209531494),(985,8560081978854344818790),(987,8892375593002575192173),(995,106115691405456),(998,846779545088639120),(1000,4237577169921632248848063414657918930960883718),(1002,104465954168934),(1012,130857454297190),(1015,1053962173263609884),(1017,1807988108997664309254),(1028,128657491853412),(1031,8892154899027104694374),(1033,14610114065644726198278),(1035,4686036001307274682413),(1043,14765162565),(1045,2576128490155725788161253572739078),(1046,1148550411701239910),(1048,7707630123940087290869348183679004),(1050,262470491963567748312358699024),(1057,65893984305373307922112576),(1059,262470491963644302907209203716),(1064,140203907276902),(1070,2576175535201395697160257873846278),(1072,7646777936115420112298391967670300),(1073,132504104607902),(1075,62642404869979614944917697846445318150),(1077,11363757329598631878676),(1084,563009334029287484),(1085,51177813408821173941998197388181970950),(1089,11363757329598631878681),(1094,986391133604241540),(1095,132503030833310),(1096,1396149973036736534),(1097,8892199942722308800665),(1099,15385147558008749203476),(1100,163421989087109479419942584324),(1101,14647012061241271173124),(1103,631407757753685665945309585428),(1104,132504440201318),(1105,4686036000204541804589),(1107,869298094726135952),(1109,7121298999745919000700),(1111,109961364119576),(1112,32039854976034099578814468),(1113,104465886814352),(1121,933445177628094913627862564919),(1123,33551713334925124348428332),(1124,140200686117008),(1125,562212439339965416332942950337574932357126),(1126,140200551866512),(1127,122607426191521),(1128,309517654545023244365528997924),(1129,9445818464106941382814),(1131,1153061706769350752),(1132,12819243169),(1133,563007134535999517),(1134,106115691372688),(1135,9445818455306016006240),(1137,83566977835032),(1142,16107372641),(1143,563006585048506404),(1145,11363757354887533731885),(1146,4685765761687045447705),(1151,106114550341728),(1152,3800484178484217094164),(1156,8560194562796574277764),(1157,16174686366),(1158,14362542177),(1159,77380144857966262831390878),(1160,117661166739542),(1161,13422567476),(1164,65893984296366659362726035),(1165,11806479192865823236121),(1166,9445881516149381341359),(1167,968380035106267280),(1168,9445881516150118727776),(1169,3416373),(1170,468407350286786596),(1172,1697925787183579228),(1173,869298094726267024),(1174,563017030879215676),(1175,1711436583984922653),(1177,3449141),(1180,1860069663393112114),(1181,3547457),(1182,1387141674270367764),(1183,3481957),(1184,4686036001307274739757),(1186,3383607),(1187,19647332235249081842401302),(1188,3416445),(1189,3121473),(1190,4686035998006323896349),(1191,7932928709694793654420),(1192,1387177408666705940),(1193,3121461),(1196,3375208),(1197,572014331240570918),(1198,1648386740300103743),(1199,106114550341785),(1200,8892235963821135560743),(1201,869299743993569428),(1202,132506923229286),(1203,11363649245956354228269),(1204,11363757354887399489581),(1205,8892235968219853389982),(1206,66494720562983088825933860),(1207,14362935448),(1208,9445818439365110784153),(1209,8560118007651565338782),(1210,139651399532641),(1211,1153027620230865041),(1212,9445881516147971702928),(1213,14362312801),(1214,999920078253711519),(1215,1071986469458403503),(1216,4888568327327072827818845402079356),(1217,100065961246871),(1218,3383679),(1220,1445689568937787414),(1222,1720444882952609847),(1223,1387141124380196893),(1224,9445818464106941382849),(1226,13422788633),(1227,108312969625746),(1228,725163659357847616),(1230,128657491828933),(1231,56631627382820),(1233,25233776741),(1234,101715093749812),(1235,109963377836086),(1236,66497856896837970941870227),(1237,4685765761137155276832),(1238,11878793260),(1241,1720444884026351671),(1242,933444572279579254039859404806),(1243,1085498365368909926),(1244,1085478024269332576),(1245,9445818454209255964768),(1246,8560118009301235204228),(1247,3416421),(1248,8892272001965815717984),(1251,1396185707433091094),(1254,16107765857),(1257,465518653890705178656339263620),(1258,1396149973036736550),(1261,1387138925356941332),(1263,1860104852127309879),(1264,101167352012950),(1265,1711436584052023349),(1266,14020097521898190503981),(1267,968384431072108646),(1268,1396198901304172582),(1269,1711436585059000380),(1271,122060220588179),(1272,2398355981898612973593),(1273,1085473624947957913),(1274,11543257149),(1275,1144042963044900990),(1278,572025879401398332),(1279,1044936280432205960),(1282,1338799979950018800216235059494916),(1288,7221003337553885376090680167538786),(1289,1711436585125765173),(1293,132501755527270),(1294,14362312729),(1295,846779546565075101),(1296,2287666511357753344020),(1297,1711436584052031539),(1298,1807988108997865750534),(1300,9445881516150992011439),(1302,13422788705),(1303,94905362591999278646181930),(1304,855786744947318931),(1305,1058450378654703789),(1307,1711437685778645052),(1308,1085478024068391014),(1309,131952268222613),(1310,1603340847884836900),(1312,1396207697866973237),(1314,4612149944718035689517),(1315,14020363260116339490876),(1316,968384433085030501),(1317,563006585048571949),(1320,1053962173263970376),(1321,4612140932570844381229),(1322,51512290791498002953266171611848302642),(1323,120959769190533),(1325,3137845),(1330,11806488200064943972400),(1332,93394131737694472273100836),(1334,170427993702407),(1338,1612349146718330947),(1340,118210990366873),(1343,837769594772398143),(1347,1612349146651205702),(1349,468407350152544276),(1351,11363757329598632009764),(1353,7121294495598011400220),(1354,1711436585125814331),(1355,1387141124380139545),(1356,1396146124611698710),(1357,1387144423317872660),(1358,77380144853462115059105968),(1364,109961968525449),(1369,1720444885033271358),(1370,26296424243129542303260697),(1376,1144003374653358099),(1380,14899929111),(1383,131949784834093),(1385,828750302635262097),(1392,633898146455031147735736197296),(1394,905324690909896854),(1395,121510733471942),(1398,104465954169007),(1400,16107765865),(1401,1396220897979195442),(1402,9445602263833278415001),(1406,1396170314471628838),(1408,206715501715493),(1412,7121298999746791473305),(1413,1711437685778513980),(1414,105565599014965),(1416,2398355985748178935833),(1421,14765555733),(1422,837755300986986549),(1424,7121298999747462693024),(1425,1153061708514549950),(1426,1058450378587480221),(1427,905324690909896852),(1435,716157013416116371),(1436,855787295844180131),(1445,8117414164280642871429),(1448,117658213384217),(1449,1153061707037991102),(1453,70729687574825176061419653),(1458,544751651628574076001489231925),(1459,124524045456307010006327346),(1460,7047484989758218879109),(1461,8043748790673033355410),(1463,7121285486199130292377),(1465,102816619536547),(1467,93697912953314442981335090),(1471,117659959255191),(1475,1819515279467397166),(1476,2875675),(1477,1053962173263904832),(1478,128657491853364),(1480,1053962173263822902),(1483,1391648023146627120),(1485,14093884496543291547707),(1486,227057338966066),(1491,1860088912900251715),(1496,905319193217540233),(1497,128657491853436),(1501,1396149973305188374),(1504,141295700705376),(1513,1720506457818873950),(1518,14093884496544365551703),(1520,77378373727307819138678941),(1524,58493130969887786238063657035741003806),(1525,115463853326514027334344751),(1528,11437553318590417379350),(1531,72846488485888830138253452),(1533,11806353092076122857503),(1535,15237762763203378167878),(1537,4612127416274806808596),(1538,1053962173263577112),(1540,11806479192865823391789),(1541,15385471825980966084706),(1542,38388006945207401595723808),(1553,1711436584387829820),(1554,869295893689606294),(1556,15385071003414905503812),(1557,65969186582489334403057685925934080006),(1560,767592948843667946359604264982),(1562,1711436585058664493),(1563,1387141674270367780),(1565,9445818464105330712752),(1569,9445602263833278390425),(1576,91882088771732427979923472),(1577,119989614136321549866778630),(1579,881506399096678750456002289700),(1582,11806353092075653038109),(1583,982944340424173133789904551940),(1584,13208337187768711389231),(1585,14020097521898190544941),(1586,3539048),(1590,828749752879448200),(1592,77380144830929271703249072),(1596,824246703410585736),(1599,140200082071727),(1600,8560194579841018003609),(1602,1720444885033402462),(1607,66498963701488990584733843),(1610,102816686727343),(1611,8080520683829603762316),(1613,869297544769233062),(1616,869298640253190172),(1617,64684320570944889342279825),(1618,1603340847951945795),(1620,1058449279075852442),(1622,628940037776913478527738871934),(1623,1085497816955330684),(1625,14020088501504527933500),(1626,1144014367621652543),(1633,8670825501939333456026),(1640,11437553318590417379366),(1646,7379400247656378327068),(1647,56826413320329801267052684),(1648,1720444882952659003),(1658,6789181033131055235208),(1660,72543666586538431497871508),(1661,9371810785588483047585),(1664,968375087236587668),(1665,8043699253277296402579),(1667,16107880545),(1670,8560194582589058646149),(1673,864780199165861952),(1675,117660629868608),(1679,11806479210458210877469),(1680,227057674510386),(1682,124829523547186384442155061),(1683,6936818041063988297868),(1684,4362575901),(1687,1387141674135920659),(1692,13422633063),(1694,995398333597196435),(1700,60453559790625153881505924),(1701,120959702040717),(1707,112713432015001),(1708,4685765761137155219481),(1716,851283137400242204),(1718,851283138406875164),(1720,519972560624343503476501620839113801875486),(1723,65969186582499912540895320075426480134),(1725,8762597706001829352324231034552380),(1727,70729687561298432180314140),(1731,117660629598233),(1734,102266795630643),(1742,563000534916046868),(1743,4612122903329330618397),(1744,4868241347650213009140000257802373),(1745,905318643394576517),(1748,11806479192865353621549),(1749,11806353092075317469213),(1750,16107880473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2292856 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf940c2806d11b9 0xf1400889ad06fa 0x1b4436289c680eb 0xe140988341022a) (w 0xdf41f2885302fe 0x5a400889ad00ea 0xf1400c830106ba 0x241430581070fae)) (q (w 0x1bc29381df09f2 0xb1203ac05301a2 0x33e4429801105fe 0x1d443683790486) (w 0x13e40ef805301a2 0x14e03789050a4e 0x5a400889ad17c1 0x1bc1e2890503be))) (q (q (w 0x64029809310da 0x240c08387d70992 0x239200cc1cf106e 0x7e43ea40538d8e) (w 0x1be1998af10836 0x643fc835b106d 0x2a2c2b289b280eb 0x239426588bd0b9a)) (q (w 0x10044e38ab501de 0x1ad44c28945072e 0x643fc835b0626 0x2392049c86d060e) (w 0x132c26288bd0112 0x24c48281cf08f2 0x10d417583808113 0x227c233409388f2)))) (q (q (q (w 0x277c14440938126 0x271c0778ae5117a 0xce40f28093120a 0x1ad44a280890fae) (w 0xd6c18381cf0626 0x22643680190ff2 0x58c273815b06ed 0xfb446489050286)) (q (w 0x2c41c0827d05d6 0x175443688a50f5a 0xce41e989030e4e 0x1fe406b87d703ca) (w 0x73c04480d10032 0xd040ad8b0a8127 0x271c36186cf1292 0x24c23c8905072e))) (q (q (w 0x1c9c07789030c22 0x34406b87d70672 0x643fc835b0112 0x20dc4368307039e) (w 0x21b41808a8a8113 0x1fe441b80d700de 0x1d400387d70032 0x21b40e7808910a6)) (q (w 0x1bc3638d0680df 0x1bc476806f139a 0x106c46d890280eb 0x1bc43680190ff2) (w 0x235c6d6406f80ea 0x11bc567813880eb 0xe9403a4089841e 0x2214264890508f2))))) (q (q (q (q (w 0x1d603788370006 0x1d1c15284e7112d 0x1b8418285ab0b4e 0x1d40d889fd0c12) (w 0x20dc06b83730112 0x1eb448188f70836 0x1d600c87f9114a 0x22943d681b111ed)) (q (w 0x22600c87f906e6 0x2214003885305fe 0x24e03a87d70006 0x16b414189ad0ac1) (w 0x24c48283a511ee 0x643fc88a50f5a 0xc442833900de 0x20dc20d80750fae))) (q (q (w 0x24c23c89048163 0x1eb447b841b0506 0x221400c87f9114a 0x4406588370006) (w 0xc442833900de 0x24e03a87d7106e 0x1eb41b988670c11 0x643fc8093114a)) (q (w 0x221400388530162 0x1d43eb88370006 0xf4a03ac9030836 0x19423f873f1476) (w 0x2b3c57885550022 0x1bc00c87f911ee 0x214c17f833900ea 0x2240018885000e)))) (q (q (q (w 0x2214003885305fe 0x1943cd40938006 0x221419c88f715e2 0x1afc188857d0006) (w 0xdcc0498a370ec6 0xbfc04480190ff2 0xc442800710a6 0x142410d4089920a)) (q (w 0x14c45e409388f2 0x24c03a84c70982 0xce44818089074a 0x1d40378003110a) (w 0x12fc2e64053906e 0x22f44728945082a 0x132c262857d0d6a 0x35c1b98047127a))) (q (q (w 0x240c00c87f9106e 0x7dc442826110a6 0x14c3eb806f00ea 0x14e1bd80108033) (w 0x42037c37d0021 0x85c008407585de 0x24e10c80108113 0x42058c2a30021)) (q (w 0x16cc00841078b6a 0x4e613e8380822b 0x420a1c2b10021 0x1dc008407180e2) (w 0x1e603c801080ef 0x420adc2af0021 0x9f403f4169855a 0x7de175801080ff)))))) (q (q (q (q (q (w 0x420fcc26d0021 0x9f42dd407380e6 0x8661538010842f 0x4210dc26f0021) (w 0x1ac008422184ce 0x1b6036801080d7 0x42121c27d1379 0x28cc008426793a6)) (q (w 0x9b6447801084d3 0x42137cb6f0021 0x1d2c008427196e6 0xa06584801084eb) (w 0x42141c9190021 0xa3400842899086 0xa8e59c8010851b 0x42152ccad0021))) (q (q (w 0x32bc00842a79422 0xabe2408010855b 0x17ba158c3d70021 0x340c00842c384fa) (w 0xbae67a8010858b 0x42177c27d13e9 0x32a400842f79a92 0xc864b98010861f)) (q (w 0x4219dcd3d0021 0x3684008433d9a4e 0xdee4c0801086ef 0x421bec27d0919) (w 0xa6c00843818886 0xf5e13e8a468537 0x420b9c1730021 0x1eac00843db9696)))) (q (q (q (w 0xf8e3c1801087c3 0x42221c73f0021 0x2c9400844558f66 0x65e0cb801088b3) (w 0x4217ec2fd0021 0x534008413b8276 0x32e0658010829b 0x42237cc8f0021)) (q (w 0xbc400844819b46 0x122e487801085e3 0x42033c27d00cd 0x20400841e383c6) (w 0xb0616080108103 0x42092c27d0249 0xd0c008415d82ba 0xd0e2f6801084fb))) (q (q (w 0x11ba008c2f30021 0x4343ad42f380c2 0x1fc2086c015001a 0x432246c7eb0986) (w 0xe642b5410d802e 0x1ccc33e84110856 0xc0c060889b04ca 0xc6418883f3004a)) (q (w 0x24ec5258925133e 0x1c9402287510d7e 0xd9c4f585450e8a 0x15fc30487471292) (w 0x2574111856a8183 0x31840528c508447 0x88c132c3cb00aa 0x194c35887330d3a))))) (q (q (q (q (w 0x1d4449d83051136 0x18243a28725008a 0x82c10985450afe 0x24ec2a282648733) (w 0x9962bf86090ea2 0x189c49684570615 0x1d1c4df85450ab2 0x95a208c57f0c12)) (q (w 0x86c0b4442b8ae6 0x212a25fc26d022a 0x3d41b04507803e 0xd861b58c2a81eb) (w 0x14263b68cb30615 0xbfc6c68a9307e1 0x16fc2b8454d878a 0x25246bb85088ac3))) (q (q (w 0x17941e345739246 0xe3c1c682ff0fe6 0x248c69785728b67 0x25242ab86208ae7) (w 0x2a2c3a384250c02 0x15fc0608609008e 0x1e1c45687b511f6 0x44c34684c511d2)) (q (w 0x13242498889120e 0xac44d483fa8b6b 0x218443882a500a6 0x30425386090812) (w 0x23ec27c857f1496 0x16d406880d70ffa 0x22b424989071112 0x44c34684c90f0e)))) (q (q (q (w 0x1a9a2dac4c511d2 0x143c3a382d7137e 0x129c30486dd04e6 0x13e444489bb0a72) (w 0x34406b87fd085e 0x15142bf85b5091e 0x132426288e90f0e 0xe622ddc1130d1a)) (q (w 0x2524444831913d6 0x1d443a3842f0d7e 0x18240238a8b0ffa 0x23ec2bf88ad0456) (w 0x132426288e90f0e 0x16ec1ccc1130d1a 0xf52217c90711f6 0x17722ddc6bf137e))) (q (q (w 0x14f447f84b70136 0x179624984f10a1e 0x17b60ef806f0309 0x20ec2178193120d) (w 0x6660cc850a885f 0xe622f7c58b0521 0x10bc41d81930232 0x5cc4af4399920e)) (q (w 0x186e58e8371085f 0x1fc233dc3511126 0x3bc1258ab30b42 0xe141d2831f0326) (w 0x1d144c289450a9a 0x186c13783f10cde 0xf141a88b1d06e2 0xcaa125c67b06e6))))))) (q (q (q (q (q (q (w 0x132447f426f8666 0xfc624985d68657 0x99a2d0c0750df1 0x257c061810f00b2) (w 0xce40fb828103c2 0x786125855c821f 0x171c31683850481 0x2422125c60b0b7e)) (q (w 0x161c032828b13ce 0x185c1c581f484cf 0xa2e268862a83eb 0xb7a1a9c1f506a5) (w 0x175e34f8c53044a 0x2c2c286828b0429 0x2614305840301e2 0x8563a389490e8a))) (q (q (w 0x8543fe83b504b1 0x25243fd89eb0ae6 0x1ccc109820b0e8e 0x1d4435f8d2f18a6) (w 0x94419b87b90cde 0x8143fc858900ea 0x8563f387750462 0x1fe412c85d70a11)) (q (w 0x1fd41c2838d0416 0x1dd4461803d0ffa 0x25243a289450fce 0x1d4435f893d0e8e) (w 0xa2e3ef87e50cde 0x21443f183230ff9 0xa2c3f087f9042a 0x1f9c3fd855d0fea)))) (q (q (q (w 0xa2e3f287df0cde 0x1fea2b9c5550fe9 0x19bc3a3894901e2 0xa2c2b987e50fbe) (w 0xb7c62985088baf 0x20b4389821d0a3a 0xc4c10a87e10bb2 0x188450986010fc6)) (q (w 0x1fac03a87fb0aba 0x1f9c3ba85850ff2 0x1d4435f8745128a 0x1f7c33787471292) (w 0xa2c2b9857d0fca 0x8563fa85d70ffa 0x3444df882718ad 0xc4451184e30632))) (q (q (w 0x1d1c4a487510d7e 0x2f74192428b8cde 0x13fc3f885bf0c56 0x2144118878b0ffa) (w 0xa2c2be85850fd6 0x1f843fc862108b6 0xc4461b86011446 0x1fd43fd855d13d6)) (q (w 0x1d144c287e7042a 0x1d1c4a487510d7e 0x1fd210ac7df0cde 0x1d4435f87fb0d22) (w 0x1f7c33787471292 0x1faa10ac2150517 0xd8421d43258986 0x1fc20e3c1c70ae7))))) (q (q (q (q (w 0x1c40a145d78982 0x52404e82830276 0xd1c1a480c3029e 0x2acc26888c680e3) (w 0x52651b860b0c5a 0x53e49685570849 0xc6454586010eea 0x1f9c33787510d7e)) (q (w 0x15fc3f28367008e 0xc92212c2150fea 0x10943dc802f031e 0x9941ee8385081e) (w 0x1fe435886f30d3a 0xc141098c530ca6 0x27ac3f086010606 0xd9c0238a8b0632))) (q (q (w 0x15142bf87e70eea 0x1d1439287f5042a 0x1d1c4a487510d7e 0x1fec017c7e50cde) (w 0xc340d3432581a2 0x188c27184d30dee 0x1fd410a85450c1e 0xd9c33787471292)) (q (w 0x12320d3c02f0fca 0x14741c288d70b42 0x1acc3fe80c104ca 0x1fe432e86051616) (w 0x8543f385a50b56 0xd9c4f587450e4a 0x1f9433787471292 0xc943fd81a70fea)))) (q (q (q (w 0x115c32e40c18fbe 0x69c06085590c4e 0x8542a2857f0fce 0xd9c4f58325137e) (w 0x19bc3a389490ff6 0x3063fa87e50fbe 0x15142bf88270ab1 0x19bc3a389bf042a)) (q (w 0x232c1ea41a78fea 0x69c30c84c707bb 0x1d1410a857f09c6 0x14244df87510d7e) (w 0x19bc3a387f51292 0x1f941b387750fce 0x9940118222834f 0x2c2c51183110416))) (q (q (w 0x192c3598731034e 0x308c659869f0c0a 0xbc4f580c10a12 0x252419287fb06ce) (w 0x1d443a387250d7e 0x1f9c3ef866f0e8a 0x8542a2857f0fca 0x16b43fd402f8fea)) (q (w 0x1f7a060c02f0fea 0xbc3fa821504f6 0x2acc3fe402f8182 0x26140178385074a) (w 0x26a060c66f0e8a 0xba045c2f50116 0x31fc12041a785f2 0xbc0d383ab0666)))))) (q (q (q (q (q (w 0x1fc41648cdc834f 0x16fc20c8a870116 0x1c942dc863d11fe 0x190c3fa866f0e8a) (w 0x1bfc0f5408b805e 0x7ae321848f123a 0x1ee4045851516a1 0x22e01782f908ce)) (q (w 0x3ca10ac3390f45 0xc7c0778215025a 0x23243f188ff060e 0x22c1c283a5075a) (w 0x251401781a70fc2 0x108a045c66f0e8a 0x1bb43f740f38b1a 0xbc17c858902de))) (q (q (w 0x69e04d84bc825b 0x146c31a80f3025a 0xc1c18e821d0976 0x23241d587e30fc2) (w 0x1d144a28385074a 0xbc17c86430cde 0x4b607781a681e7 0x28a421980630139)) (q (w 0x69e2c6899d090e 0x4b420c858902dd 0x146c28f87ef034e 0x3bc0798b2305f2) (w 0x3bc25d802f0c86 0x4b6263808a81e7 0xeac3f18bbb0fc1 0x25140178385074a)))) (q (q (q (w 0x1782111c66f0e8a 0x1fbc0d38097011e 0x88c3f58b2316a6 0xbc32180f3025a) (w 0x1422045c08b0bae 0x184431080f39196 0x69e1ae812d8542 0xa8450985550361)) (q (w 0x1f7c111c35d0602 0x25243fa808b0ffa 0x19bc3a886bf0e8e 0x9963fd87750fce) (w 0xd4423689e50ff5 0x19bc3a38949005e 0x1f8c04587fd0fea 0x31c2cb42a184ca))) (q (q (w 0x78430e87b90d5e 0x1f9c0c3869908be 0x15343fa87471292 0x21c21d85fb1122) (w 0x182c4c283850c5a 0x1fec06080510eea 0xe7c3f0808b0ffa 0x27c3378745128a)) (q (w 0x9943f1802f0f8e 0x124c0f388de80a3 0x1f1c060850100a2 0x1fec13287e3005e) (w 0x1534066826e80a3 0x81404983110e76 0x19bc3a886bf005e 0x1f7c02882a30692))))) (q (q (q (q (w 0x9943f1828b0542 0x1dc6bf809c810f 0x50c038873b00d6 0xbc0b98485010e) (w 0xd1c10d82a30692 0x1f8c14587df00a2 0x182c31085a504ca 0x22c3fe82a10ff6)) (q (w 0x1ae33787471292 0x4624988ff0021 0x4403581e104d5 0xa2c0b987df00a2) (w 0xbc13287e30ff6 0x224407782148023 0xbe1c287c707be 0x62008c0110ff1))) (q (q (w 0x42028c57f0832 0xd5c4dd406b83be 0x1f6c1cc801880e3 0x4a402f823e80ef) (w 0xca043c1d1025e 0x42019c857052e 0x39c593408b89f2 0x23ec115801103b2)) (q (w 0x241c42b83370066 0x215a019c0771076 0xce03b803301ca 0x23a42c286c71181) (w 0x64c2608a4b0712 0x2b02060c8fb1076 0x82c438867d0562 0x2494545825b0426)))) (q (q (q (w 0x64c17f88ad0f6a 0xcc41d822b0022 0x27dc0308580818f 0x644438805307c6) (w 0x355c063857f0032 0x39c26388c10902 0x4408988ad0f6a 0xcc41d88fb0456)) (q (w 0x2c9c4ba40618182 0x184444833903ae 0x23ec115801101ce 0x19e2030c9071076) (w 0x151407b8c030d0e 0xba409b8133018a 0x184404483c30682 0x4409c87290a2e))) (q (q (w 0x39c07084bb10e2 0x4a447487c701a2 0x874261803116d2 0x1b3444889d501de) (w 0xbfc18d86b5128a 0x64c03081130066 0xe1419c883b120e 0x4dc33c40c19182)) (q (w 0x151426183410dee 0xf0c36182e90d9e 0x3bc0d5865f1122 0x21c409480d50c22) (w 0x84c10580d10022 0x24f403780cb040a 0x1ed406088f30622 0xcc17f831b115a)))))))) (q (q (q (q (q (q (q (w 0x230441d89070326 0xbe41f6838507de 0x23ea060c8fb0672 0xa92062c6090b0a) (w 0x1194008887109f2 0x1ed42c2822b11e6 0x64c49e80d1115a 0x23ec063c83b0066)) (q (w 0x222406287510d7e 0x230448380610182 0x6b425281268183 0x150c26d8ae11216) (w 0x163424789b9000a 0x30603080c100ca 0x764008822b11f5 0x20ec48380610182))) (q (q (w 0x1d452a40c18032 0x24f44b4820501a2 0x1d444a286bf0622 0x2342062c2ff0e8a) (w 0x13e4152820f0b5a 0x15fc15e887101ce 0x22241ff80c50c12 0x64249858d1372)) (q (w 0x64c45687b500ca 0x304115801103b2 0x184019883b120e 0x124c06388888067) (w 0x18243a880190d7e 0x76401988c10b0a 0x241c030822b0022 0x1dc47d80c11076)))) (q (q (q (w 0x18603780108067 0x4203bc0eb06ed 0x13ac25380c181ce 0x31e1ff80c589c6) (w 0xff207bc2770021 0x2dfc1a6413380b2 0x17c0648ca2830f 0x7660ec80108327)) (q (w 0x105413386c10d35 0x786032858d0e02 0xca10ac6250dfd 0x6d4100422b9242) (w 0x1b5c6d483cd1236 0xdb436189451292 0x8fe24783588403 0xbca132c8630cad))) (q (q (w 0x24c19e426b8676 0x207c26a883884df 0x4ec04982a88517 0x4341fe818e852f) (w 0xa8600b800d002a 0x2bd2152c3351a01 0x172c4bf42bd83ca 0x20242c28a508593)) (q (w 0xbce0e8894e85d3 0xb9c48585170a41 0x15bc12b43258df2 0x123c0c780650bf2) (w 0x123c2fc42578b12 0x15f42bf864e866b 0xcf626188e08677 0x18f21abc51312f9))))) (q (q (q (q (w 0x23921acc519077a 0x25bc26484c503d6 0x132427881eb8226 0x14442a588e486ef) (w 0x13144b784c903d6 0x14dc0f5c3770226 0x163c34443778992 0x23fc2de863c8733)) (q (w 0x11e43bd853d1192 0x13c427b8a50877b 0xbd404d8399077a 0x11e40f5851506ee) (w 0x14ca0f5c4cb0992 0x984422437786e6 0x2a5c06b885f127a 0x1afc08983770a66))) (q (q (w 0xf821bbc4cb0ec6 0x259457843998b16 0x11521dec6091a72 0x113c29d84a71552) (w 0x2741578495081a 0x1774299890b10ba 0x12ec4f781a510ee 0x13c428784e10bca)) (q (w 0x1f244458793088e 0x26145b344159172 0x10963058b9b0602 0xbdc1c2820513e1) (w 0x3b40a884a7069e 0x2c0fc82b10022 0x217427b84470026 0x22e444581130a66)))) (q (q (q (w 0x11120a8c7930992 0x4406885e708de 0x1afc4a486f50632 0xd9c223876f0ed2) (w 0x1d442dd874685ef 0x15f4223c609088b 0xbdc31585bf0bea 0x217408383670c16)) (q (w 0x15f40a7858885ef 0x2c04078414f86ce 0x1da43b589490e92 0x53c2fa85bf0c56) (w 0x217c244815105ee 0x109445e826d020e 0x1e4c1b3885d11ea 0x140445c84f71116))) (q (q (w 0x1454019860b0a2e 0x14cc264811312de 0x247a0a7c8bf0226 0x11c42282f78666) (w 0x79c008833b01ae 0x150c43181df11fe 0x22f4244849303a6 0x9240c241d39172)) (q (w 0x217c0ef80790562 0xdcc1ae83710022 0x14cc27b81d306a2 0x44c4b784c9117e) (w 0x1e4c42e853283a7 0x22e40e988771116 0x5441fe42498226 0x211442f84b713de)))))) (q (q (q (q (q (w 0x102c29988f51ab2 0x2ac124810708e2 0x14ec0cf81e9016a 0x13dc01988bd0912) (w 0x25bc0a784bb0992 0x21dc008836d0226 0x19c445e415183a6 0x5440cfc2f50136)) (q (w 0x546089896f0992 0x217c10182051355 0x26c15882330442 0x21144f784b707fa) (w 0x6cc139885d11ea 0x1e8429d851d0b6a 0x14cc1b388bd0912 0x222c3c981510bce))) (q (q (w 0x25bc26488b909ee 0x74c43b814f0226 0x2dac1a7414f917e 0x217c22c821b1462) (w 0x18bc4a88691070a 0x1d1c4c286bf1292 0x182c1de87450ea2 0x1454287803314a2)) (q (w 0x22fc0a784c90a02 0x44c29988b912de 0x259445e415181a2 0x27ac276884683a7) (w 0x252444b820b1a5e 0x1d443a389b50d7e 0x242c129420386e6 0x80c304857d0b8a)))) (q (q (q (w 0x22f40e98a51099e 0xd401480eb0022 0x42c388809b0036 0x54425d89ef096e) (w 0x53c445879301a2 0x14cc45c896f117e 0x171412940298226 0x80c13686090afa)) (q (w 0x22f43388033062a 0x1324445879301ae 0x74e45f811312de 0x1b342f681ff10ed) (w 0x19c40198b671146 0x217c180835d117a 0x26c0e98011028e 0x12ec25b8131034a))) (q (q (w 0x1324267850f09c2 0x14cc45c896f117e 0x6c23483ff0226 0x53c206802d0072) (w 0x12fa016c029094e 0x217c45e8053143e 0x1d1c35f89490446 0x1e4c1de83150ea2)) (q (w 0x14cc45c88bf1116 0xe423483ff0226 0x294401484a7081a 0x22f201cc14f005a) (w 0x44c4b784c90972 0xdcc4978202834b 0x1d1c008894901ae 0x69401983bd0072))))) (q (q (q (q (w 0x103400d802d14a2 0x14cc45c8029094e 0x22fc0a7888b0f26 0xac442f401b8226) (w 0x1afc4a489510d22 0x2942014c7510e8e 0xef445e857d082a 0x26c11a80290c12)) (q (w 0x3440a880ed096e 0x53c264840d094e 0x2c009811312de 0x14cc45c88bf0036) (w 0x67c019400b8226 0x44c4b784c90016 0x14cc1b38b108017 0x13845288497070a))) (q (q (w 0x12ec43b809b1306 0x13240f5851505ea 0x269c45f814f12de 0x23d2009c1130016) (w 0xb14388401b86ce 0x77c13e82b107b6 0xd741b8801110be 0x129a014c35106e6)) (q (w 0x12c206871101c6 0x16942f7402d86f2 0x11c51b857d15e2 0xa400880d706ee) (w 0x4c019801b10ee 0x22fc089800b134e 0x22e201cc4c9029e 0x12e17f89df16ce)))) (q (q (q (w 0xac4076c8a31171 0x294417f8039005a 0xa4025885f08a6 0x4c019801b10ee) (w 0x44c4b788bf134e 0xb60a784c90016 0x1e4c45c8d390361 0xa401680399116)) (q (w 0x132417f801b10ee 0x44c00589a7029e 0x14cc45f80130066 0x252c48d400b8226) (w 0x4e1b683911616 0x1d7442287490779 0x441b68b0b0026 0x53c2788a5109f2))) (q (q (w 0x132445f800b09c6 0x4c0d280328027 0x2c0a784f114a2 0xef442240138992) (w 0x1d8c3a386bf10d6 0x35c1b98b0b112e 0x21dc0f580330a66 0x13e452880110026)) (q (w 0x22fc00584e309e2 0x2e08984c9029e 0x4e00580070f91 0xbfc1ae832f12a1) (w 0x252434888b88053 0xbfc0d888b8805b 0x1e4c4458013108a 0x1f1c0738ad28097))))))) (q (q (q (q (q (q (w 0xdcc00881d70702 0xa442f846d0096 0x4c4228339005a 0x251436689850d7e) (w 0x18243a287510e8e 0x2c3e4888b0f26 0x3410d82968027 0x179c0398cdf192e)) (q (w 0xac407381970e22 0xd74008885f03ae 0xa6414835106e6 0x2bc417c833902b9) (w 0xaac3e3402d8afa 0x15f401c810f0672 0xbfc188820508da 0x75c0cb404b8f92))) (q (q (w 0x24f406887110096 0xb623687c9005a 0xb417f80390885 0x1e4c11188b8805b) (w 0x1a943ab40399116 0x1e4c016885f0072 0xbfc188893d1116 0x12b42b284d8805b)) (q (w 0x65415f89b3131a 0xe61cb89c70802 0x11b4178802f0501 0xce417f803910be) (w 0x66c612404b83ee 0x130400888b500de 0x1b344a2804b04ee 0x24cc3ae86b5130a)))) (q (q (q (w 0x1f2419c8013005a 0x75c07b404b8016 0x24cc3ae804b03ca 0x2c3e48029005a) (w 0x3b2009c8290026 0x4e414801305fe 0x42014c4f50021 0x13e4585802d86da)) (q (w 0x1e45fb404b89c6 0x1c2037c40709fa 0x61400840718926 0x3b65bf812681cf) (w 0x1ad4095894513d1 0x20cc1218a8f006a 0x16341bf821d040a 0x213c19c82f905c2))) (q (q (w 0x23da07bc065000e 0x43e01984350c86 0xbe462184c70925 0x53e2a488b911ee) (w 0x11fc0a8c4930579 0x23dc17c837f040a 0x20cc08782ff0672 0x53c0088007109e)) (q (w 0x53e17c8150821f 0x43c45c84c711ee 0x54628a8032821f 0x163453a87b71949) (w 0x1d1c39289bf00ea 0x292c2bf86090e8a 0x22544528787091e 0x13442b58d7082bb))))) (q (q (q (q (w 0x2c2c31583950c82 0x182c201801b0c5a 0x17d428e85bf0066 0x57403a858d0b42) (w 0x82c109820f098a 0x1694265800b091e 0x1c942a985a70b56 0x1d1c4a48745130a)) (q (w 0x18243a886bf1a5e 0x10420c2c3670aaa 0x252406980451aee 0x1d1c54587250d7e) (w 0x182430087450ea2 0xd9c2bf8545125a 0x65e15d850c81a7 0x1b542af830d0235))) (q (q (w 0x66e17f83030aa2 0x84c06c8025004d 0x28c05080258336 0xe54330881307a2) (w 0x10fc0cb862d0726 0x9e3998d2f086e 0x18ac28684390049 0x198420280a30142)) (q (w 0x2c11f8033072a 0x16144c287210992 0x73c3ab875d0ec2 0xf143008621125a) (w 0x19b4399870d01a6 0xb5c1e686bf1a5e 0xd9c49d881307a2 0x182c39e8b66804b)))) (q (q (q (w 0x73c264825881b3 0x197c33c80d90066 0x94188800f0416 0x1afc69780d3078a) (w 0x24ec40983cd070a 0x153c496400f86ce 0x9630185fd0622 0xdf20cdc7870f39)) (q (w 0x8fc03a890b06b2 0x362028c0510a3a 0xe4c00784d7004e 0x1d84069862d0c56) (w 0x19b449d8757130a 0x34bc6bb875d0e42 0x18843b186bf004a 0x10fc007402786ce))) (q (q (w 0xcc01382bb0a1a 0x35dc01280510e66 0x1d8c49d86bf1a5e 0x66c1b38621125a) (w 0x34c26284cb0016 0xed4588884a801f 0x19c412c8865070a 0x3c30586110066)) (q (w 0xc0698367098a 0xbb4022400f8992 0x960cd857f0a8a 0x18ac16b823f0065) (w 0x15fc0cb84d107a2 0x1ccc185843d0232 0xc6418883d51446 0x26fc4a48d2f1aee)))))) (q (q (q (q (q (w 0x1d1c4c2893b0d7e 0x16ac1b387450ea2 0x73c01281850b4e 0x132c00583c5001e) (w 0x432013c4c9098a 0xb5c2fa858b00de 0x46400884cf07a2 0x35dc18c887b087a)) (q (w 0x44c49d86bf1a5e 0x16ac2d685a506ce 0x940c2848f0b4e 0x2c1e2800f039e) (w 0x15f426484c50996 0x9601386090afe 0x8fc2fa8bd30065 0x13446b8406f891e))) (q (q (w 0x35ec585806f072a 0x14403a80330c16 0x15fc01287630ede 0x123c01386090afa) (w 0x16b42d585a7039e 0x1314005800f0b4a 0xd9c1e284c90996 0x13140ae800a801f)) (q (w 0x3e264800f0996 0x16c2012c5730fe5 0xca013c437087e 0x86c2d140518a3a) (w 0x1ee264807a80df 0xc7457e855b0611 0xadc0f9889881a7 0x29405e80210316)))) (q (q (q (w 0x24f461b889113aa 0x1afc3658a65079a 0x1bba05ec3911276 0xbfc4ea849b0aca) (w 0x57630583910c5a 0x57429482010cb9 0x116c0a4859309a2 0x3c4311862d1566)) (q (w 0xe4405e87630ede 0x13040c7415d8c16 0x246c0db81c6830b 0x1d144c280550292) (w 0x188c3a886bf1276 0x182c30487471292 0x9c0dd84ee8293 0xd84383872b0dba))) (q (q (w 0xe543308475004a 0x116c3a886bf0292 0x18243a389490c46 0x10f2012c60b125a) (w 0x2acc1b0862309a2 0x1b644c289231292 0x16a42d7860b0dae 0xee049803a804f)) (q (w 0x52607780d11441 0x28120c5c0530021 0x84103838d01aa 0x65e62f828e8043) (w 0x252436b8c230ad1 0xa7a0cdc6c3128a 0x45c19f876304fe 0xe1c18386a1089a))))) (q (q (q (q (w 0xadc0dc41178c22 0xc720cfca6d063a 0x2a643c041a5870e 0x174a020c0410086) (w 0x83c1b88a8f12a6 0x74e2448c708373 0x77e06d80d5108d 0x7ae1bd845916b5)) (q (w 0x7ce07580e30eed 0xf6c0ce826f0139 0x9ac3bb80730306 0x1da0ffc2b103e6) (w 0xd145d981eb051a 0x1ddc0398c970436 0xa5c15881f304d6 0x7fc05780b7016a))) (q (q (w 0x1cc1ed8183033a 0xd440f9826b0eee 0xf1458682b106ce 0x1de1b183650022) (w 0x9ac3bb8073052d 0x441a882b103e6 0xd9403b847b0436 0xd8c1e28b0d06ce)) (q (w 0x5ec4668cfa815f 0x23c0a08a1f0696 0x11ec10d80af012e 0x9ac3bb807300ee) (w 0xac41b3835103e6 0x441b183c5161a 0x13c45d9407786ca 0x12e428e854b0f42)))) (q (q (q (w 0x3c47389030a2a 0x2d6278810c815f 0x12e428e854b0f42 0x238400180b78a2a) (w 0x132c262800b015e 0xf3449d8d7a815f 0x139c347417b80ee 0x46c0b3816101f2)) (q (w 0x1afc33686971a5e 0x7a429d40f981ae 0x16441c18501012e 0x231c22085f50c56) (w 0x2c2c02585a508b6 0x1d8c3b78a37125e 0x27c05080a301f2 0x44c1e282b90fe6))) (q (q (w 0x1dc6ac860b02aa 0xcc0dd817b072a 0x1404564811a8097 0x231c328862b003a) (w 0xc4c51b892f0606 0x252444b868b1a5e 0x1b6436d89851246 0x12c33183d10dae)) (q (w 0x182c00d80750b1a 0x123c3c380b70066 0x6ec06b811300ee 0x23e4264889d0f4a) (w 0x22e200dc8e111ee 0x1b5200dc01b0996 0x28c18c811b0426 0x1d443f986bf0cda))))))))) (q (q (q (q (q (q (q (q (w 0xc0c18282b9072a 0x23d454580550c12 0x2bc3c380330afe 0xc47387b11152) (w 0x6ec06b811300ee 0x2c26284c9001e 0x1e1c473401d8996 0x74480804b8006)) (q (w 0x132c26484c50016 0x12a00ec00f01ae 0x1324005804b8afe 0x7426286dd0996) (w 0x7600781bb00ee 0x65a051c0b711ed 0xc646978395041a 0x24ec35f83cd07a2))) (q (q (w 0xb6c41540b780ee 0x24cc36d83cd07a2 0x2c2c22d843d06c2 0x1d8c51b8c35125e) (w 0x23840518033016e 0x132426584c50016 0x35c089807711f2 0x7444e87a50376)) (q (w 0x2dc262801a816f 0x9bc139401b803a 0x1cd400ec07307b6 0x14c158864904d6) (w 0x46454d40b790d2 0x123c6bd817b0d7e 0x1824265800b0afa 0xcc03b81f50716)))) (q (q (q (w 0x2dc07cc89d0f4a 0x13e447c88f700ea 0x2de264801b0022 0x7cc135801d0eed) (w 0x13e443780530562 0x4405b800f0992 0x12c45f401d8036 0x7d42658609098a)) (q (w 0x7400787b11152 0x2bc01980b70992 0x28a00ec4c90226 0x132c45c84c90226) (w 0x12ea025c4c511c2 0x23e2029c10b0a2e 0x213c029890b01f2 0x1dc025803311ea))) (q (q (w 0x23dc26484c511c2 0x14b412e89788147 0xcc5e0884f015f 0x70440986611b52) (w 0x23e427c87a507a2 0x16944858502816f 0x2c2c305805309a2 0x32d42478831146e)) (q (w 0x15f445c88e10066 0x182426584c50096 0x26144a4874900a7 0x1dc36b86d90db6) (w 0x23e444e801d0036 0x1d1c02940f991ee 0x24cc49189850eba 0x3e405b83610d6a))))) (q (q (q (q (w 0x7400d801100ee 0x28c434889d0f4a 0x28da029c8f711f2 0x25240258033004e) (w 0x1dc0298c090db2 0x23e444e87a5003a 0xcc2478d7a804f 0x132c025857d1172)) (q (w 0x24ec3a4804b8c12 0x23dc47c80770db6 0x12a029c02705ae 0x71c49186bf0e8e) (w 0x1dc02983cd036e 0x23e444e87a50036 0xb6416d82d711ee 0xca2025c01d004e))) (q (q (w 0x132c31588b90b7e 0x28dc58584d10b4a 0x24cc4c2875d1062 0x941b0857d0d6a) (w 0x6c03b86610c16 0x23dc47c889d0f4a 0x9c16c82db05ae 0xdf2012c04b003a)) (q (w 0x940198bc1015e 0x21a400e88f711f2 0x6c00884f90146 0x25b43c340258992) (w 0x132c26288bf11ce 0x83c00184c909f2 0x4400e8025001e 0x144401940038036)))) (q (q (q (w 0x6e27b810c801f 0x189a00ec2730021 0x9627184f9005a 0x9e1ff89b91109) (w 0x30da005c4cb0015 0xbe4218402d80ee 0x14e03b89248097 0xe22051c077128d)) (q (w 0x182c31640af86e2 0x15e02b81ee816f 0x21a07cc3f31161 0xc1c0d24087866e) (w 0x4665b2855c8217 0x3f208dc07711a1 0xdb422440fd82ae 0x5861ce8bea82af))) (q (q (w 0xca0bdc3430ab9 0xed4019419d8c86 0x6de31a8032834b 0xca0e0c4190065) (w 0x174401941c78b92 0x7be319803283d7 0xca0f9c3ab0065 0x146c01941f5874a)) (q (w 0x8061dd803283ff 0xca101c3ad0065 0xee4019420d875e 0x8ce1db80328443) (w 0xca11ac4790065 0x18f4019423f8a32 0x96631c80328493 0xca12ec63b0065)))))) (q (q (q (q (q (w 0x18fc019426b8c6e 0x9b631485248067 0xf0a139c6290a45 0x18a41df427d8c52) (w 0xa36314854084ff 0x42147c6290a4d 0x5ac0084145828a 0x5060a0801082d7)) (q (w 0x420b8c1710021 0x51c008416d82da 0xa7e27e8010828f 0x4203cc0790021) (w 0xde400840e381c6 0x75e0eb80108557 0x420eac1d50021 0x3ac00841db83b6))) (q (q (w 0x1ce039801081d7 0x420bbc1770021 0x1b4008417582ea 0x72e0e5801080db) (w 0x420e4c1c90021 0x13ec00842b189e6 0x7760ee8010856f 0x420e6c1cd0021)) (q (w 0x60c008417f82fe 0x5f60be80108307 0x1f2008c1810021 0x55409c407d82aa) (w 0x6060aa81e88273 0x88a0aac15503d9 0x1d443a386bf1292 0x1440e085f083d3)))) (q (q (q (w 0x88e0ee87cc83db 0x3c4858a9d1339 0x26ec2c685390346 0x7ac0d042bb891e) (w 0x9ac3bd825d0a7a 0xaf60f5809c8343 0x68215fc1eb04b1 0x2e2a0d0c4f1001e)) (q (w 0x68413581c70f42 0xb1608a848a8343 0x10ca176c90b1875 0x274485806303a6) (w 0x272031c58d091e 0x74e29e877b039a 0xbd645982010139 0x2740ee84910171))) (q (q (w 0x1d4c02e807304de 0x5140a3813b029a 0x3a02ec18b0282 0xac4270835704f2) (w 0xadc111801084df 0xb2c137828900f2 0x62c02e8349069a 0x4ec117831680bb)) (q (w 0x4ee102820f0642 0x1d4a111c145061d 0x6b4139426f828a 0xd32158c4bd04e7) (w 0x62c0fc814d028e 0x7e604584a6829b 0x1b407343038182 0x4603680108613))))) (q (q (q (q (w 0x26da185c1510975 0x2364193430d8382 0xbac127810118f2 0x2212175c22900ca) (w 0x7f44f0811d0c2a 0x4766898229066e 0x1f520fec4c90f79 0x15dc21142298666)) (q (w 0xce40eb83ee862f 0xc8626388b8863b 0x9ce2e682730f29 0x52e00a814b166d) (w 0x10ca0d6c1ad0479 0x97211ec48f0aee 0x4345c5432783e6 0x16241188250821b))) (q (q (w 0x14c40d788d28653 0xcbe2c4826b04b2 0x1641278035025d 0x2c9c25289b8849f) (w 0x124c4c8433b80ca 0x2721a1c58d091e 0x1a2101c20d0406 0x80c09c84950432)) (q (w 0x1822034c14f03ea 0x1f6210cc60b1252 0x14419743458016 0xd3469c8608869b) (w 0x1694012875d0e92 0x54425b40258b3a 0xd5e26188e6869f 0x22fc197809b069e)))) (q (q (q (w 0x1674028802506b3 0xd62012c46b042e 0x1a41f6435980a2 0x21dc0f2833905f2) (w 0x12a402884c312de 0x1992012c08b004a 0x34e41a7882f041e 0xdd4012834d0136)) (q (w 0x22c2d284e306b2 0x9623582170b3a 0x1a604d834f0679 0x167401288b9065e) (w 0x96028846b042e 0x54528834f0221 0x4542ca800d002e 0x36278846b004a))) (q (q (w 0x294200ac15104d5 0x1634006401789e2 0x8fc0fd8248804b 0x17e4247805105da) (w 0x94006848f00a2 0x123c0288ae0804b 0x942f185df001a 0x3034425400d89e2)) (q (w 0x961b681bb098a 0xc5444e815d109d 0x8f414583ff0082 0x2594012866b00ca) (w 0x16941b682a1022a 0x6e426a40258f0e 0x220408a8965107e 0x1d5c4a280251716))))))) (q (q (q (q (q (q (w 0x187c3ae87490c12 0x3032012c5a50c16 0x133442786fd0f4e 0x63c1d384a914f2) (w 0xdb43d2841d0226 0x44e00184dc8223 0x170408881b98cd6 0xd54012857f1102)) (q (w 0x1d5c4c284f108d6 0x187c3ae87490c12 0x342d284e30c16 0x2f426a40258116) (w 0x1e9444e884f0223 0x21120fdc5851102 0x21dc44587930222 0x4544b2837503f6))) (q (q (w 0x34e4045876305d2 0x1d743a48609004a 0x1694271860b0c3e 0x44623584f1001a) (w 0x195a0fdc0131089 0x213c19c8d25070a 0x130c2c288e10fa6 0xba42a3896503f6)) (q (w 0x44417c800b0c16 0x18240128d390eae 0x182c30f875d0e92 0x13c400685a509c6) (w 0x1624376402588d6 0x44414a88388223 0x16143048747137e 0x151420f423d917e)))) (q (q (q (w 0x1d1c4df87450e4a 0x11da14ac5850c12 0xf341e782d9031a 0xda41c880d30796) (w 0x215414a896481a7 0x26fc11e821d01a6 0x1d1c4a289851276 0x221c30487450ea2)) (q (w 0x22fc2c288a90f62 0x1f1c24a812481a7 0x53c0c6c6570272 0xbe426587d90672) (w 0x22fc04580d30926 0x23e4156800d0b4a 0x11ac27880251766 0xf3211ec35501a7))) (q (q (w 0x251436d8bf10af6 0xe442e786b51266 0x1944b2883910aa 0x15fc2a2871e852b) (w 0x10cc1ff84a5052a 0x123c2358bb300ca 0x221c045858d06d2 0x13c415688f9047a)) (q (w 0x34c01285a5001a 0x59c05f8654852b 0xa1434b843b02ca 0x1d441c9839505b6) (w 0x15436e82090422 0xda42bf81230c12 0x48c3c38a1c8247 0x22c14a866b0376))))) (q (q (q (q (w 0x23e4069823d110e 0x943d888a9055a 0x138c2d2800d09e2 0x17cc29a85f481a7) (w 0x173c41c412381a6 0xb5c1e586d91246 0x259442a83910246 0x13c45d9858b0b12)) (q (w 0x162414841bb89ee 0x162c06981bb110e 0x6ee27b84f11766 0x22c0dd836f1071) (w 0x13c45d9858b069a 0xd5c45f41bb89ee 0x136c13681b68413 0x6de06980050bee))) (q (q (w 0x27413e812505e1 0x142fb815105a6 0x218c0f2849301a6 0x26c25b412584ca) (w 0x27416985f30b12 0x12c0928531092a 0xce417c83ed01a6 0x49600381e50926)) (q (w 0x4940d781ab0975 0x124c19c82f907da 0x34c025820903ca 0x6ae1c8803c824b) (w 0x215419b8c95010d 0x182407e886f0356 0xc3ec88a90f62 0x6ec03a81228423)))) (q (q (q (w 0x8442be857f0b16 0x2ecc04588391a52 0x39a091c4f709e2 0x3a440f41bb88d2) (w 0x6ee0dd83028423 0x6cc40780a310a9 0x12b429c853b0bd6 0x34c00187d90a02)) (q (w 0x8f605282b48147 0xf2c0c48967145e 0x24ec35f86d308e6 0xc0430b838b00ee) (w 0xb5c5cb831084cb 0x16fc30385f50a9e 0x338431684ab0146 0x130424782650ede))) (q (q (w 0x73c03281e111ce 0x15f42bf8585117e 0x185c18080fd0c12 0x22a43d883c50716) (w 0x20e400187d900ee 0x21541d988b281fb 0x17d45f882fb1216 0x18bc2df84ad0146)) (q (w 0x9b600187d90c5a 0x203c1298a4110a9 0x259c1888075040a 0x2514491826d0c02) (w 0x1f6403b86d70db2 0x2e1c318426d8006 0xc7c0b084ad011a 0x1404259408d81ea)))))) (q (q (q (q (q (w 0x48c093853b01de 0x248c37d893d01a2 0x184c04686c30d92 0xf140e780770bfe) (w 0x28c2fa408d85fe 0x234316862f0b7e 0xb5c052880f10aa 0x9b41e683cb0366)) (q (w 0x1304247818f081e 0x3f443780770f62 0x78447380650afa 0xc3ec8585117e) (w 0x20e42bf83c5039e 0xe441ec8854811b 0x173c2ed40a3870a 0x215417f80f513aa))) (q (q (w 0xf2c16b80a5101e 0x24ec35f86cb079a 0x239c051808d0ede 0x22fc0e7806503c2) (w 0x1ec41e2857f0b0a 0x20e400187d900ee 0x83c1758094811b 0x22fc2228b27040a)) (q (w 0x1540d986ad0986 0x7c30480fd10de 0x2340d58855066e 0x1f6403b87b11152) (w 0x27202ac8390006 0x2543bb8c6d00ae 0x83c35b808104e2 0x22fc2228065040a)))) (q (q (q (w 0xe9c26183370f62 0x7c25480550146 0x23430481ab10aa 0xc3ec80fd10de) (w 0x22a447c883900ee 0x1c1a240558f62 0x15e20e8055110e 0x2a040cd4b01cd)) (q (w 0x53c481408d883a 0x5cc04e40958982 0x25447385d501ba 0x21bc04682c10fb2) (w 0x259c18880d10d4a 0x15c42a82ff008e 0x15444388a90f62 0x18243a886bf0e8a))) (q (q (w 0xbc1f2405791f2 0xdfc481402f83ca 0x23645f88870672 0xe143e3826310dd) (w 0xfbc1f381db012b 0x261436688a90f62 0x130420940a39942 0x25ac11785450ada)) (q (w 0x2152052c21d117e 0xf941c283a913aa 0x94410e80a50396 0x81445f828f0b1a) (w 0x2961078ca103ee 0x39c1f2806d0129 0x28c052808b00d6 0x1b344a288a90f62))))) (q (q (q (q (w 0x7dc3a289850e4a 0x1d4435f831301a2 0x2561078ca10c12 0xa8c3bb8145114d) (w 0x328403680730f8e 0x129c0a3899c8147 0xaa410d847b0306 0x2154352886f0146)) (q (w 0x328437580950666 0x2343ec80d7085a 0x22a43d8831301a2 0x18243a886bf0e8a) (w 0x7dc1058205117e 0xf92046c887041e 0xe7c11687d90656 0x215400383331936))) (q (q (w 0xc0417f886f0582 0x221c10781f7011a 0x1543d88057088a 0xa3a02bc8f90c12) (w 0x21bc10e80cb05c2 0x3bc4c782e31532 0xf4c097812b03ae 0x34417f833900ca)) (q (w 0x236003885513b6 0x7dc06584c7005d 0xd444c782e310de 0x1c42a82ff0672) (w 0x1d4435f808d117e 0xbe3048745128a 0xe1418f80ef0251 0x276c06882ff0672)))) (q (q (q (w 0x1d4435f800710aa 0x22ac3048745128a 0xbe1a8802f03ae 0x257a046c4c90fb1) (w 0x30c1a340958782 0x7cc11a83ec8147 0x7040ce8258814b 0x3d627886a881bb)) (q (w 0x103c2df8a870381 0x1440a8834f0492 0x48e10180dc81fb 0x12a41d381850031) (w 0x4ae29984c31052 0x7a434883e310b1 0x1d1c4a487510d7e 0x220444388730f12))) (q (q (w 0x2f44b2883c825f 0x58603b826510b6 0x5843c683230f09 0x1d442c58c6300de) (w 0x1d1c4a480f10b4a 0x60e00f884e82c3 0x22740ae8965109d 0x15430480770f4a)) (q (w 0x45403a85f4830b 0x1944dc83ff062a 0x15f42c581cf891e 0x15f420b876484c7) (w 0x162c25484c1039e 0x61402a86090afa 0x228c08a83e084cb 0x259414680e905fe)))))))) (q (q (q (q (q (w 0xc335858b04c6 0xe446928b6684c7 0x1714422826d85fe 0x99413186ed116a) (w 0x19ac2be81850b0a 0xc03b86090c16 0x73c335418580aa 0x21f42608887098a)) (q (w 0x15f42c288770e02 0x614440858b0c12 0x213a097c12f030b 0x1e9444e8965017a) (w 0x4bc02a807702c2 0x272097c1850ea2 0x1b404e41618cee 0x7fc1418908830b))) (q (q (w 0x101c0328a570b1a 0x31445c88e10546 0x131c260818b09c6 0x71428084630a5e) (w 0x5041a441c5814e 0x8cc05141cf8316 0x73e11081ce8147 0x98e44e87a50321)) (q (w 0x964404822102c1 0x1440e083e30456 0x99626487d282c3 0x112a138c1db0139) (w 0xbf40e581db04ea 0x17e424a8122850b 0x5447042918382 0xa8e24988f6852b)))) (q (q (q (w 0x1cc39a42a99102 0xa7c03c80e6856b 0x6de0db854280f3 0x14a160c863093d) (w 0x1b7401e80470042 0x36c0cb402180ee 0x11c029838f01aa 0x6ea0cbc077007a)) (q (w 0x1f4a0ddc08b0182 0x26ec0dd82d38016 0x1ac045806111ee 0x51415a42d79102) (w 0xad60c5817f01ce 0x98c43442d9829a 0x76404580c105b2 0x20cc16b80030fa6))) (q (q (w 0x199c0be426391f2 0x80404e806d0166 0x2ce0d781d9001e 0xf341e581891449) (w 0x1dbc159893b0da6 0x213c0598ce104fe 0x1e941c281af04c6 0x14042a18077078a)) (q (w 0x21a430883010a7a 0x76404580c105b2 0x20cc16b80030fa6 0x71c47b40b391f2) (w 0x966007880904b2 0xf2c0c4823d067d 0x1dbc49d86d3079a 0x2cc12c838b19c2))))) (q (q (q (q (w 0xb6443483010c22 0x14f42a1850108ba 0x76404580c10606 0xb5c00180770fa6) (w 0x2ce41988f90f4a 0x30416c41898552 0x38c0758734847b 0x7dc59040e3856a)) (q (w 0x764045823c81d7 0x20cc0c480030fa6 0x2ce5e080b2847b 0xcdc59384c31171) (w 0x5744278259803e 0x30405983530c12 0x1f4c0ec823d10d2 0x1e940c4800300ee))) (q (q (w 0x2ce41988f9113a 0x23e44408061021d 0x9a20c4c0b304ca 0x61c09341a5834a) (w 0x2bc420d805f0d8e 0x884119803d013a 0x1dc44e87a5070a 0x213c41980030fa6)) (q (w 0x5040b8829680bf 0x62c141834b0e6a 0x17c0a0c8090436 0x30403c88090436) (w 0x62c41980030fa6 0x6240a680e30052 0x8cc0c2815a80bf 0x1d40a081150442)))) (w 0x20240d2821b00be 0xc3e980c100f2 0x53407180291066 0x2fc18b0312)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,10182728842672787832839),(1,4362510361),(2,1153043564357484640),(3,12953510041),(4,981886983952621701),(5,1638425),(6,1085497817156272224),(7,122610244370528),(8,66497856775236931906011164),(9,7379566894039280713783),(10,1153052360919990368),(11,8634071634177327628360),(12,240),(13,8634071641870687797313),(14,95668316930076),(15,12282175574),(16,2109534026512033343589804507635718),(17,309516143387879327719340867605),(18,1085497817156264032),(19,7416455883532928589888),(20,14832853020),(22,1387144423049437220),(23,3914883901544763751910585573744676),(24,828746454143213664),(25,130856783429758),(28,63477006242906491181627075511586316338),(29,7231790286613936906284),(30,257511477845738724308579426310),(31,837725059920863261),(32,170436516552711),(34,1612345848116297735),(35,468407350286786580),(36,32644797613770723289374765),(37,1085497266058829920),(38,107598382910851808959569965),(39,900820541056540744),(40,141303418437728),(41,468410099065856036),(42,8523841601),(43,572025329376788533),(45,1044945627757355141),(46,497709931131966364190241030172),(47,6899802928783695380508),(48,106115556016156),(49,77380144709328231392854112),(51,348489191061327564644517185459312009150509),(52,7379265139668429832265),(53,106113677393948),(54,79724055724060),(55,1071986469458370604),(56,8892321545959896825952),(57,77524495597596),(58,16174686252),(59,4362575925),(60,7564011834921724510236),(61,83571407331393),(62,918813498284212253),(63,918813498284212269),(64,8117468215722508451868),(66,905324141422518374),(67,824254399589285984),(68,11074297900),(69,14831845404),(70,10201563233),(73,11074052140),(74,70125113998057619284238438),(76,8892159406476566265958),(77,13423403111),(78,11678236816),(81,846779546027933740),(82,58337460022480482365063264),(84,869298094389772316),(87,563007134804385837),(88,130304812818476),(89,54982024200220),(90,8634071634174106402881),(91,1720444885033402430),(94,1072094459851175067233418649606),(96,10268876828),(97,102816082649132),(98,882789647993544797),(99,689119468974743621),(100,828750302635253896),(101,9445602263284059414572),(103,84672664223891),(105,132507057758304),(108,314474552637033247722902560818),(110,1085473625820086374),(111,14429905049),(114,12282175585),(115,8117414157133011845148),(116,100062068129845),(117,7121298999747462561836),(118,64684246684886653922869384),(120,14020097521898660306997),(121,37729248574440300103283705931376412486553504620550),(122,128657692524640),(123,72845197092177888127254573),(124,3911115109379162546180),(125,102815008759955),(126,108207753154531221085921376),(131,132507057627180),(133,1396151622572630054),(134,1053962173263904920),(135,869298092444196964),(136,132506923090022),(137,532505),(138,132507057872940),(139,435612939779102526912097436995129646096390),(140,66498004349188966390931509),(141,309517654545023247114308067364),(142,864791744037953600),(143,12282175540),(145,1085473622733078630),(146,8892326045158793511008),(149,6912925748),(150,562209614730481798608949528847373608329222),(151,8892389095002075873333),(153,896305396557430921),(156,103916331442205),(157,574459794645978954612307566629),(159,9445818464105330507878),(161,8707709976288884260908),(162,102814740275228),(163,120409073868828),(164,5571587780693650235445),(165,8633995048241497014419),(166,102815276302364),(167,1085473625686089824),(168,122609975935072),(169,109964048924736),(170,7084274890715557535773),(171,4612172460517820334109),(172,309517956813362631720034557958),(173,8707709976289286914092),(174,21104029994283629771834138641025114118),(175,77380144857966262360735788),(176,596743622637654723701072724012),(177,2576175532481312576006844515188742),(180,8707655929794820931628),(181,88521089064988),(182,121506840666140),(183,9445818464106941358256),(184,121506437898268),(185,106115422871596),(186,121506840551452),(187,121508719763484),(188,900820541056540759),(189,475415221368559101339211571244),(190,8117288053044910587932),(191,8117414157133414563868),(192,7084274890716094791709),(193,84119351115830),(194,783713206043770908),(196,54979876716572),(197,103916398542876),(198,42540184403733771683822111334712320029),(199,1085478024403689568),(200,37781367125941306433830918),(201,7896035225945421062289),(202,115464000900465517767573535),(203,2109534026512033343590354263449606),(204,12913288357382577635351),(205,6308138901064377235555771897716742),(206,141303418986622),(207,7951472116774661223595516512051233),(208,77380144785884474034094144),(211,68629103360654516431756534283059503110),(212,12953460894),(213,314468204485059554877400064006),(214,120960977199255),(216,2576175536109381338463837878632454),(219,5192893610318969237024618317070432),(220,105563317854273),(221,7379544394184964964380),(224,132507191197798),(225,532374972425758680878779924582),(226,263419687441528679564378653948156688315234848837304337),(227,132507192090750),(228,88521357598748),(229,106113677910044),(230,88521357131804),(231,842260549948768284),(232,95668317397088),(233,9445732885814523461660),(234,88520954880028),(235,106113677860892),(236,88520954478620),(237,106113677795356),(238,88520417607708),(239,2150158270166174214993048353546246),(240,8892299027961693282406),(241,8892235968219182211116),(242,106113677860960),(243,106113677795424),(244,933445177628090410027832483846),(245,132507191599230),(246,72846488539933669900206176),(247,141302211010686),(249,106115691372670),(250,106115691405438),(251,12953460780),(252,107762072420380),(253,7379566924275985129544),(254,10201342004),(255,122610245099646),(256,105015642808446),(257,106115691053182),(260,14362935420),(262,106115691176062),(264,12214607926),(266,42540184500302767040195017333042626656),(267,130307833036845),(268,572025879401398364),(269,129205167022124),(273,8670816494187637473308),(274,1324114368627269666),(276,106115624263782),(277,9445818453654466510944),(279,11745419366),(280,12282290278),(281,105015911243902),(282,141300197212256),(283,5608481266640972120088),(284,819750800901554279),(285,12282175561),(287,122606217838688),(288,72844901930778955745706080),(289,8560118009298819252269),(290,752189108969980052),(291,517282369375181913734801562681486497546246),(292,1153052361390276734),(293,63475525451237889222131658162317344864),(294,109961364119624),(295,6789194543929735979141),(299,633898145311166358886095306848),(300,824246703007891556),(301,4612154428526722211846),(302,140752388079742),(303,105563317608512),(304,106115422937190),(306,10201366625),(307,968384431071985766),(308,1058450378654703660),(309,140753462083710),(310,4361032539338520951148930763513909),(311,58035339153454128402268188),(312,869290396399943708),(313,8043748800566691414113),(314,106114751643692),(315,14020097521897922011165),(316,7084410011900531949695),(317,486445391383273517),(318,7047494005754975993983),(320,7121298999745919000620),(322,77378373745326616364810268),(323,6789194542829754523687),(324,65893984305373307787018284),(325,105565330505773),(326,141300130111585),(327,141303351337057),(328,633898146454905023850921902176),(329,91819825299558),(330,9445804891726548828246),(332,432392847724298264),(333,855786743873511468),(334,37782916828106973583417380),(335,14832738332),(336,72846414689904786288672833),(337,141300196999264),(338,968380035038912660),(339,7221003337553774560498457678463020),(341,106115557187612),(342,1085497816954929196),(343,8560280138887417864236),(344,8228229759804015370337),(347,121509792972828),(349,633898146639494075526616694880),(350,1085498912440189054),(351,1153054008510111870),(352,633898145016036472503634436241),(353,105557210341421),(354,77380144857965713075453996),(355,11363649242107526488089),(356,1085497268340514991),(358,1387210943368503321),(361,13423018084),(367,1396146123604926483),(368,1085478024068251801),(369,11363649242107862163485),(374,9445818464105330712734),(375,4362575917),(377,7932928709694323851360),(378,824245603496231038),(379,118210453495952),(385,107762407964700),(388,66497856775233633371127836),(389,118207567347808),(390,1085476372988543078),(391,1058449279075696684),(394,4686036000205548462125),(395,77380144857947019230191718),(398,9445602263833278357532),(400,13422592097),(402,77380144848947518234632288),(403,1153043563351040126),(404,8892159406476566495334),(407,77380144857958010990674016),(410,77380144857964063338397792),(413,72845934997986678307758176),(414,14362116169),(417,1085498365570457696),(423,118210788573280),(431,38388006724525521289560086),(447,8892235968219987607705),(460,9445818463007630213164),(461,1044953324540182630),(465,945881098808424028986757570615),(467,14362927207),(483,63140865341164277717481730080164151302),(490,7221300421399992341749969266704390),(491,14020363234275601383469),(494,37729438196139108152804174827384294899488041377798),(496,9445818464107208949804),(497,1085496715362746412),(504,8892321545959897243744),(506,1612345848116043814),(509,108312768168068),(510,109412279795844),(512,1396185707433091110),(518,112163609419908),(523,14362935495),(525,16106987623),(530,314474552637015223978544291893),(531,9445818454209524400224),(533,70124486759219518130684007),(535,869297543225483308),(542,1783483732595408962),(545,102815276777516),(546,933438225419053302683888025606),(547,31435797876575409948360710),(552,129203489095812),(554,8560081973354974461996),(561,106390084249006641032732701),(564,13423386765),(566,106115557187628),(571,1765436344710070278),(574,596753899171478966924388835381),(578,132504104607788),(580,132505178579040),(581,77380144857966262831267884),(583,132505178546272),(585,141303418986592),(586,132505178087520),(588,941364485729419361),(590,130857454583910),(592,1860047676180676658),(599,1022576860456646808565098930229),(618,864759851623284781),(632,14832853088),(635,14832738400),(639,130857454321766),(642,38387305919409498479984711),(643,117658012532790),(644,119697676230349792823754812),(645,12913288357382577635358),(647,122610245099616),(651,122609976205408),(656,77380144785889425058111584),(661,109964048474176),(665,1245236),(668,1153043565163184224),(669,999920077515260000),(670,1153043565162791008),(671,9445732885816805687392),(673,1153042464845856864),(675,13422633012),(678,869294787197820956),(688,1044943972651024423),(689,4237577169921632248845041063192876212468162566),(691,195720318050340),(696,1071984267951390759),(698,563000534916046884),(700,1071974922304405606),(707,15638012006),(708,16175145062),(714,128657491853511),(716,51344007512726369056915780211176808476),(717,767606847874486693312988381202),(720,9445818463005348462636),(729,170157966931473175581349521817321548677126),(731,38388006895662307666591773),(737,1648386740300103726),(739,132507191599206),(743,11363649248705267540013),(746,106113140949137),(750,16174669926),(754,8892317050057321357408),(770,1837526928123854914),(802,4686036001857030553645),(803,933445177627932783490850267142),(805,1769972933713297474),(806,10268098612),(808,247607956756579826726766428164),(809,14499438098204019703812),(810,14647012050793696116740),(811,72844901930778955745534048),(812,14794586003383372529668),(813,8892402610752518905958),(814,32040076413534073833144348),(820,1085498366510047334),(821,105563317854232),(825,29017724957496356041375762),(826,32039744327097051387052036),(827,9445818464105128927276),(830,163418362088262686699541282820),(831,3252501),(841,3350811),(842,31133566534264492118089734),(843,3547421),(847,3252519),(849,20771236195215832207098768447079096348),(853,77380144776884424826626144),(857,3350833),(859,828762947018973320),(860,864775246866546742),(863,3547445),(867,118210990121062),(869,3547447),(870,3383611),(888,435579043897361967101744708191226041860102),(892,9445818463005349118048),(897,591805463265170990919442301031),(903,1071984269093052518),(907,3514721),(913,117660630319168),(914,3383655),(915,7121271958906030162016),(922,89070240825444),(924,115460976030831716743463014),(926,1860053722890649650),(932,3449209),(934,2924648),(940,3121505),(941,729666712316706840),(955,89070240825468),(957,1153043565162668128),(963,1085485721185992800),(970,122060220735590),(971,968384433957838950),(976,1153054010657841248),(980,8892159406475358306406),(995,106115691405456),(1000,4237577169921632248848063414657918930960883718),(1012,130857454297190),(1017,1807988108997664309254),(1028,128657491853412),(1035,4686036001307274682413),(1050,262470491963567748312358699024),(1059,262470491963644302907209203716),(1073,132504104607902),(1077,11363757329598631878676),(1084,563009334029287484),(1089,11363757329598631878681),(1094,986391133604241540),(1096,1396149973036736534),(1097,8892199942722308800665),(1099,15385147558008749203476),(1104,132504440201318),(1111,109961364119576),(1121,933445177628094913627862564919),(1125,562212439339965416332942950337574932357126),(1127,122607426191521),(1133,563007134535999517),(1134,106115691372688),(1135,9445818455306016006240),(1137,83566977835032),(1143,563006585048506404),(1145,11363757354887533731885),(1151,106114550341728),(1157,16174686366),(1158,14362542177),(1160,117661166739542),(1161,13422567476),(1173,869298094726267024),(1174,563017030879215676),(1175,1711436583984922653),(1177,3449141),(1180,1860069663393112114),(1181,3547457),(1182,1387141674270367764),(1183,3481957),(1184,4686036001307274739757),(1186,3383607),(1188,3416445),(1190,4686035998006323896349),(1191,7932928709694793654420),(1192,1387177408666705940),(1196,3375208),(1197,572014331240570918),(1199,106114550341785),(1200,8892235963821135560743),(1201,869299743993569428),(1202,132506923229286),(1203,11363649245956354228269),(1207,14362935448),(1208,9445818439365110784153),(1211,1153027620230865041),(1213,14362312801),(1218,3383679),(1220,1445689568937787414),(1222,1720444882952609847),(1223,1387141124380196893),(1226,13422788633),(1227,108312969625746),(1228,725163659357847616),(1230,128657491828933),(1231,56631627382820),(1233,25233776741),(1234,101715093749812),(1238,11878793260),(1242,933444572279579254039859404806),(1244,1085478024269332576),(1245,9445818454209255964768),(1247,3416421),(1248,8892272001965815717984),(1258,1396149973036736550),(1263,1860104852127309879),(1265,1711436584052023349),(1266,14020097521898190503981),(1269,1711436585059000380),(1273,1085473624947957913),(1278,572025879401398332),(1279,1044936280432205960),(1293,132501755527270),(1294,14362312729),(1297,1711436584052031539),(1302,13422788705),(1307,1711437685778645052),(1308,1085478024068391014),(1310,1603340847884836900),(1314,4612149944718035689517),(1316,968384433085030501),(1317,563006585048571949),(1321,4612140932570844381229),(1323,120959769190533),(1325,3137845),(1332,93394131737694472273100836),(1334,170427993702407),(1340,118210990366873),(1343,837769594772398143),(1347,1612349146651205702),(1349,468407350152544276),(1351,11363757329598632009764),(1354,1711436585125814331),(1356,1396146124611698710),(1369,1720444885033271358),(1370,26296424243129542303260697),(1385,828750302635262097),(1395,121510733471942),(1398,104465954169007),(1401,1396220897979195442),(1413,1711437685778513980),(1414,105565599014965),(1421,14765555733),(1427,905324690909896852),(1459,124524045456307010006327346),(1467,93697912953314442981335090),(1471,117659959255191),(1476,2875675),(1477,1053962173263904832),(1478,128657491853364),(1480,1053962173263822902),(1486,227057338966066),(1491,1860088912900251715),(1496,905319193217540233),(1504,141295700705376),(1524,58493130969887786238063657035741003806),(1533,11806353092076122857503),(1535,15237762763203378167878),(1538,1053962173263577112),(1541,15385471825980966084706),(1553,1711436584387829820),(1556,15385071003414905503812),(1560,767592948843667946359604264982),(1577,119989614136321549866778630),(1582,11806353092075653038109),(1586,3539048),(1600,8560194579841018003609),(1602,1720444885033402462),(1610,102816686727343),(1618,1603340847951945795),(1633,8670825501939333456026),(1640,11437553318590417379366),(1670,8560194582589058646149),(1673,864780199165861952),(1675,117660629868608),(1679,11806479210458210877469),(1680,227057674510386),(1682,124829523547186384442155061),(1692,13422633063),(1716,851283137400242204),(1718,851283138406875164),(1731,117660629598233),(1734,102266795630643),(1742,563000534916046868),(1743,4612122903329330618397),(1748,11806479192865353621549),(1749,11806353092075317469213)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2292856 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x724071c0a30139 0x1f4c0c5805f03aa 0x17e0c488330006 0x1e9426081910305) (w 0x20cc00187d3113a 0x17c43481890166 0x5740d5405f91f2 0x394427414180ee)) (q (w 0x22743d2805f0282 0xc3e980b311f2 0x80a02fc8330312 0xbe41f680b395a6) (w 0x75c47b819d0672 0x108429d415d8182 0x5f402c80ec8307 0x14f4234840d02a2))) (q (q (w 0x23dc5e089bb084e 0x3040ec808b0606 0x1d74611856280b3 0x81454789330db6) (w 0x2244485838d04a6 0x2ddc09380ef0206 0x3b61b8819b05fe 0x31431387590a5d)) (q (w 0xbb42d284830842 0x61e485858d0be6 0x24ec08b8cc310d1 0x5b431385950ec6) (w 0x1e94271829f02ee 0x23e402f8371113a 0x51406741179066 0x89c085873510d2)))) (q (q (q (w 0x17d42cf82d5043a 0x129c52b8421133a 0xf5a067c58d0182 0x14bc1a487151292) (w 0x45c2d285f50906 0x33c271817702da 0x14040ff818703de 0xdc40cd84bb097a)) (q (w 0x2740f5890b0366 0x19407681c903aa 0x23dc41980c10b1a 0x23e43d284c111c2) (w 0x17c0ae8881113a 0x3bc0908c30819f 0x3b40e4890b019e 0x23dc190858d00ca))) (q (q (w 0x1640cd84c111c2 0x1e94060815d1102 0x23e402f8371113a 0x166419884f05fe) (w 0xbe42c482350521 0x42e4dd800a819f 0x8d4035808b11ee 0x20cc3e980031102)) (q (w 0x16602c87d30992 0x22743d281411101 0x5f208bc83311f2 0x3bc234835f0262) (w 0x22c3938b27094e 0x43c15588690182 0x23e402f81170672 0x17e0ec8059109e))))) (q (q (q (q (w 0x22c47b84930215 0xc440806b0263 0x17e419805f0fa6 0xce40608b270641) (w 0x16402f811703ae 0x16602f8265109e 0x17e00180e50fa5 0x9620a0c00704c9)) (q (w 0xc3e981d90182 0x51602c88331102 0x1ac00381310fa5 0x20ca098c059028a) (w 0x17e098805900be 0x4c402f81411101 0x414185405980b2 0x41611f852080bf))) (q (q (w 0x8cc01e858302c1 0x20cc02c8373070a 0x1e9447c819110d2 0x54419e4131913a) (w 0x23dc45c813104ba 0x9415d89b88263 0x4c40a0c5a100ca 0xc3e988f911ee)) (q (w 0x130c14a41319066 0x820a2c8f70382 0x34e40a24021832e 0x16409880211172) (w 0x51644e88330f4a 0x7040f6832f0575 0x9429c415d891e 0xe9c0a8832502c3)))) (q (q (q (w 0x63c24789b902ba 0x842be814500ca 0x22743d2813111ee 0xc3e988f900b2) (w 0x22e2010cbc11066 0x220447b80cf00d2 0x3c29e40698042 0x41c0f5880911fe)) (q (w 0x12c1a18025022a 0x8d447c88f700d2 0x14fa098c0211102 0x85c47f8063047e) (w 0x123c012859d03d6 0x1a447b804b0686 0x8444082350262 0x1f4a010c8f9109e))) (q (q (w 0x9641980030476 0xb4a031c8b90042 0x18c034c881000e 0x24c39a40638042) (w 0x196c39a40938112 0x26e41d384090382 0x12a435b88f7031e 0x1f4c00f833700ca)) (q (w 0x18c01088330006 0xccc57688fe80c7 0x8fc193413183e6 0x8d409880a50352) (w 0x8403188810666 0x103458d886a8043 0xb3c3b7824f0d7e 0x14040d7809d131a)))))) (q (q (q (q (q (w 0x14f447b84950912 0xce40fb83ed0a86 0x58c27183c51332 0x164087846d10d2) (w 0x843d2889d022e 0xa8c427883311f2 0xb4c4278021022e 0x23dc049837e80c7)) (q (w 0xce44cc80650192 0x70a049c1f7078a 0x12c20d8d25070a 0x28dc43485a508da) (w 0x26143ae88e10072 0x24cc26289450d9a 0x35c44180470d6a 0xdcc03180930fa6))) (q (q (w 0xbfc47c860b00b2 0x8442781171066 0xce40c6810e8073 0xe447b849305f2) (w 0x213c02c8021022e 0x18e169803991f2 0x12a049c33b07e1 0x1d7447b8a370b4a)) (q (w 0x1f4c44180a59266 0x213c08b80630072 0x23e4419805906e6 0x22e401280398042) (w 0xcb2012c03900d2 0x18e11887a90202 0x29e447b818f074e 0xc3e9833700ca)))) (q (q (q (w 0x9401c88331102 0x3ac64a88fe80d3 0x326199839f08da 0x1641b980a50599) (w 0x23e401080251066 0xe403480070fa6 0x24417b80668043 0x124c1a1824105a2)) (q (w 0xe7c06488f705f2 0x1a400383330042 0x48a010c039004a 0xafa012c19d062e) (w 0x7c411c40398466 0x19e102865104a6 0x12d407f805b0e69 0x7ac0aa8033048a))) (q (q (w 0x7c404880970466 0x814328806704a6 0x16346cf886900ca 0x130447086c700ea) (w 0x131c45c884f11ee 0x843d2889d11f2 0x34444080030fa6 0x20cc02c80db01aa)) (q (w 0xcc08182bc80b7 0xe1404f81c50976 0x1d7468f8c5d078e 0x1af449987170db6) (w 0x1e9444e80030fa6 0x238402c8d9f10d2 0x220447c88f70982 0xb2033c0211066))))) (q (q (q (q (w 0x23e4033886b00b6 0x213c44080591066 0xb9c46784ba80b7 0x87412a82530242) (w 0x81c32986830b36 0xf1a033c2ff040a 0x1d746d58d1f05b6 0x19c07640698db6)) (q (w 0xb406880d501b6 0x2384034893310d6 0x163402d84c10336 0x1941b9884f11ee) (w 0x23e402c84c71172 0x1f4c01087a5113a 0x39441988810006 0x20cc44080030fa6))) (q (q (w 0x320445c405b8042 0x15d42be84c7040a 0x7dc236886911b6 0x13243e9810f09d6) (w 0x23e441980590042 0x25c401c809c80cf 0x4e40ce81f512ee 0x1f4c087806711ee)) (q (w 0x8447c80590992 0x7c3e9405980b6 0x45c00184c1109e 0x20cc01080591102) (w 0x22e407b88f680b3 0x23e401084c700ce 0x86010826500b2 0x73c051818501cd)))) (q (q (q (w 0xa840e3848a80b3 0x8fc00782b701a6 0x14424780050a86 0x62c004817c800b) (w 0x11a4206823f001e 0x26ec213853d0376 0x30404581d900a2 0x41c5c540098606)) (q (w 0x3c0f582c50916 0x7340ee8539013a 0x22c02889bb091e 0x19e04b810480b7) (w 0x1a616286770219 0x60204fc1c70029 0x13c40d6853d0ef6 0xc2c3d0809f021a))) (q (q (w 0x41c23840a382a2 0x1a40e3810d133a 0x68c0c0800f0156 0x14e2034c9bb091e) (w 0x3600682ad001e 0x13dc35540a58916 0x8ac1f18039171a 0x13b42d588788157)) (q (w 0x123c03380a48193 0x5447384c3117e 0x3d44dd401580a2 0x7ac26181d1117e) (w 0x1a2052c051038e 0x14e2007c00f0036 0x123c00787a1016a 0x24bc4f5843c801f))))))) (q (q (q (q (q (q (w 0x1d1c06a894918a6 0x182402380c900a6 0xc14545401b86da 0x24bc4f5884703be) (w 0x26d44a4820b0426 0x1a630480c90e8e 0x7041f040b586da 0x3ae028801881af)) (q (w 0x62076c2310619 0x5440d040f58012 0x16c00540f780a2 0x16e07a87c3110a) (w 0x21da034c37300d1 0x15fc2c281c1066a 0x26b403480510afa 0x21cc411805b110a))) (q (q (w 0x361a02dc0210f12 0x16c44340ff8146 0x3de07b801880b7 0x22441c280fd0031) (w 0xb8c35a89450e4a 0xc2c077882305fe 0x3dc43e40ef90fa 0xc0a07bc8770986)) (q (w 0x3bc04581d90306 0x8443e8151069e 0x3be07b883f00b6 0x1fc05680eb0a85) (w 0x49c2038b7f02fa 0x764060830314ae 0x13203fc0650116 0x19444385ad004e)))) (q (q (q (w 0xbfc17186bb127e 0x3bc254807f107e 0x844d2805b01ee 0x13603382ec804f) (w 0x15fc00c848f0382 0x3ac07b8021004e 0x19c4858256804f 0x20fc4438a45110a)) (q (w 0x3dc01380eb1046 0xbd2013c05b0042 0x4740438091012e 0x7341764027804e) (w 0x54c0e089bb091e 0x208c443808b148a 0x20fc02d8021110a 0x221202dc0eb004e))) (q (q (w 0x19e01387c301fe 0x1c8a02dc0eb00b6 0x7ac00c4027804e 0x5440e982010492) (w 0x3ac045805b004e 0x38a013c0eb00ce 0x1be202dc18b039e 0x3603a848f001a)) (q (w 0x19e24781610df1 0xf203fc1b508ed 0x70409f403d80ee 0x136247804c810f) (w 0x13e20b804f01d9 0x16c048c1dd01cd 0x22c11b84a708d2 0x233c4dd40978316))))) (q (q (q (q (w 0x21c01c832f04d6 0x6a056c48f0382 0x22543ce88b50b0a 0x38e261888a8037) (w 0x1d144a2804100d2 0x3b618d857f0c12 0x3b40e085890939 0x6e00c84170036)) (q (w 0x1e8404d822b0b29 0x27e0a8834f013e 0x3d400c81410036 0x20ba076c0270042) (w 0x2ac04d834f0986 0x6440a088211052 0x3b4412877d0032 0x6ea055c0eb004e))) (q (q (w 0x27c10440eb8316 0x2ac00c8051001a 0x192c0de807e801b 0x183c22b865d048e) (w 0x189c31085670236 0x83c2d68da913d6 0x1d7436d86bb127e 0x1ad44a280411266)) (q (w 0x1fe18d80210b9e 0x27e1858af301f9 0x130c052804d117d 0x1fc04f88e70157) (w 0x1ad402889450e4a 0xbbc2e782ff0032 0xc6c010800d0516 0x38c05a400d804e)))) (q (q (q (w 0x18243a28725008a 0x2e4204fc57f0a8a 0x118408a82310456 0x27c06b8087061a) (w 0x14403a8507082e 0x21142c280b4813f 0x12a402f82990f02 0x1440048141013e)) (q (w 0x2601380210032 0x7c00c80a50029 0x34326800910aa 0x211402f804e8013) (w 0x23bc2c281c1009a 0x64028820f015e 0x2154055801e802b 0x2400c8051002a))) (q (q (w 0x26010800d0c9a 0x9c0c880970f81 0x243b887c50fb2 0x168415d84a6801b) (w 0x6440458237001a 0x1f143b8801900a2 0x3601380090fb2 0x28c2bf80ad0035)) (q (w 0x1443e0800d00d2 0x1f1401080190322 0x9c00487d90ee2 0xa2a006c0090f7a) (w 0xc6c006836b00fe 0x3600487d9004e 0x62c02d806d0121 0x5604587c1046e)))))) (q (q (q (q (q (w 0x14400e81eb0bf1 0x142c6848f00ea 0x5435187c90032 0x1f22002c0770f8a) (w 0x16140288965001e 0x1403480190afe 0x163de87710f8a 0x15f40e0823109fd)) (q (w 0x140578a4b0032 0x243ec800d0f7e 0x243de8021004e 0x109a002c0270226) (w 0x1841f5400989ee 0x5444b7400d80d6 0x150c29e848f001f 0x6e19c8192802b))) (q (q (w 0x6da013c1eb0685 0x6a411a8019092a 0x54410181e7041a 0x79c00d404d800a) (w 0x8d446f80188037 0x134002820303ce 0x14601f8820809b 0x12c04d834f12dd)) (q (w 0x33c11a801501a6 0x92200ac0050672 0x7ac013800f801e 0xce411a801511fe) (w 0x5600c804d000a 0x7ac0138235001d 0xbe400a82410cae 0x1602680050032)))) (q (q (q (w 0x1f62006c1f70019 0x21544738ab50036 0xbcc0a48030801f 0x2745d880b8802b) (w 0x1640ea805a8037 0xc60e08668804f 0x1360c580c1004d 0x1e2442c8b0d0259)) (q (w 0x1afc3a2888710e6 0x1663a389490ea2 0xa2408a81c70b45 0x13414f80291716) (w 0x78443e405f8032 0x130443b857f00ff 0x16602c84c70c12 0x314048c9ff132d))) (q (q (w 0x1942c6837f0d6e 0x1f0c02f8058812f 0x345a02cc0191046 0x16140e088770e1e) (w 0x1e24034857d0afe 0x208c00c805910e6 0x13240024059910e 0x14010805900bf)) (q (w 0x27e280846280b3 0xc3c22881710075 0xa45c684a30446 0x1346b4814d053e) (w 0x20a412d80651042 0xee060877d0c9a 0x9a051c3c9033d 0x9e06088210316))))) (q (q (q (q (w 0x296275836d0c4d 0x62c0a1806d00b5 0x2e340e3806e80b7 0x2084013829f0052) (w 0x1be3be864d04b6 0x17f430680f91851 0x84c3a384e909ca 0xa743048879125a)) (q (w 0xdb443c40ab80ee 0x1ef4055803b09d6 0x8c112403b8156 0xf434f82df071a) (w 0x84c44b85090cfa 0x1d4435f83110416 0x288c3a2894514da 0x1dc30487471292))) (q (q (w 0x94c0ba8b768047 0x1942c68143009a 0x8c445885b1ada 0x1d144a280c100ea) (w 0x288c188820513c6 0x1afc03b87471292 0x169403786090ea2 0xcdc0f140238076)) (q (w 0x16c41e885f0157 0x288c18882050046 0x1afc03b807513c6 0x18243a389490ea2) (w 0x8e01d85a500de 0xb45368b9d01e5 0x2b64a2807705fe 0xf5418c83050001)))) (q (q (q (w 0x11404240018622 0x154c46580410f26 0x142433f8001040a 0x25a000c725128a) (w 0x44458841066e 0x25240118619015a 0x1d443a386bf137e 0x1bc03b86090e8a)) (q (w 0x601d85a500ea 0x87444a83f503c1 0x1942c682530982 0x1d453680691116) (w 0x1d1439286cb0032 0x25245118311040a 0xdb427586090e8e 0xb72011cc650d7e))) (q (q (w 0x181403486b30106 0x222c055884080df 0xc44102802300de 0x1d1c4a48c231446) (w 0x1afc27580190c12 0x24ec1e88d1f0572 0x8e1b681bf18ca 0x2fc09e8b890a15)) (q (w 0x14bc0b381650982 0x308c41a80a70142 0x1d1c3a789490e2e 0x13ac3048d9f17f6) (w 0xf4468f82b90d2e 0xdb40df8c651276 0x169c00080230c9a 0x64263803b0b56)))))))) (q (q (q (q (q (q (q (w 0x184402d87c08003 0x252410285091196 0x1d443a384450d7e 0x169403b86090e8a) (w 0x8e3de87710f8a 0x1dc401180690f79 0x131c01d80010f8a 0x94a000c01900ea)) (q (w 0xb7c10e830d0266 0x8e0e087e90176 0xee44586c71129 0x84c10580230cfa) (w 0x24f401684c1040a 0x1d8c4a286bf0082 0x8e18d80770eae 0x217a02dc0c70235))) (q (q (w 0x130402688650062 0x2a54313804d89c6 0x1be03b80750046 0x20e260801f01d1) (w 0x28c5f4406f80de 0x21632586f10e16 0x130401d8159009a 0x1c5c36d804117f6)) (q (w 0x1ad435e8933128a 0xbfc011802d1846 0x16ac2d380770636 0x1bc2d285f50906) (w 0x155404180750382 0x16142bf857d00de 0xa41f18b8c8047 0x6440138821053e)))) (q (q (q (w 0x8c3be864d104a 0x27a011c57f0032 0x16cc013c033014e 0x1c5c0208d1f070a) (w 0x1d8401d89451276 0x29426087570ec6 0xc6c00c81c102ae 0x308c01d80848067)) (q (w 0x1d74260804117f6 0x24cc4a287170db6 0xb424186b50d7a 0x169c2d585550bea) (w 0xc6c17f80330b4a 0x15fc0e085850afa 0x20c1b684eb0032 0xae401387f28067))) (q (q (w 0x347c5fd8027870a 0x1d8c3b0893b0e2e 0x1361b68157014a 0x59c0b280bf0279) (w 0x2fec1e883c70142 0x13ac49d86971a3e 0xdb46118d9f037e 0x2fec1c7898880df)) (q (w 0x1c6c231850b0332 0x192c349870b00de 0xdb46118a230c0a 0xf42037c4eb0982) (w 0x1c5c68f8bfb004e 0x1bc3b187611276 0x17d424184c10076 0x1342d285a70b56))))) (q (q (q (q (w 0x640e080750efa 0xcc326836d037e 0x15f400c80750046 0x1f3a011c5850afe) (w 0x9e00c84c10062 0xc611885791219 0x8c3e4857f004d 0x1401080010b0a)) (q (w 0x1b1c4bd400180b2 0x1f64011c4c7117e 0xb7c0328960804f 0x82c263867d117e) (w 0x11c4a282050426 0x268c2bf874500a6 0x1ec441c8077004e 0x9e03a87d91152))) (q (q (w 0x15ac25884a10b85 0x87454c859b0ada 0x1a14032858d04a6 0x195432c88bf0e66) (w 0x82c06a838d098e 0x11c01e82050426 0x1ec403b82ff00a6 0x151400c87d91152)) (q (w 0x1d1439289450afe 0x9c01188391346 0x8e00c80750fb2 0x8c013c0e510a9) (w 0x1401080010fb2 0x272000c05f00b2 0xa2a011c1d50392 0x1fc43b4033823e)))) (q (q (q (w 0x29a42c284c1007b 0x83c2d688f30092 0x13626086b88093 0x6441182c30092) (w 0x1444380210002 0x294a024c00504be 0x16b410782ff00b6 0x7844bd40598106)) (q (w 0x83c0298585117e 0xcc02c87b10d2a 0x9e0198059004e 0xce42280df009d) (w 0x6400080270041 0x1f42013c0050092 0x1d7427484e51b52 0x1dc44998a530db6))) (q (q (w 0xc47982ff0f8a 0x1614057404f89aa 0xc426487bd0f92 0xc40f40318382) (w 0x9ec29940538f7e 0x16b402780530062 0x640248027011a 0x600080050042)) (q (w 0x90a013c0c1164d 0x15b420780651a1a 0x15fc51e871d0e4a 0x8140f585f30b4a) (w 0xb841bf842b043a 0x151417c819d0b1a 0x40328339000e 0x80a018c0190042)))))) (q (q (q (q (q (w 0xca024c20d0582 0x244c26388bf148a 0xc400280210032 0xf9c4f983e88063) (w 0x68c13840338092 0xaac01c83eb04ba 0x23201cc19d03ea 0x1401085331496)) (q (w 0x76c10140318062 0x1262024c3e707de 0x21c0b780250baa 0x6742c481c105f2) (w 0x3040188001000a 0x14e17c8024809f 0x932027c04f0031 0x3741068863004a))) (q (q (w 0x23202cc5850382 0x1400c8059015e 0x13c01080310002 0x70402988be809f) (w 0x7c17f80e880a7 0x16e27584c114a6 0x162029c4c700a5 0x6402980af00b6)) (q (w 0xc400080050042 0x94489404f809e 0xc400081c105f2 0x9c2018c005009e) (w 0x9c41440598396 0xc441b405b898e 0xb9404a4031809e 0x13e2c38b2712be)))) (q (q (q (w 0x17e03081f70639 0x960e084850049 0xa02037c19d1205 0x75c03083390166) (w 0x1fe01880010182 0x1fe03f808d0009 0xb840af858d0e05 0x131c2d288bf00ca)) (q (w 0x24fc00c8053147a 0x32c437898f0d76 0x1c19c81f7078a 0x84018800500de) (w 0x14e41c800100fe 0x81451681e31205 0x3202037c7d90672 0x23c091407f8b0e))) (q (q (w 0x21619c85890276 0x143ec806f00a5 0x1426480010062 0x1840fb804880a7) (w 0x1240ce80188093 0x9419c87c88093 0x842bf85850032 0x2037c0310002)) (q (w 0x254411b40878672 0xe400c408f81a2 0x1afc4a481a70f82 0x18243a287510e8e) (w 0x1ef43e2877103ee 0xc4010806f010e 0x12400280530002 0x1a201cc0310002))))) (q (q (q (q (w 0xce43de87c50ee2 0xe4000802100de 0x2142ba404980a6 0x1bc2bf88da80df) (w 0x13ac0ce80cb00a2 0x942bf806880df 0x1be0378018810b 0x10ac16880b102bd)) (q (w 0x1634170837f004a 0xcc263882900ca 0x1c0fb83c5033a 0x4018806f0032) (w 0x960298021000a 0x1f1426380850f91 0x943de80190ee2 0x1401080390092))) (q (q (w 0x602980310002 0x2012c16b0695 0x5fa000c0050992 0x286a002c02909be) (w 0x15444340318a2e 0xbc4b340338002 0x83c30487510d7e 0x1534010857f0002)) (q (w 0x14aa01cc033000e 0x126260887d03c2 0x14e19b806500c5 0x18e00080550091) (w 0x239c06085dd129d 0x18c0eb84c10672 0xc2037c0390032 0x150c29e88e7092a)))) (q (q (q (w 0x49412b88bf0986 0x221c24982f90672 0x15401c806f03b2 0x19aa018c0190002) (w 0x1be00080398992 0x42a042c0310119 0x221c249806b0116 0x402a80850fb2)) (q (w 0x1e52018c0310032 0x20a002c273000a 0x83c3b186bf151e 0x4010837113ca) (w 0x4264866b010b 0x25651c87c8810f 0x6404380850f7e 0x1d8c35f8a8f102e))) (q (q (w 0x279426384c9041e 0x4018802106e2 0xffc06881f8810b 0x1afc10783150632) (w 0xdc400089e50ec6 0xc601880850042 0x7c29940859072 0x224a043c28b0982)) (q (w 0xce402d409792c6 0x16e018808703ae 0x14ca02ccc9500b1 0xfc202dc03100b6) (w 0x14c1458493042a 0x15f42bf8547091e 0x53c41140538042 0x14c4fe835106d6))))))) (q (q (q (q (q (q (w 0x14cc01085ad0002 0x16c0428031106e 0x842bf80628063 0x16c263844680b7) (w 0x8410788850f12 0x402a803106de 0x90c01a837e80b7 0x19417c8339009e)) (q (w 0x15fc2c288bf006b 0x111a031c0210afa 0x131c07482a50f3a 0x1afc18c80d10982) (w 0x259c17f86090ea2 0x18c30487510d7e 0x16c1b78021041e 0x16e04680190062))) (q (q (w 0x3a407280950071 0x2a3c26384c9102e 0x413b87630d7e 0x16c00c8021041e) (w 0x18e41c805b8062 0x19144a0857d0069 0xdd42638829010e 0x18c0fe80210002)) (q (w 0xd6018805b106e 0x1f1c1d08015001d 0x215409c8657070a 0x1c0a782f90672) (w 0x221c018836f0032 0x3e01a800100aa 0x13c400b82a11715 0xffc06884a709ee)))) (q (q (q (w 0xa7418a83190b0a 0x1d8c35f85ad041e 0x205c097836f13ca 0x17e200ac0010042) (w 0x4e412586571382 0x53c17c83390b12 0x644c280150926 0x3c40b89e50eae)) (q (w 0xdbc01080350002 0x28f4038400f8062 0x8402585a501a6 0x1aec49f820f117e) (w 0x1f6401082c70996 0x402a88870032 0x5e0078031006a 0xb1c02882610f7d))) (q (q (w 0x2a3c00a820f131e 0x27943b180190d7e 0xdbc0078017102e 0xc40108001041e) (w 0x14c304400f806a 0xdd44f2875d0e92 0x14cc01080011072 0xc401a800f106e)) (q (w 0x1ac04589ba801f 0x75c01340158926 0x99c01b804e802f 0x5a013c9a50f2e) (w 0x1b1c41740178672 0x2b9c15884b68063 0x14e42878a1c806b 0x123c02580d3055a))))) (q (q (q (q (w 0x1f644ca800f0926 0x9442f48168806f 0x129c07087770112 0xb2c127807d081a) (w 0x6bc24a809d059e 0x14f41f6854307e2 0xce4092805f0012 0x1214249803703ca)) (q (w 0x3c0008055110e 0xc243e340378032 0x18403587c1046e 0x1a40f4808b001a) (w 0x400780210c12 0x1f242c287710f8a 0x6424980210016 0x2c3de400d806e))) (q (q (w 0xdcc51b400d801a 0x18ac3b489490a66 0x19c2d285bf0a02 0x3400a804b0686) (w 0x1d400080370c16 0x3600c8493001e 0x18bc09a81370ce5 0x261439e81950682)) (q (w 0xb2413e40158d9a 0x2c2c271853d035e 0x45400a87570097 0x4ac41785e5171a) (w 0xd44004860b0a8a 0x7941f68385029e 0x207c183800100ea 0xce40658051000e)))) (q (q (q (w 0x84249800f00be 0x2e3408a8398809f 0x13c261882f0bca 0x124c0f280091052) (w 0x454025404f801e 0x179400a8b910eae 0x24305800f0952 0x2600083850926)) (q (w 0x211400484c30a0d 0x17c028814f06a2 0x363403a81e507da 0x3c0658007009e) (w 0x842a284930672 0x87c33a80148013 0x3645b385a70086 0x36c06489fd12b6))) (q (q (w 0x15142bf8009008e 0x1440a783510c16 0xfb41c2802100be 0x3634000807503ca) (w 0x3c0658007009e 0x1a2004c4930672 0x211442087810b0a 0x105c2b840158042)) (q (w 0x26144ef84010496 0x162400a8b67128a 0x1c0278d8d0012 0x1440a7835100ea) (w 0x3c02f83390196 0x2600080210926 0x2419c81e50125 0x2600c8037001a)))))) (q (q (q (q (q (w 0x361d880c305a9 0x4004800b0cd5 0x10a4287899c8017 0x8b40064015896e) (w 0x16fc280853b003a 0x182c00780b70c5e 0x5341fe400d8002 0x87419882af0212)) (q (w 0x9a400a840f0ada 0x21640c5800d070a 0x1d140f48725130a 0x208c03486090116) (w 0x3c03a88730f12 0x15142c6848f0002 0x44c01087870afe 0x19aa006c0010cd6))) (q (q (w 0x4005800d1b0e 0x3600c80370012 0x19ac00680030a65 0x2162006c0010012) (w 0x3c03481e900ba 0x18243a28725008a 0x842bf80010a8a 0x1e1c411801590e6)) (q (w 0x76000866b0226 0x3400e81b91b0d 0x2400c866b0016 0x7a005c0370002) (w 0x6420b88a102f2 0x36005801f0952 0x78c35b80911371 0xcdc006858d00ca)))) (q (q (q (w 0x2c007801900ea 0x22c0ec8118801b 0x208c17f80690362 0x1e2443980010042) (w 0x3441f800b006e 0x8400488770b0a 0x10e0ec81ba803b 0x207c03481d901d5)) (q (w 0x2acc1c88a7f1082 0x261402284b70a02 0x26c30487450e4a 0x8400785450afe) (w 0xdb402140478002 0x230c304404b86a2 0x42a3864d104a 0x10c0c58d8c809f))) (q (q (w 0x1e042c280690362 0x3c01088451082 0x13c13680438002 0x12c3058021008e) (w 0x4ac41740478002 0x12bc44a864680a7 0x1c9402280530086 0x15142bf86090e8a)) (q (w 0x116000804b0042 0x26146688561016d 0xe4417f8b67128a 0x1142c4804f0086) (w 0x40108047082e 0x6401b801d0096 0xa6a00ec00d0016 0x9e400d8859111a))))) (q (q (q (q (w 0x17740a583a303a2 0x344c1fd8b8b09e2 0x115409786cd130a 0xbfc0bd801516ce) (w 0x1d4010883f1046 0x1634247800f0002 0x1944dc8409080e 0x1d145ff8252802b)) (q (w 0x15fc4cf8609040a 0xa6c00d40438a8a 0x22342ee81d104f2 0x20841f180fb171a) (w 0x1934412877d0322 0x11541fd8407091e 0xffc00680150086 0x4004818f081e))) (q (q (w 0x1d42c68021006e 0x1944dc8409001e 0x116005801d0032 0x137c212829b007d) (w 0x14ec00d806d0a02 0x52c0e88279013a 0x4bc2ca84f10bba 0xfec070804500ee)) (q (w 0x102400a804308aa 0x26e420783ff080e 0x123c2c68065031e 0x24005800d003a) (w 0x3c000802100ea 0x9ba004c0370032 0x2e073817f00e6 0x2752006c1f700fd)))) (q (q (q (w 0xa041c287c7050e 0x20a200ac33903ee 0x301200dc82f004e 0x301200ec29f0052) (w 0x8bc4a74027828e 0x165400c81110672 0x140408029006a 0x30403c80090002)) (q (w 0xa600781d700c2 0x130401480171221 0xa4c1cd40298012 0x142c381cb03b6) (w 0x3c03080090002 0x1e4013817e800b 0x144574027803a 0x1600484c10f9e))) (q (q (w 0x8dc04785991b39 0x1efc3de800501a2 0x400780290fb2 0x33400840058012) (w 0x23741ef875b065a 0x8a40158089003a 0xa3c04c832912ca 0x7dc1998231050a)) (q (w 0x1840048001000e 0x2a2002c005001e 0x202008c00f00c2 0x20bc00b809b006a) (w 0x3c03080090002 0x4a200bc0c103ae 0xa043a283851272 0x5c17f86090672))))))))) (q (q (q (q (q (q (w 0x3042bf80110982 0x184004802103ae 0x24aa008c005001e 0x45410d815b00da) (w 0xa9a00bc1f700c2 0x1f1c061834b02d6 0x9c0e581db013a 0x1f0411b89bf002e)) (q (w 0x18240f487470fae 0x1f642bf87bd03ee 0x3c03080110ee2 0x400280210a8a) (w 0x9a00ec0070023 0x1f0411b801700b2 0x6c200bc33300c2 0xa3c00b88e30602))) (q (q (w 0x15fc3de8333050a 0x2400e87710fb2 0x14010800f00c2 0x56a002c0110002) (w 0x1f1c04e80c3004a 0x1840e581db04ea 0x5e26480088023 0xf7421e4005800a)) (q (w 0x842d384c70c3a 0x13a427280010c16 0xec3e2401d8012 0x2426084c9098e) (w 0x1f140608096804b 0x3c0308011002e 0x2e9c4ac4011800a 0x15fc2d280190022)))) (q (q (q (w 0x840028001004a 0x443a68ca48023 0x8400280250afe 0x1c26487c48023) (w 0x1400880278012 0x151c2608030800b 0x261405b40118012 0x207c30483910e8a)) (q (w 0xf8400885bf1046 0x4004828d001e 0x2da008c0050066 0xa61c8802d14b6) (w 0xa442281e11095 0xf842df84c1007a 0x4004828d001e 0x16942c285550066))) (q (q (w 0x8a014c0210032 0x11f41f0800b0b8e 0xd4403b8b0d0886 0x2524020801d1616) (w 0x1d1c4a286bf137e 0xa430487450ea2 0x5c33580c10022 0xa3400785a50032)) (q (w 0x1401980010012 0x20bc36389128017 0x20a008c0090982 0x1d8c4a28041017a) (w 0x403b80f10eae 0x2402480238012 0x5c33580110066 0x22140058001000a))))) (q (q (q (q (w 0x5c33580110046 0x1401980010016 0x4600288228017 0x16fc2f9858d1225) (w 0x1d141c88985016e 0x4403a89a3103e 0x2c004828d001e 0xcc01080190b4a)) (q (w 0x3212011c001000a 0x57c2df8a870a0a 0x4004800f10ee 0x842d585a70b4a) (w 0x745858077098e 0x1afc4df89490082 0x1d1c4a28725130a 0x8c30487450ea2))) (q (q (w 0x4004828d0032 0xcc010800b0afe 0x302c3a34019800a 0x19ac3048219018a) (w 0x140198009002e 0x2c2bf85450002 0x22005c0190042 0x1ae401c40198982)) (q (w 0x2418d80010982 0x2200ec00b000a 0xc335831b0106 0x1ec0084003803a) (w 0x2c08f80010012 0x1403780088023 0x40018010803b 0x20a001c00b000a)))) (q (q (q (w 0x209403b80d905fe 0xfe44398055003a 0x84002800307ee 0x1ce2001c0090002) (w 0x4c2be857f130a 0x131c03487cf16ce 0x130417f860b06e6 0x5c3df87d90ee2)) (q (w 0x2400080030042 0x2400080390a66 0x1f245248068800b 0x131c48687d90ee2) (w 0x2400180210992 0x6a002c533000a 0x16142bf80090982 0x5cc028400b8042))) (q (q (w 0x1942c688db0856 0x8419c801b0016 0x2441b84851052 0x131c260800f0006) (w 0x208c00280091072 0x400988be8017 0x4600486c7098e 0x16dc0fd82050019)) (q (w 0x3c00888e7098e 0x400484c10006 0x8142178014801b 0xd441ad802f10de) (w 0x25144a4827700ae 0x15fc30487450e8e 0x84001800f001a 0x2407480090002)))))) (q (q (q (w 0x782006c00b000a 0x1a443b88850afe 0x240018021098e 0x221c43e8789000a) (w 0x24005800d0982 0x2c00380048017 0x24005831b009a 0x25340044005800a)) (q (w 0xe00080550006 0x7c00182110011 0xf14264866b0032 0x12001c0090002) (w 0x1d12003c003004a 0x1c2bf86091a42 0x84420882505fe 0x9c00180050002))) (w 0x1800510e6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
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
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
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
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h28 h44 h56 h58 h59 h60 h64 h84 h106 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2292856 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4000,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u65 Z849 65),Z1724,(R u57 Z2925 57)⟩,⟨⟨(R Z298 u69 69),(R Z4073 u114 114),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1080,(R u101 (R u71 Z2000 71) 101),Z3420⟩,⟨⟨Z525,Z4161,Z525,Z525⟩,(R u57 Z1242 57),Z2382,Z3726⟩,⟨Z702,(R (R Z1551 u90 90) u126 126),Z2650,Z3905⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4018 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,Z935,Z1845,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u7 Z337 7),Z4093,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1119,(R Z2086 u42 42),Z3505⟩,⟨Z578,(R (R Z1365 u28 28) u59 59),Z2430,Z3778⟩,⟨(R u71 Z739 71),Z1581,(R u101 Z2742 101),Z3925⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4036,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z1002 84),(R u37 (R Z1888 u5 5) 37),Z3298⟩,⟨⟨(R u1 Z395 1),Z4113,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u7 Z1146 7),(R u60 (R u44 Z2229 44) 60),Z3572⟩,⟨Z628,Z1470,(R Z2486 u108 108),Z3841⟩,⟨Z775,Z1604,Z2824,Z3944⟩⟩,⟨⟨⟨Z185,Z4054,Z185,Z185⟩,Z1032,(R u101 Z1934 101),Z3328⟩,⟨⟨(R u106 Z470 106),(R Z4141 u114 114),(R u106 Z470 106),(R u106 Z470 106)⟩,Z1210,(R (R Z2325 u105 105) u125 125),Z3632⟩,⟨Z673,Z1510,(R Z2567 u58 58),Z3878⟩,⟨Z801,Z1645,Z2887,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4004,(R u65 Z21 65),(R u65 Z21 65)⟩,Z871,(R u106 Z1753 106),(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64)⟩,⟨⟨(R u7 Z315 7),Z4078,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1101,Z2051,Z3433⟩,⟨Z535,(R u57 Z1250 57),Z2401,Z3746⟩,⟨(R u7 Z707 7),Z1556,(R u84 Z2680 84),Z3909⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4022 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z945 84),(R Z1865 u108 108),Z3211⟩,⟨⟨(R u71 Z361 71),(R Z4099 u126 126),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1123,Z2170,Z3531⟩,⟨(R Z595 u108 108),(R (R Z1389 u89 89) u123 123),(R u44 Z2436 44),Z3789⟩,⟨(R u71 Z746 71),Z1585,Z2762,Z3929⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4040,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z1009 84),(R u101 Z1892 101),(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R u65 Z415 65),Z4119,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1167 71),(R u60 (R u44 Z2242 44) 60),Z3578⟩,⟨Z637,(R (R Z1496 u89 89) u125 125),(R u57 Z2497 57),Z3860⟩,⟨Z785,Z1614,Z2834,Z3948⟩⟩,⟨⟨⟨Z284,(R Z4059 u114 114),Z284,Z284⟩,Z1051,(R u101 Z1938 101),Z3336⟩,⟨⟨(R u106 Z481 106),Z4146,(R u106 Z481 106),(R u106 Z481 106)⟩,Z1217,Z2343,Z3645⟩,⟨Z679,Z1514,(R Z2615 u59 59),Z3882⟩,⟨Z805,Z1655,Z2897,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4009,(R u65 Z26 65),(R u65 Z26 65)⟩,Z883,Z1773,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z321 71),Z4083,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1105,Z2055,Z3445⟩,⟨Z545,(R (R Z1310 u28 28) u58 58),Z2411,Z3756⟩,⟨(R u7 Z716 7),Z1560,Z2700,Z3913⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4027 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z952 84),(R Z1869 u108 108),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z366 71),Z4103,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1128,Z2185,Z3547⟩,⟨Z599,(R (R Z1393 u89 89) u123 123),Z2463,Z3820⟩,⟨Z754,Z1590,(R Z2776 u56 56),(R Z3935 u126 126)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4045,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u84 Z1018 84),(R u101 Z1899 101),Z3317⟩,⟨⟨Z440,Z4123,Z440,Z440⟩,(R u71 Z1174 71),(R u37 Z2278 37),Z3593⟩,⟨(R Z647 u69 69),Z1500,Z2547,Z3864⟩,⟨Z791,(R (R Z1632 u28 28) u64 64),Z2841,Z3953⟩⟩,⟨⟨⟨Z289,Z4064,Z289,Z289⟩,Z1060,Z1957,Z3352⟩,⟨⟨Z496,(R Z4151 u126 126),Z496,Z496⟩,Z1222,(R u106 Z2356 106),Z3665⟩,⟨Z687,Z1518,(R (R Z2641 u113 113) u123 123),Z3895⟩,⟨Z811,Z1659,Z2906,Z3972⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4013 u56 56),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z902 84),Z1814,Z3166⟩,⟨⟨(R u71 Z331 71),Z4089,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1109,Z2059,Z3469⟩,⟨(R u44 Z559 44),(R (R Z1314 u28 28) u58 58),Z2418,Z3763⟩,⟨(R u7 Z723 7),Z1568,(R u37 Z2714 37),Z3919⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4032 u90 90) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,Z969,(R u37 Z1876 37),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z386,(R Z4108 u114 114),Z386,Z386⟩,(R u7 Z1137 7),(R (R Z2218 u105 105) u108 108),Z3566⟩,⟨Z611,(R u84 Z1437 84),(R Z2482 u108 108),Z3825⟩,⟨Z768,Z1595,(R (R Z2801 u114 114) u126 126),Z3939⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4050,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1022 84),(R u37 Z1911 37),Z3323⟩,⟨⟨Z454,(R Z4129 u126 126),Z454,Z454⟩,Z1184,(R u37 Z2291 37),Z3615⟩,⟨Z656,Z1505,(R Z2562 u58 58),Z3874⟩,⟨Z797,Z1638,Z2853,(R Z3958 u126 126)⟩⟩,⟨⟨⟨Z293,Z4068,Z293,Z293⟩,(R Z1073 u69 69),(R u37 (R u7 Z1974 7) 37),Z3388⟩,⟨⟨Z519,(R (R Z4156 u114 114) u126 126),Z519,Z519⟩,(R u84 Z1226 84),(R u106 Z2368 106),Z3701⟩,⟨Z696,Z1529,(R Z2645 u123 123),Z3901⟩,⟨(R u1 Z821 1),(R u37 (R u1 Z1678 1) 37),Z2910,(R Z3976 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4001,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z859 u89 89) u113 113),Z1728,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z303 7),Z4074,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1083,Z2011,Z3424⟩,⟨⟨Z526,(R (R Z4163 u56 56) u126 126),Z526,Z526⟩,(R u57 Z1244 57),Z2385,Z3727⟩,⟨Z703,(R (R Z1552 u90 90) u126 126),(R u60 Z2655 60),Z3906⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4019 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z938 u20 20),Z1848,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u7 Z340 7),Z4094,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1120,(R u122 (R u106 Z2160 106) 122),Z3506⟩,⟨Z583,(R (R Z1366 u28 28) u59 59),Z2432,Z3780⟩,⟨(R u71 Z740 71),Z1582,(R (R Z2748 u113 113) u125 125),Z3926⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4037,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z1003 84),(R u101 Z1889 101),Z3299⟩,⟨⟨(R u1 Z396 1),Z4116,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1148 7),(R u60 (R u44 Z2231 44) 60),Z3574⟩,⟨Z629,Z1472,(R Z2487 u108 108),Z3854⟩,⟨Z777,Z1605,(R Z2829 u56 56),Z3945⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4055,(R u84 Z186 84),(R u84 Z186 84)⟩,(R Z1046 u5 5),(R u101 Z1935 101),Z3331⟩,⟨⟨(R u106 Z473 106),Z4142,(R u106 Z473 106),(R u106 Z473 106)⟩,Z1212,Z2329,Z3635⟩,⟨Z675,Z1511,Z2594,Z3879⟩,⟨Z802,Z1651,Z2889,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4005,(R u65 Z22 65),(R u65 Z22 65)⟩,Z873,(R u106 Z1756 106),(R u57 Z3106 57)⟩,⟨⟨(R u7 Z316 7),Z4079,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1102,Z2052,Z3434⟩,⟨Z538,(R u57 Z1251 57),Z2404,Z3752⟩,⟨(R u7 Z710 7),Z1557,(R u84 Z2683 84),Z3910⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4023 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z947 84),(R Z1866 u108 108),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u71 Z362 71),(R Z4100 u126 126),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1124,(R u44 Z2171 44),Z3534⟩,⟨(R Z596 u108 108),(R (R Z1390 u89 89) u123 123),(R u44 Z2442 44),Z3810⟩,⟨(R u71 Z748 71),Z1586,Z2770,Z3930⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4042,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z1011 84),(R u101 Z1895 101),(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R u65 Z418 65),(R Z4120 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1169 71),(R u60 (R u44 Z2243 44) 60),Z3579⟩,⟨Z638,(R Z1497 u125 125),(R u57 Z2503 57),Z3861⟩,⟨Z787,(R (R Z1628 u28 28) u64 64),Z2836,Z3949⟩⟩,⟨⟨⟨Z285,Z4060,Z285,Z285⟩,Z1053,(R u101 Z1939 101),Z3337⟩,⟨⟨(R u106 Z484 106),(R Z4147 u114 114),(R u106 Z484 106),(R u106 Z484 106)⟩,(R u84 Z1219 84),Z2345,Z3651⟩,⟨Z680,Z1515,(R Z2616 u59 59),Z3883⟩,⟨Z806,Z1656,Z2900,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4010,(R u65 Z31 65),(R u65 Z31 65)⟩,Z884,Z1787,(R u57 Z3116 57)⟩,⟨⟨(R u71 Z322 71),Z4084,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1106,Z2056,Z3449⟩,⟨Z546,(R (R Z1311 u28 28) u58 58),Z2412,Z3757⟩,⟨(R u7 Z719 7),Z1562,(R u37 Z2703 37),Z3915⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4028 u90 90) u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,Z956,(R Z1870 u108 108),Z3247⟩,⟨⟨(R u71 Z367 71),Z4104,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1129,(R Z2196 u59 59),Z3551⟩,⟨Z602,(R u84 Z1425 84),Z2469,Z3821⟩,⟨Z758,Z1591,Z2783,(R Z3936 u126 126)⟩⟩,⟨⟨⟨Z178,(R Z4046 u56 56),Z178,Z178⟩,(R u84 Z1019 84),(R u101 Z1901 101),Z3319⟩,⟨⟨Z443,(R Z4124 u56 56),Z443,Z443⟩,(R u71 Z1175 71),(R u37 Z2281 37),Z3596⟩,⟨(R Z651 u69 69),Z1501,Z2548,Z3866⟩,⟨Z794,Z1634,Z2843,(R Z3954 u114 114)⟩⟩,⟨⟨⟨Z290,Z4065,Z290,Z290⟩,Z1064,Z1958,Z3382⟩,⟨⟨Z503,Z4152,Z503,Z503⟩,Z1223,Z2359,Z3666⟩,⟨Z689,Z1519,(R (R Z2642 u113 113) u123 123),Z3896⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1666 1) 37),Z2907,Z3973⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4015 u126 126),Z35,Z35⟩,(R (R Z915 u90 90) u114 114),Z1817,Z3167⟩,⟨⟨(R u71 Z332 71),Z4090,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1110,Z2061,Z3488⟩,⟨(R Z567 u28 28),Z1341,Z2420,Z3764⟩,⟨(R u7 Z725 7),Z1569,(R u37 Z2716 37),Z3920⟩⟩,⟨⟨⟨Z87,(R Z4033 u90 90),Z87,Z87⟩,(R u84 Z998 84),(R u37 Z1879 37),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z387,Z4109,Z387,Z387⟩,(R u7 Z1139 7),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3568⟩,⟨(R Z621 u5 5),(R (R Z1443 u90 90) u124 124),(R Z2483 u108 108),Z3830⟩,⟨Z770,Z1597,(R (R Z2804 u114 114) u126 126),Z3941⟩⟩,⟨⟨⟨Z182,Z4051,Z182,Z182⟩,Z1023,(R u37 Z1913 37),Z3324⟩,⟨⟨Z457,Z4130,Z457,Z457⟩,Z1196,(R u101 Z2304 101),Z3616⟩,⟨Z659,Z1506,(R Z2563 u58 58),Z3875⟩,⟨Z798,Z1639,Z2855,Z3959⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4069,(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z1075 u69 69),(R u101 (R u71 Z1988 71) 101),Z3390⟩,⟨⟨Z520,(R Z4157 u114 114),Z520,Z520⟩,(R u84 Z1227 84),Z2370,Z3703⟩,⟨Z699,Z1534,(R (R Z2646 u113 113) u123 123),Z3902⟩,⟨(R u1 Z823 1),(R u101 (R u65 Z1692 65) 101),Z2911,(R Z3978 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4002,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z864,(R Z1734 u42 42),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z304 7),(R Z4075 u56 56),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1088,Z2048,Z3427⟩,⟨⟨Z529,(R Z4164 u56 56),Z529,Z529⟩,(R u57 Z1245 57),Z2388,Z3732⟩,⟨Z704,Z1553,(R u60 Z2661 60),Z3907⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4020 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z940 u20 20),Z1856,(R Z3183 u58 58)⟩,⟨⟨(R u7 Z342 7),(R Z4095 u56 56),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1121,(R u106 Z2161 106),Z3524⟩,⟨Z593,Z1384,Z2434,Z3784⟩,⟨(R u71 Z742 71),Z1583,Z2753,(R Z3927 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4038,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z1004 84),(R u101 Z1890 101),Z3300⟩,⟨⟨(R u1 Z398 1),Z4117,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1149 7),(R u60 (R u44 Z2233 44) 60),Z3575⟩,⟨Z631,Z1487,(R u57 Z2490 57),Z3858⟩,⟨Z778,Z1606,(R Z2830 u56 56),Z3946⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4057,(R u84 Z187 84),(R u84 Z187 84)⟩,(R Z1049 u5 5),(R u101 Z1936 101),Z3333⟩,⟨⟨Z477,(R Z4143 u56 56),Z477,Z477⟩,(R u84 Z1213 84),Z2332,Z3641⟩,⟨Z676,Z1512,Z2601,Z3880⟩,⟨Z803,Z1653,Z2894,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4006,(R u65 Z23 65),(R u65 Z23 65)⟩,Z881,(R Z1761 u114 114),(R u57 Z3110 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4080,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1103,Z2053,Z3439⟩,⟨Z540,Z1296,Z2408,Z3753⟩,⟨(R u7 Z713 7),Z1558,(R u84 Z2692 84),Z3911⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4024 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z948 84),Z1867,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u71 Z364 71),Z4101,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1125,(R u44 Z2177 44),Z3545⟩,⟨(R Z597 u108 108),(R (R Z1391 u89 89) u123 123),(R u44 Z2448 44),Z3813⟩,⟨(R u71 Z749 71),Z1588,Z2771,(R Z3931 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4043,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1012 84),(R u101 Z1896 101),(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R u65 Z424 65),(R Z4121 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1171 71),(R u44 (R Z2245 u42 42) 44),Z3589⟩,⟨Z641,(R (R Z1498 u89 89) u125 125),Z2542,Z3862⟩,⟨Z788,(R (R Z1629 u28 28) u64 64),Z2837,Z3950⟩⟩,⟨⟨⟨Z287,(R Z4061 u56 56),Z287,Z287⟩,Z1054,(R u101 Z1940 101),Z3339⟩,⟨⟨(R Z487 u90 90),Z4148,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u84 Z1220 84),Z2349,Z3661⟩,⟨Z682,Z1516,(R Z2618 u59 59),Z3885⟩,⟨Z808,Z1657,Z2902,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4011 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z887 u20 20),Z1799,(R u57 Z3117 57)⟩,⟨⟨(R u71 Z327 71),Z4087,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1107,Z2057,Z3456⟩,⟨(R u44 Z550 44),(R (R Z1312 u28 28) u58 58),Z2414,Z3759⟩,⟨(R u7 Z720 7),Z1563,(R u37 Z2710 37),Z3916⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4029 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,Z958,(R u37 Z1873 37),Z3257⟩,⟨⟨(R u71 Z368 71),Z4106,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1132 7),Z2214,Z3563⟩,⟨Z605,Z1426,Z2475,Z3823⟩,⟨Z761,Z1592,Z2795,Z3937⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4048 u126 126),(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z1020 84),(R u101 (R Z1904 u69 69) 101),Z3321⟩,⟨⟨Z446,(R Z4125 u56 56),Z446,Z446⟩,Z1177,(R u37 Z2285 37),Z3613⟩,⟨Z652,Z1502,Z2554,Z3868⟩,⟨Z795,Z1636,Z2847,Z3955⟩⟩,⟨⟨⟨Z291,Z4066,Z291,Z291⟩,Z1067,(R u37 (R u7 Z1971 7) 37),Z3384⟩,⟨⟨Z512,(R Z4153 u114 114),Z512,Z512⟩,Z1224,(R u106 Z2362 106),Z3670⟩,⟨Z693,Z1520,(R Z2643 u113 113),Z3897⟩,⟨(R u1 Z817 1),(R u37 (R u1 Z1672 1) 37),Z2908,(R Z3974 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4016,(R u1 Z38 1),(R u1 Z38 1)⟩,Z917,Z1818,Z3178⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4091 u114 114),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1111,(R u57 Z2076 57),Z3500⟩,⟨Z574,(R (R Z1363 u28 28) u59 59),Z2424,Z3775⟩,⟨(R u71 Z733 71),Z1571,(R u101 Z2729 101),Z3923⟩⟩,⟨⟨⟨Z88,Z4034,Z88,Z88⟩,(R u84 Z1000 84),(R u37 Z1880 37),(R Z3262 u123 123)⟩,⟨⟨(R u1 Z389 1),(R Z4110 u56 56),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1141 7),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3569⟩,⟨(R Z625 u5 5),Z1447,(R Z2484 u108 108),Z3833⟩,⟨Z772,Z1598,(R (R Z2805 u114 114) u126 126),(R Z3942 u90 90)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4052,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1025,(R u101 Z1932 101),Z3325⟩,⟨⟨(R Z462 u42 42),Z4131,(R Z462 u42 42),(R Z462 u42 42)⟩,(R (R Z1205 u20 20) u56 56),(R u101 Z2311 101),Z3619⟩,⟨Z663,Z1507,(R Z2565 u58 58),Z3876⟩,⟨Z799,Z1641,Z2858,Z3961⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4071,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1076,(R u101 (R u71 Z1997 71) 101),Z3412⟩,⟨⟨Z522,(R Z4158 u56 56),Z522,Z522⟩,Z1228,(R u106 Z2373 106),Z3706⟩,⟨Z700,Z1540,Z2647,(R Z3903 u90 90)⟩,⟨(R u65 Z840 65),(R u101 (R u65 Z1698 65) 101),(R u57 Z2923 57),Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4003,(R u65 Z19 65),(R u65 Z19 65)⟩,Z869,(R u106 Z1749 106),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u7 Z306 7),(R Z4077 u126 126),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1089,Z2049,Z3430⟩,⟨⟨Z531,(R Z4167 u126 126),Z531,Z531⟩,(R u57 Z1248 57),Z2394,Z3742⟩,⟨Z705,Z1554,Z2679,Z3908⟩⟩,⟨⟨⟨Z61,(R Z4021 u90 90),Z61,Z61⟩,(R u84 Z944 84),Z1857,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u7 Z344 7),(R Z4096 u56 56),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1122,(R (R u106 (R Z2165 u105 105) 106) u108 108),Z3525⟩,⟨(R Z594 u108 108),(R Z1388 u89 89),Z2435,Z3787⟩,⟨(R u71 Z745 71),Z1584,Z2758,(R Z3928 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4039,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z1005 84),(R u101 Z1891 101),Z3310⟩,⟨⟨(R u1 Z402 1),Z4118,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u71 Z1163 71),(R u60 (R u44 Z2240 44) 60),Z3577⟩,⟨Z635,(R (R Z1495 u89 89) u125 125),(R u57 Z2493 57),Z3859⟩,⟨Z780,Z1608,Z2833,Z3947⟩⟩,⟨⟨⟨Z189,Z4058,Z189,Z189⟩,Z1050,(R u101 Z1937 101),Z3335⟩,⟨⟨(R u106 Z479 106),(R Z4145 u126 126),(R u106 Z479 106),(R u106 Z479 106)⟩,(R u84 Z1215 84),Z2339,Z3644⟩,⟨Z678,Z1513,Z2607,Z3881⟩,⟨Z804,Z1654,Z2896,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4007,(R u65 Z25 65),(R u65 Z25 65)⟩,Z882,Z1765,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z320 71),Z4082,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1104,Z2054,Z3443⟩,⟨Z541,Z1305,Z2409,Z3755⟩,⟨(R u7 Z714 7),Z1559,(R (R Z2694 u114 114) u124 124),Z3912⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4026 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z950 84),(R Z1868 u108 108),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u71 Z365 71),Z4102,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1126,Z2183,Z3546⟩,⟨(R Z598 u108 108),(R Z1392 u123 123),(R Z2459 u64 64),Z3817⟩,⟨(R u71 Z751 71),Z1589,Z2773,(R Z3932 u56 56)⟩⟩,⟨⟨⟨Z141,(R Z4044 u114 114),Z141,Z141⟩,(R u84 Z1017 84),(R u101 Z1898 101),(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4122,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u71 Z1172 71),Z2276,Z3591⟩,⟨Z644,(R (R Z1499 u89 89) u125 125),Z2545,Z3863⟩,⟨Z790,(R Z1630 u64 64),Z2839,Z3952⟩⟩,⟨⟨⟨Z288,(R Z4063 u126 126),Z288,Z288⟩,Z1058,(R u101 Z1941 101),Z3341⟩,⟨⟨Z493,(R Z4149 u56 56),Z493,Z493⟩,(R u84 Z1221 84),(R Z2351 u42 42),Z3663⟩,⟨Z683,Z1517,Z2639,Z3886⟩,⟨Z809,Z1658,Z2903,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4012,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z891 84),Z1813,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z330 71),Z4088,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1108,Z2058,Z3458⟩,⟨(R u44 Z553 44),(R Z1313 u58 58),Z2415,Z3762⟩,⟨(R u7 Z722 7),Z1566,(R u37 Z2712 37),Z3918⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4030 u56 56) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,Z961,(R u37 Z1875 37),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 Z369 71),Z4107,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1135 7),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3564⟩,⟨Z609,(R u84 Z1428 84),Z2476,Z3824⟩,⟨Z764,Z1594,(R (R Z2800 u114 114) u126 126),Z3938⟩⟩,⟨⟨⟨Z180,Z4049,Z180,Z180⟩,(R u84 Z1021 84),(R u37 Z1910 37),Z3322⟩,⟨⟨Z452,(R Z4128 u126 126),Z452,Z452⟩,Z1182,(R u37 Z2287 37),Z3614⟩,⟨Z653,Z1504,Z2560,Z3873⟩,⟨Z796,Z1637,Z2850,(R Z3956 u56 56)⟩⟩,⟨⟨⟨Z292,Z4067,Z292,Z292⟩,(R Z1072 u69 69),(R u37 (R u7 Z1973 7) 37),Z3385⟩,⟨⟨Z515,(R (R Z4154 u56 56) u114 114),Z515,Z515⟩,(R u84 Z1225 84),(R u106 Z2366 106),Z3699⟩,⟨Z694,Z1528,(R (R Z2644 u113 113) u123 123),Z3898⟩,⟨(R u1 Z819 1),(R u37 (R u1 Z1677 1) 37),Z2909,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4017 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,Z932,(R u44 Z1820 44),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z334,(R Z4092 u114 114),Z334,Z334⟩,Z1112,(R u57 Z2080 57),Z3501⟩,⟨Z577,(R (R Z1364 u28 28) u59 59),Z2427,Z3776⟩,⟨(R u71 Z736 71),Z1580,(R u101 Z2736 101),Z3924⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4035,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z1001 84),(R u37 Z1885 37),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u1 Z392 1),(R Z4112 u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1145 7),(R (R Z2222 u105 105) u123 123),Z3570⟩,⟨Z626,Z1469,Z2485,Z3835⟩,⟨Z774,Z1603,Z2806,Z3943⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4053,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1028,(R u101 Z1933 101),Z3327⟩,⟨⟨Z467,Z4140,Z467,Z467⟩,(R u84 Z1209 84),(R u101 Z2317 101),Z3620⟩,⟨Z665,Z1509,(R Z2566 u58 58),Z3877⟩,⟨Z800,Z1642,Z2886,(R Z3962 u90 90)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4072,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1077,(R u101 (R u71 Z1999 71) 101),Z3415⟩,⟨⟨Z523,(R Z4160 u126 126),Z523,Z523⟩,(R u57 Z1239 57),(R Z2379 u126 126),Z3722⟩,⟨Z701,(R (R Z1549 u90 90) u126 126),(R u60 Z2649 60),(R Z3904 u90 90)⟩,⟨(R u65 Z843 65),Z1712,(R u57 Z2924 57),(R Z3999 u90 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
