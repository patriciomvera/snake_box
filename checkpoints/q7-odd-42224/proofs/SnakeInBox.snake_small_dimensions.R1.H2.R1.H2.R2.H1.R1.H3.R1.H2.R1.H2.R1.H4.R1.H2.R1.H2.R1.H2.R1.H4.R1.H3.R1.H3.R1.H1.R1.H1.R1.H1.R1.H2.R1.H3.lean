import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2460461 : Store4 := (node (node (node (node (node (node (lf 1161964990027055108) (lf 117661166649416) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 105015911211163) (lf 53332555735073) (lf 3293443)) (node (lf 1286293) (lf 117111747322053) (lf 15638241481) (lf 3506497)) (node (lf 18144022470681) (lf 62128917192777) (lf 140203773485287) (lf 3441021)) (node (lf 59926672416781) (lf 6376087579) (lf 8523833451) (lf 11543371820))) (node (node (node (lf 15944059559941) (lf 15435874383) (lf 15944059559941) (lf 15944059559941)) (lf 12685107373) (lf 15772475619) (lf 3260687)) (node (lf 50031738724379) (lf 110514274869385) (lf 68727060930667) (lf 3244369)) (node (lf 2617548835) (lf 12470404365078758056002) (lf 13577312604388730732592) (lf 14362001415)) (node (lf 3288719399) (lf 68725987057741) (lf 1711436586065559612) (lf 1695798))) (node (node (node (lf 1302673) (lf 138552693194836) (lf 1302673) (lf 1302673)) (lf 35738356211743) (lf 61029942616103) (lf 3522845)) (node (lf 85837127663781805736230924) (lf 1794255) (lf 130307900350637) (lf 3391845)) (node (lf 15436464295) (lf 1761367) (lf 1007699) (lf 1695768)) (node (lf 1450033) (lf 123709890928845) (lf 14093884496544902529086) (lf 125356808634426))) (node (node (node (lf 10805715081) (lf 131956697071716) (lf 10805715081) (lf 10805715081)) (lf 1441187619047702560) (lf 66527500755045) (lf 3326257)) (node (lf 2080595991) (lf 15906611405) (lf 9298240007367613317292) (lf 3482023)) (node (lf 10994736874783114616866) (lf 5839069209) (lf 8121147479) (lf 10469629980)) (node (lf 1548453) (lf 69825498701855) (lf 9445881521099197104318) (lf 983104)))) (node (node (node (node (lf 4630618117) (lf 131954818023496) (lf 4630618117) (lf 4630618117)) (lf 1126003273486385306) (lf 141302345490641) (lf 3416479)) (node (lf 1237015) (lf 116561924391109) (lf 7315742763) (lf 3227973)) (node (lf 35736342732825) (lf 101553901283135817486237712) (lf 1974385) (lf 3359103)) (node (lf 90673421238059478307602444) (lf 16846135515) (lf 17114833147) (lf 123156845821996))) (node (node (node (lf 42334217805837) (lf 983119) (lf 42334217805837) (lf 42334217805837)) (lf 139100906021037) (lf 13134568226422340206660) (lf 3490065)) (node (lf 12550643867) (lf 8560226109437932765320) (lf 62129722662989) (lf 3424597)) (node (lf 55528357404707) (lf 14698602707) (lf 132507192074417) (lf 16107044871)) (node (lf 7449468971) (lf 51132995575837) (lf 139105067049149) (lf 15301640246))) (node (node (node (lf 1695919) (lf 126458199326806) (lf 1695919) (lf 1695919)) (lf 34638576148511) (lf 131407277777123) (lf 3211559)) (node (lf 121508719730843) (lf 1679437) (lf 132507057823917) (lf 3408231)) (node (lf 1450151) (lf 999917328870719638) (lf 679987) (lf 15301640216)) (node (lf 62126769446957) (lf 123709890863261) (lf 115457101795695841518534718) (lf 138550948364346))) (node (node (node (lf 7674638256168252833928) (lf 131956831289446) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 565315) (lf 66528037642341) (lf 3473719)) (node (lf 6375596055) (lf 1695823) (lf 69826572574823) (lf 3252619)) (node (lf 102266259734699) (lf 8120868937) (lf 8523800631) (lf 123155772080156)) (node (lf 30239992635415) (lf 123710025195679) (lf 141304359002337) (lf 14227767363)))) (node (node (node (node (lf 319495) (lf 14227767375) (lf 319495) (lf 319495)) (lf 35738222026781) (lf 9445746397716005126304) (lf 3178761)) (node (lf 14429708439) (lf 1630279) (lf 15906726115) (lf 3342663)) (node (lf 53330676293657) (lf 132506252353737) (lf 62129856716849) (lf 3473791)) (node (lf 130304812884139) (lf 14967070875) (lf 17114816747) (lf 11543707692))) (node (node (node (lf 112711552966797) (lf 17046683727) (lf 112711552966797) (lf 112711552966797)) (lf 16980091037) (lf 130307497681093) (lf 3424537)) (node (lf 14698373275) (lf 745549) (lf 68726792429645) (lf 3211615)) (node (lf 15369347237) (lf 6241820741) (lf 8892402629997261095088) (lf 10469212184)) (node (lf 12819243183) (lf 105181121517887267174711324) (lf 139104127525053) (lf 16912449590))) (node (node (node (lf 3288473609) (lf 139652339056726) (lf 3288473609) (lf 3288473609)) (lf 96114251522628260181950494) (lf 9076870068535266394310) (lf 3326247)) (node (lf 8117414157133615939732) (lf 7315628109) (lf 139104127590605) (lf 3309933)) (node (lf 1908901) (lf 9076798001593970114710) (lf 2023635) (lf 16912449560)) (node (lf 132503030849709) (lf 139103053717661) (lf 141304358756543) (lf 647232))) (node (node (node (lf 1269911) (lf 16107110512) (lf 1269911) (lf 1269911)) (lf 1613893) (lf 132506789404901) (lf 3440955)) (node (lf 14966595743) (lf 909391) (lf 69826438291503) (lf 3449251)) (node (lf 1417261) (lf 6510157849) (lf 17114783959) (lf 10469965852)) (node (lf 11437512784544503578646) (lf 140202699612375) (lf 141304291885280) (lf 15435874371)))) (node (node (node (node (lf 40133852274697) (lf 15033172047) (lf 40133852274697) (lf 40133852274697)) (lf 35738221912093) (lf 6913040483) (lf 3326221)) (node (lf 1677910025) (lf 126457663258823) (lf 16040943787) (lf 3260747)) (node (lf 88521290514576) (lf 8265082710607389065360) (lf 13577312605488510992464) (lf 10469212167)) (node (lf 8707709976289488486540) (lf 53332555816989) (lf 16846119099) (lf 524342))) (node (node (node (lf 647185) (lf 125358553464916) (lf 647185) (lf 647185)) (lf 35738356244535) (lf 1044961022799544484) (lf 3326235)) (node (lf 85835946946058649289785356) (lf 12175328519692063703106) (lf 132507057873125) (lf 3318163)) (node (lf 56628540137507) (lf 120960574963860) (lf 1007735) (lf 524312)) (node (lf 16040452267) (lf 123709890977949) (lf 1139548160517701820) (lf 13893058618))) (node (node (node (lf 82209907429036952849055752) (lf 15033368672) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 139650795946142) (lf 9076870068535266164902) (lf 3326251)) (node (lf 2214846491) (lf 14027432077) (lf 9298240007368016167084) (lf 3342703)) (node (lf 1400875) (lf 5839167513) (lf 137455464104146) (lf 102265050841116)) (node (lf 132503030833297) (lf 9298154428528259072156) (lf 140203773386943) (lf 15033172032))) (node (node (node (lf 15944596496389) (lf 17046683768) (lf 15944596496389) (lf 15944596496389)) (lf 55531042086981) (lf 16175145191) (lf 3375425)) (node (lf 12819095703) (lf 1958095) (lf 132507192090799) (lf 3219847)) (node (lf 59926403964965) (lf 6376104027) (lf 8523849851) (lf 102266124582956)) (node (lf 94905178124558541550665754) (lf 9371950412022486253726) (lf 3195139) (lf 17046683715))))) (node (node (node (node (node (lf 2483101701) (lf 123158724870216) (lf 2483101701) (lf 2483101701)) (lf 855787295844155546) (lf 12986944728738600452128) (lf 3318163)) (node (lf 14295474325) (lf 125907840344261) (lf 16175145161) (lf 3522881)) (node (lf 35736342749213) (lf 62127843385361) (lf 8855513644349823500462) (lf 3473789)) (node (lf 90673421238059478307651620) (lf 6107586587) (lf 8523833435) (lf 13892943916))) (node (node (node (lf 24740152582149) (lf 15436734566) (lf 24740152582149) (lf 24740152582149)) (lf 12685107357) (lf 128658297356515) (lf 3293455)) (node (lf 1270064574955225115) (lf 128107132035271) (lf 68726792478821) (lf 3195219)) (node (lf 2886000675) (lf 14430150867) (lf 141303419363565) (lf 15033171975)) (node (lf 4228259887) (lf 53332555702301) (lf 14020088513050138345532) (lf 14227767350))) (node (node (node (lf 1433745) (lf 139652204838996) (lf 1433745) (lf 1433745)) (lf 69823350956087) (lf 108203214782563847118798918) (lf 3178785)) (node (lf 88521223397525) (lf 1925327) (lf 139104127639725) (lf 3424613)) (node (lf 11879637157) (lf 6376054807) (lf 1007667) (lf 14227767320)) (node (lf 35737416622125) (lf 139103322218709) (lf 14093884496544902398014) (lf 126456320278586))) (node (node (node (lf 11879587985) (lf 15301804132) (lf 11879587985) (lf 11879587985)) (lf 11806208975238779502624) (lf 57731273498697) (lf 3359031)) (node (lf 4228112411) (lf 14832738445) (lf 1957999) (lf 3359091)) (node (lf 10994736881380318601250) (lf 8120885273) (lf 8121147447) (lf 13892812828)) (node (lf 1548437) (lf 105784551419033653416149022) (lf 9445881518900173848766) (lf 16912449600)))) (node (node (node (node (lf 4630814725) (lf 13422755912) (lf 4630814725) (lf 4630814725)) (lf 1126004372998013082) (lf 1153045214564942032) (lf 3449251)) (node (lf 30238650343447) (lf 125358017413317) (lf 7449960547) (lf 3342661)) (node (lf 35736342732817) (lf 123709085556937) (lf 62129856946281) (lf 3383707)) (node (lf 103915728511147) (lf 14832853147) (lf 16980599019) (lf 125355869110316))) (node (node (node (lf 9887797112474236461060) (lf 1695864) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 139100906021021) (lf 13134568226422340206628) (lf 3277079)) (node (lf 120409073885339) (lf 1044949476249747592) (lf 62129722662957) (lf 3490135)) (node (lf 55528357404677) (lf 1761491) (lf 141303419347177) (lf 983047)) (node (lf 7449468967) (lf 68725718556701) (lf 141304224653533) (lf 15435874358))) (node (node (node (lf 113261375897744) (lf 131955757547606) (lf 113261375897744) (lf 113261375897744)) (lf 69823216705591) (lf 131407143526599) (lf 3227943)) (node (lf 103914654638229) (lf 5436448837) (lf 139104396091597) (lf 3424615)) (node (lf 11879637129) (lf 1108007568553951382) (lf 13651140118577370775602) (lf 15435874328)) (node (lf 62126769446929) (lf 139103322218653) (lf 141304358985967) (lf 139650460008506))) (node (node (node (lf 1237141) (lf 15436021862) (lf 1237141) (lf 1237141)) (lf 581699) (lf 62129454227529) (lf 3522871)) (node (lf 10805829787) (lf 663631) (lf 62129856897071) (lf 3375481)) (node (lf 128654538801323) (lf 5704851481) (lf 7986798647) (lf 125354795368476)) (node (lf 34638307581975) (lf 140202833862871) (lf 141304358904033) (lf 14362001475)))) (node (node (node (node (lf 581639) (lf 14228774996) (lf 581639) (lf 581639)) (lf 68723839311931) (lf 1153045214564843680) (lf 3211529)) (node (lf 14362591383) (lf 98530627489893313900199942) (lf 16846266603) (lf 3162443)) (node (lf 87046200935750735069642768) (lf 123709085524113) (lf 62129722695761) (lf 3506559)) (node (lf 6936768500368374268044) (lf 9224371956933029675162) (lf 17114816731) (lf 138550008840236))) (node (node (node (lf 112160656195725) (lf 17047347326) (lf 112160656195725) (lf 112160656195725)) (lf 139100905906333) (lf 130307497435301) (lf 3522841)) (node (lf 1286173) (lf 745551) (lf 68726792429613) (lf 3244383)) (node (lf 1876133) (lf 12544200348022960848916) (lf 9445818464107209818288) (lf 11543085080)) (node (lf 16040468655) (lf 105181121531399715324264476) (lf 1153060609606910172) (lf 17046683702))) (node (node (node (lf 3288604689) (lf 125359358771296) (lf 3288604689) (lf 3288604689)) (lf 140200551866543) (lf 9076870068535266394278) (lf 3195179)) (node (lf 8117414157133615939724) (lf 14027432133) (lf 139104127590573) (lf 3211631)) (node (lf 1450121) (lf 6510272597) (lf 2056419) (lf 17046683672)) (node (lf 16174686383) (lf 139103053652125) (lf 140204578824383) (lf 1695808))) (node (node (node (lf 1728667) (lf 138554572243056) (lf 1728667) (lf 1728667)) (lf 55530505183301) (lf 128108608659657) (lf 3522875)) (node (lf 10671579287) (lf 1712335) (lf 110620845065368920025317422) (lf 3473785)) (node (lf 26941055131685) (lf 8120967193) (lf 16577781975) (lf 138548935098396)) (node (lf 11437512784544503480342) (lf 140202699579551) (lf 141304291786976) (lf 16107044931)))) (node (node (node (node (lf 9740205138888510980100) (lf 15034081376) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 68723839311917) (lf 6778806307) (lf 3162383)) (node (lf 10330320810210796666888) (lf 126458200178887) (lf 15772442795) (lf 3293515)) (node (lf 123156108132508) (lf 1728595) (lf 13577312605488510992432) (lf 11543085063)) (node (lf 8707709974640019669132) (lf 68725718605909) (lf 2072701) (lf 548918))) (node (node (node (lf 647199) (lf 126458065109076) (lf 647199) (lf 647199)) (lf 35738356244511) (lf 1062975421309026468) (lf 3375389)) (node (lf 85837127663781805736280084) (lf 1695949) (lf 139104396091627) (lf 3342687)) (node (lf 56628540203047) (lf 117112082825364) (lf 974947) (lf 548888)) (node (lf 12819226791) (lf 139103053766869) (lf 1153060608667254972) (lf 116560715481146))) (node (node (node (lf 10805715085) (lf 138553498501216) (lf 10805715085) (lf 10805715085)) (lf 35738356162593) (lf 9076870067985174806694) (lf 3391789)) (node (lf 2214846487) (lf 14832738501) (lf 8855504637150434525356) (lf 3375473)) (node (lf 32438747504683) (lf 8120967255) (lf 2023543) (lf 10469507100)) (node (lf 16174686353) (lf 9298167940976408625308) (lf 9445881521099734106334) (lf 15301640256))) (node (node (node (lf 46731190542357) (lf 139654889193596) (lf 46731190542357) (lf 46731190542357)) (lf 55531042021381) (lf 15638257865) (lf 3408193)) (node (lf 14966579351) (lf 1712209) (lf 140203907735783) (lf 3375485)) (node (lf 33538393350181) (lf 6241869907) (lf 8389615723) (lf 11543248940)) (node (lf 94905178124557991190806554) (lf 1843297) (lf 3227907) (lf 13422420040))))) (node (node (node (node (node (lf 4630585349) (lf 125357748158536) (lf 4630585349) (lf 4630585349)) (lf 1126004373065261226) (lf 123710025212113) (lf 3326211)) (node (lf 1745045) (lf 125908377215173) (lf 1925227) (lf 3547567)) (node (lf 35736342749209) (lf 62128917192721) (lf 9372026984762365821102) (lf 3506557)) (node (lf 90673421184014633310388236) (lf 14967087323) (lf 8523833403) (lf 116559775957036))) (node (node (node (lf 24740957921293) (lf 16107044943) (lf 24740957921293) (lf 24740957921293)) (lf 16980091067) (lf 1876069) (lf 3326223)) (node (lf 1270064576834289691) (lf 114912455598217) (lf 68726792478765) (lf 3227987)) (node (lf 87650737709102135901454371) (lf 14698586323) (lf 132507192107217) (lf 15301640199)) (node (lf 7449485359) (lf 68725987057693) (lf 1711436585126035516) (lf 14362001462))) (node (node (node (lf 1695889) (lf 123159664394326) (lf 1695889) (lf 1695889)) (lf 69823350956079) (lf 108203214782563847118798886) (lf 3359011)) (node (lf 103914654638235) (lf 1925339) (lf 139104396091621) (lf 3457381)) (node (lf 1368229) (lf 103367511432038389123694614) (lf 811091) (lf 14362001432)) (node (lf 62126769446959) (lf 123709890928797) (lf 14093884496544365527102) (lf 131953878499386))) (node (node (node (lf 14027071633) (lf 138553766936676) (lf 14027071633) (lf 14027071633)) (lf 1441187619047604256) (lf 66528037642343) (lf 3408183)) (node (lf 6375596059) (lf 15906480269) (lf 62129856929895) (lf 3391859)) (node (lf 102816082665643) (lf 8120967253) (lf 8523800679) (lf 116558702215196)) (node (lf 1351829) (lf 123710025195735) (lf 9408965512754617893054) (lf 17046683712)))) (node (node (node (node (lf 73735) (lf 138551887888456) (lf 73735) (lf 73735)) (lf 1548349) (lf 1013431976714698912) (lf 3482023)) (node (lf 47832447000599) (lf 125358554284229) (lf 7449960491) (lf 3211591)) (node (lf 53330676293661) (lf 132506252353741) (lf 62129856946225) (lf 3408255)) (node (lf 130304007577771) (lf 14967070931) (lf 16980599003) (lf 126455380754476))) (node (node (node (lf 95118293082253) (lf 16912449615) (lf 95118293082253) (lf 95118293082253)) (lf 12684992669) (lf 13134550210374361710628) (lf 3293463)) (node (lf 14698143899) (lf 1044949476249731208) (lf 68727060930637) (lf 3244381)) (node (lf 1315075282931302404) (lf 1794259) (lf 9445818464107210014928) (lf 16912449543)) (node (lf 7449600047) (lf 68725718491165) (lf 141304224653501) (lf 16107044918))) (node (node (node (lf 1187857) (lf 14362280022) (lf 1187857) (lf 1187857)) (lf 69823216705583) (lf 131407143526567) (lf 3260711)) (node (lf 121506840682645) (lf 6241787981) (lf 139104396091565) (lf 3457383)) (node (lf 1368201) (lf 1108003719927611542) (lf 2056439) (lf 16107044888)) (node (lf 11216124826914795126800) (lf 139103053717709) (lf 141304358887647) (lf 548928))) (node (node (node (lf 1269909) (lf 138553901154406) (lf 1269909) (lf 1269909)) (lf 680003) (lf 66527500738633) (lf 3359035)) (node (lf 10805829783) (lf 647239) (lf 69826572574767) (lf 3408249)) (node (lf 128655344107691) (lf 8120868889) (lf 7986667575) (lf 126454307012636)) (node (lf 11437260579116744491030) (lf 123710025162911) (lf 141304224686305) (lf 15033172035)))) (node (node (node (node (lf 1122313) (lf 14362001487) (lf 1122313) (lf 1122313)) (lf 68723570860077) (lf 1153045214430625952) (lf 3227913)) (node (lf 1677910037) (lf 127008023060679) (lf 15906726059) (lf 3195211)) (node (lf 123705863954589) (lf 132505178546321) (lf 62129722695729) (lf 3539327)) (node (lf 8707709976289488486564) (lf 1810525) (lf 17114816699) (lf 139649520484396))) (node (node (node (lf 112161729937549) (lf 117661971955796) (lf 112161729937549) (lf 112161729937549)) (lf 1135011022429847708) (lf 1062977070778040516) (lf 3195163)) (node (lf 51129505521691) (lf 876623) (lf 68726792233005) (lf 3277151)) (node (lf 15369347237) (lf 117112149942421) (lf 9445818464106941382832) (lf 442392)) (node (lf 11745452199) (lf 123709890978005) (lf 1153060609606910140) (lf 12482773050))) (node (node (node (lf 5436088337) (lf 126458870415456) (lf 5436088337) (lf 5436088337)) (lf 140200551866527) (lf 8781695141208057757862) (lf 3244331)) (node (lf 8117414155484147122316) (lf 14832771277) (lf 130307497500845) (lf 3285391)) (node (lf 1908913) (lf 5839167561) (lf 2056403) (lf 94568469331996)) (node (lf 11879686289) (lf 8265136760400524181660) (lf 140204578693311) (lf 14227767360))) (node (node (node (lf 115459056910484) (lf 139654083887216) (lf 115459056910484) (lf 115459056910484)) (lf 55531042054213) (lf 15638257893) (lf 3277119)) (node (lf 12819095707) (lf 1695943) (lf 132507192090855) (lf 3539321)) (node (lf 26941055131661) (lf 8120770585) (lf 206716307161192) (lf 139648446742556)) (node (lf 1531963) (lf 8265145767599913156766) (lf 141304157569248) (lf 983107)))) (node (node (node (node (lf 13490069641) (lf 15301640271) (lf 13490069641) (lf 13490069641)) (lf 68723839311901) (lf 15504023779) (lf 3211535)) (node (lf 1269787) (lf 1646665) (lf 9224444023324234498218) (lf 3342667)) (node (lf 123156108132496) (lf 5839167571) (lf 13577312605488510795824) (lf 1695751)) (node (lf 8707709976289488437388) (lf 68725718605853) (lf 1711436586065690716) (lf 13422362678))) (node (node (node (lf 647215) (lf 131955623329876) (lf 647215) (lf 647215)) (lf 69823350956091) (lf 1062977070777794724) (lf 3391773)) (node (lf 85837127663781805736280076) (lf 1794253) (lf 132507057873069) (lf 3490145)) (node (lf 10847144907794593103878) (lf 990909030104334484) (lf 974899) (lf 13422362648)) (node (lf 16040452263) (lf 121510733455517) (lf 2089087) (lf 117660227125306))) (node (node (node (lf 11879456909) (lf 139653010145376) (lf 11879456909) (lf 11879456909)) (lf 11806208975238779502624) (lf 1908841) (lf 3522861)) (node (lf 4228128799) (lf 15906480325) (lf 9298240007368015970476) (lf 3441009)) (node (lf 32438613270563) (lf 6510272537) (lf 8523817079) (lf 10469531676)) (node (lf 3959873587) (lf 1826911) (lf 9445881521099734106302) (lf 15435874368))) (node (node (lf 46730922074117) (lf 97926090784102505085681668) (lf 132506789388489) (lf 3440961)) (node (lf 14966841503) (lf 62128917192781) (lf 132507192058031) (lf 3391869)) (node (lf 26941055082509) (lf 8255152219) (lf 8389615707) (lf 11543273516)) (node (lf 105016045559979) (lf 6510321745) (lf 3252619) (lf 13893173320))))) (node (node (node (node (node (lf 2483134469) (lf 126457259802696) (lf 2483134469) (lf 2483134469)) (lf 1126004373065261210) (lf 123710025212065) (lf 3350935)) (node (lf 14295474325) (lf 125908377247941) (lf 7449976939) (lf 3178821)) (node (lf 53330676293663) (lf 101553310987325458780586000) (lf 9372022478413690945710) (lf 3539325)) (node (lf 90673421238059478307651596) (lf 14832853203) (lf 8255135803) (lf 117659287601196))) (node (node (node (lf 24740957888517) (lf 16107823216) (lf 24740957888517) (lf 24740957888517)) (lf 103916399599773) (lf 59930162274341) (lf 3457297)) (node (lf 102815008792731) (lf 1044949476249747652) (lf 68727060930661) (lf 3391829)) (node (lf 1351717) (lf 1745107) (lf 132507192107185) (lf 15435874311)) (node (lf 3154468903) (lf 68725718556749) (lf 139105067180253) (lf 15033172022))) (node (node (node (lf 1695903) (lf 125358687682646) (lf 1695903) (lf 1695903)) (lf 69823350956063) (lf 108203214755541699262988326) (lf 3178789)) (node (lf 121506572230797) (lf 128657491869900) (lf 132507057823949) (lf 3359079)) (node (lf 11208532105) (lf 1108007568553951430) (lf 811059) (lf 15033171992)) (node (lf 35737416605713) (lf 139103322218701) (lf 14093884494345342271550) (lf 12483231802))) (node (node (node (lf 14027202705) (lf 139653278580836) (lf 14027202705) (lf 14027202705)) (lf 1441187618913386528) (lf 66527500755017) (lf 3424567)) (node (lf 4228112407) (lf 8707854109071898083468) (lf 69826572574827) (lf 3424627)) (node (lf 129205167038635) (lf 6510256153) (lf 8523800663) (lf 117658213859356)) (node (lf 12617810068) (lf 140202833862875) (lf 141304359002353) (lf 1695811)))) (node (node (node (node (lf 188423) (lf 139651399532616) (lf 188423) (lf 188423)) (lf 35738222026797) (lf 1153045214564941984) (lf 3547567)) (node (lf 10256777031044749778950) (lf 125358554316997) (lf 16040960235) (lf 3227975)) (node (lf 35736342700049) (lf 132505178579089) (lf 62129856913457) (lf 3441023)) (node (lf 130303739125925) (lf 16846151899) (lf 16980598971) (lf 131952938975276))) (node (node (node (lf 112711552868493) (lf 16913129596) (lf 112711552868493) (lf 112711552868493)) (lf 16980091053) (lf 13134568226422339960868) (lf 3408153)) (node (lf 120409073901723) (lf 647245) (lf 68727060930605) (lf 3277149)) (node (lf 1417381) (lf 1744981) (lf 9445818464107210014896) (lf 17046683655)) (node (lf 11879702699) (lf 105180088500219139439820828) (lf 141304224522429) (lf 983094))) (node (node (node (lf 3288473613) (lf 138552827412566) (lf 3288473613) (lf 3288473613)) (lf 69823216705567) (lf 135805726941383) (lf 3309863)) (node (lf 6936696433977169445004) (lf 6241755205) (lf 132507057627309) (lf 3539303)) (node (lf 1908903) (lf 1108007568553853078) (lf 2023651) (lf 983064)) (node (lf 11879702701) (lf 121510330736797) (lf 141304358887615) (lf 13422362688))) (node (node (node (lf 1728661) (lf 139653412798566) (lf 1728661) (lf 1728661)) (lf 811075) (lf 66528037642313) (lf 3391803)) (node (lf 12819112095) (lf 778319) (lf 69826438324327) (lf 3424633)) (node (lf 128655344124075) (lf 8120967241) (lf 17114783975) (lf 131951865233436)) (node (lf 11437512784544503578662) (lf 140202833862815) (lf 141304291885296) (lf 15301640259)))) (node (node (node (node (lf 40133852209157) (lf 14362992726) (lf 40133852209157) (lf 40133852209157)) (lf 68723570860061) (lf 1859683) (lf 3326217)) (node (lf 2214797335) (lf 117661570236615) (lf 16040943843) (lf 3244363)) (node (lf 123705863938193) (lf 132506252353681) (lf 62129722499121) (lf 196615)) (node (lf 8707655931444491223180) (lf 68725987057755) (lf 16846250171) (lf 12482723894))) (node (node (node (lf 253969) (lf 123159530176596) (lf 253969) (lf 253969)) (lf 1564735) (lf 1062977070778040484) (lf 3277083)) (node (lf 51129237069845) (lf 876635) (lf 110016382146554406048989228) (lf 3293535)) (node (lf 1368103) (lf 120960574963908) (lf 9445818463007429755056) (lf 12482723864)) (node (lf 12819226795) (lf 139103322218715) (lf 1153060609606779068) (lf 109963645616186))) (node (node (node (lf 5436219409) (lf 131956428636256) (lf 5436219409) (lf 5436219409)) (lf 105015844126878) (lf 9076843046387410583718) (lf 3309867)) (node (lf 1302559) (lf 15906513101) (lf 139104127393965) (lf 3309935)) (node (lf 1044931881714614408) (lf 8120885333) (lf 1859795) (lf 10469425180)) (node (lf 16174686381) (lf 9298167940976811344028) (lf 140204310257855) (lf 14362001472))) (node (node (node (lf 1220629) (lf 16912449656) (lf 1220629) (lf 1220629)) (lf 55530236715013) (lf 132506789404873) (lf 3350935)) (node (lf 14966579355) (lf 1827023) (lf 140203907735787) (lf 3187075)) (node (lf 59926672416811) (lf 1794139) (lf 2056315) (lf 11543167020)) (node (lf 94905178124558541550665770) (lf 9371954918371161129118) (lf 3187075) (lf 16912449603)))) (node (node (node (node (lf 1155085) (lf 15302516836) (lf 1155085) (lf 1155085)) (lf 68723570745373) (lf 15772459235) (lf 3244303)) (node (lf 32437673631771) (lf 114912455614661) (lf 1941613) (lf 3178833)) (node (lf 123156108116112) (lf 6107603027) (lf 13577312605488242360368) (lf 14227767303)) (node (lf 3288719403) (lf 68725987057749) (lf 1711436586065690684) (lf 647222))) (node (node (node (lf 9961593105864873607174) (lf 14228062292) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35738356211759) (lf 1892455) (lf 3440925)) (node (lf 85837127663780156267462668) (lf 1925325) (lf 139104127639781) (lf 3514795)) (node (lf 15503581351) (lf 120960574849172) (lf 1007715) (lf 647192)) (node (lf 16040583343) (lf 139103053766813) (lf 14093884496544902529118) (lf 123157785346106))) (node (node (node (lf 14026940557) (lf 126459138850916) (lf 14026940557) (lf 14026940557)) (lf 1441187619047702576) (lf 62129454243941) (lf 3178801)) (node (lf 6375612447) (lf 13758931085) (lf 9298226494919463764140) (lf 3457393)) (node (lf 58827831877675) (lf 8120885321) (lf 8121147495) (lf 109961632350236)) (node (lf 3691405347) (lf 69825498701915) (lf 9445881521099733975230) (lf 16107044928))) (node (node (lf 46731190509573) (lf 97926681079912863791333380) (lf 16175145189) (lf 3473729)) (node (lf 1318945) (lf 62127843418129) (lf 140203907735727) (lf 3416479)) (node (lf 59927477755949) (lf 6241869851) (lf 8389615675) (lf 109962706092076)) (node (lf 105016045559963) (lf 6510321697) (lf 3285391) (lf 116561655005256))))))
set_option maxRecDepth 524288 in
private def p2460461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaf41eb49fb883a27c24fcc49902d527de05480d093eb15e42e146898dd21a224f9c23703dd1bbe37786f10db91856374861493e315bc27d845093df0cac1a549ed8afe27ae1d285a08d3b1a7415c49e9810a0cea455c703115609824f3c48f0a69279611081e693c7127c2dc49e1865601d24efc213113127762ab845a93b708e40ee825d11561c0a2fec08b0bf9270e13a89c28e0702342b681f08d8b1c0c36249d9894e167a4ebc085108518c6378863093ab08e44e348a38b1220cc2c589cf1086228c4a185551351274e2c488330b16273c42188a30aaa18ce04283388c1f183c319461d8c3a00fa4e8c4190885273e2c488790b120db43a949cd846225724e5c13503cd27262388436938f08444e246978d2e0ae24e2c10904c1270e20c84289383158c3d949bf813a03fc06949bd890210da357c475086d1a6635785ff857217fc34c49bb806206724dcc55505020cda44ec553083e22742d9419b8452059c0cd49b7883a15cc14a847308ad26d60e484af136924fe49f859e936b15fc11c859f136722cc12f49b18b8624f42d049af885614fc2cf49a5877626924d6c03f04a2188436a8674935703c4031804a93530a1c19b49a7810a0cf24d2c3250679268e20e828508e610e245cc8b90ebe0dd4398499d87ca102a4c1c4f7132922e64c1897f1171265625d852c91731da422e87631172266c3b382950ae626743b78311054e26844ca82c709ea10842284995850226524d0c3e506520d1a4cec573052a1174234876b133a26524cfc32b068d267619188cb050a0cdc20282a693370d8c39849998486097a4cbc325066d22e63b4845d0ec61db423284610ede1dac18888b90ece0a6c1ab82a7050a1d9245cc76908ca1dbc230876b08ba1d8c45c89958eca0db4398499383a6012a45cc323050a0cdc45c89918972263e20f8434931b154c2ee49298b1224a24c1c9830ae9262e2418536931312ec4c24987862a012a4c2c4cb058d260e2b18756930315742ba469384fe1a4c37b86868bef17dc34982b892ff0dcc398497d883210aa4bdc1cb060a14824a0c5790b3d171e2478505037e06e4102411f8b7616dc25d84cb1281046e08d8041023d17162e385390b8925e62c281f692ef14f42a185c292eb20f42f6883692e713fc0e985348d531bc435449718ad2092c0f8496f8bda244a4b6c5430b4125ae142843492d30c7c1cd833292cf01b40f34965826625724b1c4d7058d258634a82b892bf08c4097895d8102079a4adc221040d256610787c892af216c10d878892ab094c12a804a92a717a44a8c3eb0ae2177a4a7c3d1129b0c8c19c494b84b2081a4a4c0eb1277081c10480ef1275251e2ab8338928b08dc13149438b1625062c682c6927f170c49ec8df0df524ee0db804a9273107421a4937826a134c21b463d8dfe18f249ac49f0a6124ce26284369263102c20a80f1023124be16e82db0b6524b62c485b2925715bc494c4fb0bb9183636285750c1a1bca493c23904b9249614a85730699248e2bc89218966167a48fc3270675247634182669237153c21b47038dc21c0a172c2850871064e0c9819505ca00ca48cc1b101de012a448c2f305ea0aaa320c60f0c811b0644886c0922f1bfc360491582b20822489c4cd0b6918b619283388c07180c3164911850a10ea304c419085a1b0430486ed1201243e1f5890d8ae20d2a45ec4691179182e30586ef0ae922f613286838d0622f42ba46358df218d232dc6ff0cb5242e26985b4921304c424081568ca71be43294907810a079a482c2830875240e097878a920311842ba48ff86220aaa47ec4650ae923ee409804a91f30c4420a48f7864e01d2361c6f10d8523d62b885da8c9b1b5432648d1897e2342479c24b0b85139627584e511e300fc15c861d11df1be434a48ed864609c419d48eb84c222ac0f848e9878a0ce2473c3d10b6d23962c485b491c722cc13346bd8d7e1af2470c3230699233e03682068e13233c38446cb8de21b2a335c60f0cd5237e385870891bb126c21148db8de21bba46cc4e90a35235e1ee85be91ab0c8c1a548d38e1e199e378866691a3134416348cf8e1619e2466c4c903b2067402f853690030d8c40048cb86460d1a371c54b0b421b8c38586fa91930c9c19c48c787561682462c6e30a95230e0ee823903e1230601f801b0c361bdc30848bf810e079a312c49f072a1692303c03f0c0e189245ec60f0de922ee0fb859f02ee097a0ccc4c9026a10da0b7c16f033122e61da83c1058d22d608888b4916f22cc13048b584c21684459c67b0dfb1bfc37e48b1862e1042457c32d0ab122b61c9807106a11b1e38586c6915719e4331c70b0cc522a613088a78dde1bc433e45fd800200fc2fc86f90c3917ee00085fd0bf52296307868291470eec1e682c6914302240f846a78dfe1a9a44fc289086922761db83c7058d226e020804304ad07f60db81fd02d122662bf859e912f0c5c0ed85348c0b0ae434e80010c0e181244ac59f0aea224e37e88918dfe1bb2447c1d70a5d197e01f81cd0c361bdc32f488d844e08040cc488b822e04540254889827613ac222488786b60dcc3a248858f5611943d648839106211441b835f066e0a14401488386b60dbc400883511030a1419b486990d2217c232886090d311a4230886890ff1f1c3c8887110fb083c11c81c904bd) (q (ReplayFast.packedGroup 6 0xfbc51e4a0b8a861702187c1df0bf107660ec830f14152b4e1428acf08712b461f588ca959f155c19d48b591c6169231cc579048615a42e140a383ee07e424480a309cb18e434e4101845a257204fc09f020202ea17ec5210a360c1417e84e4873f0e7c45a4acd846e1782369c803052a21120ccc41d033108ee1ee89f481b308ec06c82608ca7194c36984f281b303640fc4695834a1a52124c1dd01160922565c4f70b22176a555c2f105da105c20e8aab10411b4638c875d11e112de12585c0857312dc15c86d095931cbc3fc88f0958f043c1334ac590c2214c2f5886695870dd43ff4ac189ce170234cc699075d2afe07081f8957b0e9c256859c957701542904ab98d3e0c1a55bc41d08e610da55ac7810e361df44784ab3903a1fbc39288f0914f229c12f4ab186521562557c10f0c012ab608282609557157c2214249849207c2554c82f058d2a9e1ee85c2954b138c51c4aa382220982550c813058d2a7e26285b2953b162c2c68a52930b2a5c4c24a9b861a104254cc4cd09ae2a5254bc4c509a22a5641382c6930b218440f8984951313345444a938f1e13143c54a5794ae1dea4a1c74112852a46108810d04c12a3e54788750bda2172547c5e90bce215a546c2eb05e2147a545c22f04621d52544c4d310c12a1e082823b04c12a1640c85ed104929e626985b881d316140748a789507037406f85c295030bc417785be94ff161412684ed0b8129f627184528c9b16142b4823903ba098433c86630cda237c19081ef12f207e453d85c30b82022c0d581230702028c09e864d0c6d29ee11e8a5e94f3093c2e1411f9056047a53bc28308e610d253ac417085529ce2b3884c94e302741ee839294df162c25f85b894db08f44e34a6b846216da534c06d01a5299e12282470c012996247850294c70444084876894c31e841634a5f8b0a258a282c45108ae06f42824a5d89c6146a52dc585047a097c38489638aca13a42e0465785f614821f0c82b12c507ee01f86210cae18dc0b080a303f50f7e1ef83e111e127764ee835094b31e0c4c2878e94af16dc2c685bb14ab135c2618a538fa60b1a528c7b912c5293e17e88f0949b0f7414883488003000432b816094970a542288a498aae0d1a4b1c5b70b76162c2c68962948f07242904a4594821d541078758948710e421b82dd0511290610882190ef1284e2b481ee940315bc2808450936b155419c4961838a1284478480f8af21bac37a86ed11be229437e89f504c2097c2d080df06f20f8c02986070d752006280842109391c2e40d83730e811ba6374881a8dff1ff41b7881a8df31e9c1b987348def221c42283630e8d1bc62cc83928dd30d6c40b46e78f3a0dd439a46e58ea60dd440746e18b3202c41f283928dbf1b7c400873c8dbf0d7c1ba87448d9b1afc3a3837510051afe1b9836f0e791ae61a4834b0ae60a4a35bc41f0ab11aae17082dd06791a962cc80b1040d19de2d2859f073a0eb42bd869688b31664058820888ab11542a784588537204c0b382c685330bd414d429785ea0a5a149c2f5053109ae176826b0525198633b86608cb319dc32c46518cee194231cc6770c71186633b86188c2f19dc30b42b98d720ae201fc6b9007d000635c80008d471ae435b426d8dd209b2325c6e90c951a3e374868e8c471be431146858df225822fcc6f90bf1186e37b861a8cbb1a1432e454b8de2152a313c6ff0c4d19be37f866e8c3f1afc30f469b8d7e1aaa02cc6e100b1191637086de8c531b8436641258e1604922a5c6e70a95189e372854a84db1a9413646238d4609b215cc69b05710496322812480b3189c02c461f8c52016201fc623007d186e30d803e8c03187c01f40018c0200024c1c9fd140117f600785fc8d2b0bc434a45c785f2171a4a4c21b1369230602389489107284c441400d801a2302480c55f120122262b588888337130c0cd497d8bce260a4b8c46112f90c860ee8970827b004409e426d84da0c82184c2eb061109fe134827e89e70bc427943e385de0f8a13ec26904f9006e006801a8527004c149430785d60c1a047c00f011d26ae17b89aa86330bcc18c4a3f836a0502281c2f90a050fde17b83f68a0b0be428243f985ee0fe21fac2f707e9141e17c850693f306e44fc4a3385ee0bcc5194a3d8626012a51dc3eb081d28e62b9829508a11886310803e946f138c2f248ef87c60ae447786b08bf317e40004a358cde1bfc3864a33881a206a339c6850ce519b6385866c9233018c48c4a318aa6114a517c3eb145b0c4420548c58e1623120e8c1d903a2012a34ac2b909e61a5437c86d29457237c3754a2986ae0db43a24a2787120e142ef4a25844e165c0b38204944715e44c088930b392886264843c8c87190c01f4a1f8ae21792321c61b0dee190a50ec4c9026210f250dc5010bb90d3e17b82f308250d261a48551069d28662bc85a0942f04dc0f746d58ae60a541a746938d260ae2310c6d50c41263627d898d13e127062ae89c0942b0d941b6874694270d941ab884494230e241c58206941f15842b187a4941b00b40674a0b899e14ca504c47709f614d2503c4f7097a14ca502c295068d280e24f843c940314d429b82e1091e0b1a4ffc387070a0d1a16ac2db05aa0a9a46bc4e311ad178e18984128bc3178c2a685e093fb0be4179853487b7107422843d787b6) (ReplayFast.packedGroup 6 0x20ac44189fd0382157c17a8b8f0f422e2c0e688170e162b5441948839656208c415849f0f421d0444188330bd61c2a4eec23704722c0c2f248838abe15e44a0824315fa1bec380866311be236c2e085750882025c0f644338fa620ac10d89dd0ab615442a7847f1656208c24f84330dda1bf42d28941072a20cc2f58571110510ce17a82f3086527762ad854f08fe2cac411849f05ea0bcc4fe87d30382086c4158b8f086715d423387fd054e10cc4ee4b8f85ee0be437a86ed114a1bf412f8941046e2e362f0883297170bd4179857508ce0d5c3fe8b3990260a141534191904e2cac411818f093e0b04161898516721ee43e987a103222e3441541918f4208e40ee820f0832127c2f385ed0a5620cc415858508c22c8c0c886ed0cfa19c45c54b8d88c21ee43e9820f0092011c17b82f903ba08e412b85e11066161459186eb0dea1bb433688a51717245c0fb825f02e625c25c4c10913b52ce624f82251056163c20c855f08c208244b381270c1a10aa0c7c2c100920b0c0c78a9702d52cae23c84e0831f0124161818f02d527762af857508ce1ff417286ff90260db43a041cd933222cc4a0418f904e07340c74661920e204a0c8c2f505e61b0c2148271054e1bfa0c7c191031e241c2648b391055073641788270992207c0c78b2b093e14ac3d087d30ad6117420c8171104e1f9c17482f705f2120c3fe882b0aea1bac37a86ed0cc6229448b86fd138610a4409827313ba167c4a084a30a8615f4419869d0bc2198411b81ef04c2097c0d0805303992cae41388231712207c595882a97130b0c2648471036a1382595c823104e0bd417b842508f22ce43a083631656205a59cc81306d22ce43fe49dd85820b0c15d821d161a2cca377c57313b914f610d8af91166248a0f9c6ef0a3507b60f9853d03d914ee2a3853b03dd2ae62fb8ab8965b2cb44c04b8790c621c4253887691cf163c4734b85878a10321e7c281079e0cda5c1c5b505c216da5c0c5390b3d2dfe43c88590bd621c201ac0d101aa016c01a4a138496284a5bec557064a10ec144c43709020a225bdc3cb139e16da5bcc53505ae14ba069c0ab01a52dde25d85ba96eb12e421b4b738b3202ac1034b7184861ea2321c4c709722aa2089c64302252dbe11b82390bbe16543e34a7d826e29f25b6c4cf097a2aa25b5c167097a13d424e4b6981561bc25a5c55708692c1e1dd85b2960716542c8859316c9138617a82f908a9136626c82bf09c12a360e58b0691af15cc46b42fd951a0bf257bc26916950a3657b828c947b0bc4581430585d60c121a2c56d06890d3e1a78a3c87bf0bbc1ef4ac990622b22368c7610da127b610b89ec9647158c2ba42a9899e0aa24c6c56f131902c62cc80b09387118c4e14b1b8ae22c6a4e4c41d139129de20e8a768dc30cac3704a59952e2962460c04111812a6623b8b22952f130c54c4a93897e2a5a544ca89152520062c88800940310845004b678f060b1a5b2c7b9058d2d8e41582c69663165c5984b6185be00ca5afc22713ed2d760b3820896b70a1419d4b59898616d25abc1d70a61000e001842c96ab20cc1634b53907e0c8c42646a58832118c21542c582d60822058c0b1058a1a94422c84504112d46142898f8902263a19ec32706792d3e1958558969b089c05480d4969709cc13b8604969316242ef85db037e140c15f82c5091e16cc2da823107a92d1e1dc83928d8b0cec19c8271072a1b142144ae195c20cea5a2c4af1281235e14a8a3911ae0d1a278c565048a13c42e04b4381021daa5a0c58f044a081a499c13312652cfe10d8922967b0b741474b3b8faa07243c24a5f8496297a422c1b702d50d4e1a98845106e0d7441a484586ce0d6442243538e861d1c1a9874496730aec17982f5051e0a9a59bc0a312812cd61f385930bbd2cce3b182c691a320ac468498990562622598c58f0b322aa2558c5930ae22ac2597c32d00da0e4a251c57b0946167a2a2c54508512c261ce8b08965b224c4a046c18d8210aa595c57311952ca63258600964f0fac592c571068d24a62f3856f125106662388198964713d42108a38964313d421084528553075c4dd4147828e0aa24aec13512b92c7e06880cf05c600d24c3ca091632261a4fdc47113f52c76582859e96370fac2f585da963313ec2b785db01fa177258bc4830a692c562bd84a50b3d2c4e088826696231de425987c092c3072c25689608a930b4c1444345811a1c0c2a4834491a7170446981f291d3021c474407d80fa17e2587c39b11e10c0e18188f0961b08b445f4b0b8aa20cea584c57d0b412c1629f8428894312845824b07838a25844788b058af6167a041c08311912c0e27684e711e12c0633d86fd0b492bfe191888093a3117c2b284e913a11b1636285a495fb250412188b695f709c42144af98436097a57bc28909a20b6c2dc8553086d0d36035834c95eb258c29f844295df16045774af3848a07141324af186460cda577c58311e12bb6044834895d710842ac4a4f87760ce2182c305149d06ce29b852d0366141a574c4ab0a352946528877895cf162c2da4ae586461562571c2db08792b8619c82db051524be497828a95bf02241ee86b895bb11fc4994adb8a961c02083c241020e098256cc1bb037a17720dac1b502d52b5e05482069327076c4c94ad587d6267a51ec40f082a))) (q (ReplayFast.packedGroup 6 0x202a0b7ca890f261324439414790d6213440589b710c504b641f877107a221da023c3d107760f34599404590562e3c41586ff105601140c8882f025a011c2f4883302de1ff40a3898082df10cc415412d8e1620aa023c191105e0bcc17b83c30815011641586f5114a04b43e980450f42011c3dc823910fa1e0c1ed8763138e1d02024c20f029d011e0c8882f0092011c15d8b31044a16e42db816f025e27941608259119d0b060c882c1105d05be24f8191105e089415d812d0de6191428482c309b605bc41982c18bd21ba20b7c12d0fa61e0c0e4819105762cc40248047058616f412c8205036a2e54411846511b1053e11c825e808b05bc3dc86f5114a011440987d30dd6237c3318191105e04b416089cf09c229ec41187a1029e077450b42c182de1ee437a88a5008a204c3e986eb11be198c0968049008e1e8412b874106b208e40ee881703e207bc17a8089026e20cc3778a7b104505be37a88a5008a204c0c8882f0fa6012402382f705760be4598822502de1e0c09782c113ca16ac3a0806d06b2081c40b88f504b105be09681c902dd0b060c8882f044a0aec59885b505820124023812f07b627941ea806d0bd2252a0b7c191105e089415d8b3102e227cc11b825f04ca08643b183cb1426206a022c191105e04b43e982bb07a20f0c3b1881b021a169c0228b31044a1982022c763032220bc0968049008a0b0c15d87b904221c740e081c90f0608bc019816e8b4f064441783d10ec61f4c1e1881b0b56169c3dc8a9105ee0be411b823d17191c7649387a08b4f064441785a70b620f443b187d30786206c086812d0cc329243c189f3039208644a24147825a11942348823028e207a270c191105e16242c78833047a1ee217ac2f705f2287a0c8c1910fa50ba61938ae0828f11d427082f505e60a140a389a2832320ac33087a10322207c09684a70fce1c7417484690ac62e6c44a86f50dda1bcc2a1853f0af615f445289170dfa19142148b9f0b4a0b3c11f8241151a23c455d82668cc3086c10e87830ec60f6e0978100832328cc0c843038102220a0c8c3db0ab6153c096859b0a121f9c38e82e905860aec3d08133105619843c184dd095e072421b819108ba11d424086eb0dea1bb4379889510461ff436388a50dfa191429f857b0afa2be413385a50a42222406e82cd060519863d0882b025a2e7437a88a50cc21ee411c8b9713ba145412f4661973a1bd4452882b02660f6c11088911746127c33048918a9a07040aa825f123608dc4484b9d90560f6c2ad81908cc3088437686fd128220cc2b8881706ae19824eec82b07b6156c2bf8b9d0b3d0f6e41583db172e1ee44ee87a0972f084c5cb49dd93ba28ce106821b043a1e0c4ae876293bb20ac1ed812d16461bb437e86f5114a158c2cd850905ee0be40998ba5038207243c18ba3093e225459685a50aee20cc1ca85db13ba17d413083fb01fe28ca5d2c99904be27744194ba38442011415d819d020200ca5cbc7a1025a2c8c37686fd0dea2294375866d0ac61f9c38e82e90afe077411c80d9112a2e5c2d04ba18cda229437e81f904be03642d0837f15190f6e09682f505f2117423283db10452e7e09684a70f421f9c38e82e908d22e6c37586f50dda198c45289170dfa07c412f8261163a169406d81cb038a0b3c4784b9d912606425cdc46916452e662af8894972f07e412f837f12c12e5623a84e0832304b42ba845d08de06443fe4b93895a16925c8c4ad16af0eb42d24b39895e167a377c2f505ee0be43774891831a0812374c6e90ae22e42413c41b024918360998adc825b20ac3858741167220bc17c82f3025a209c306852d0a62070441585eb0fa620cc5ab878305ea0bcc1b6837510261e843fe8891054e14f4142881e9723206c17a82f717212d5e413860d025a0bcc17c8b5697231ba41b288cb1025277617b82bb05f2277259cc82b0c1a04b441382f305f22ce42964b8b8b1e08942da4b6580da2cae09789e495ab04bc0ca4a49825e241a4f9c049058627ca509c1110e8127ce0b5820491230bdc17c8237048620cc2f585e0910704d44f2460d904e1834415445b9492116a306c4830c19191e1a086de8bef03fc2084193846e097a0c7c12f1619053e17a82f90aa6153422d414d83ba284a0a4c57115a904b64158827029e132440f82c1152e2db40c7849f02922cac411814d025a11842af82210f7215fc44a412d8f42132440f8b2b104611842af841902e2127c3f382e905820b0c15d8b23039a225437586ed0a8615dc2bf857d0af6198c48b86fd16ca10a42d2800b059e17dc323812d027227cc102414d904e053c0a484c9103e2cac411855f093e07340c7820d104e053c0eb812705822a5c5b6804505860aec0c987d30426220c5b24149904e0524413814f09920b0454b8b6d031e14ac5c586ed171e207c2ba846d0ffa05344484141887e05025c7c5630f412e2e37e81d7093e2e2c3dc857f0b3e084c3e94b8b825e01141108193110702a41108049008e0824101859504b1053e413882b029e220c4178b398bda1c2a441c52b05860aec2cd888309bd27f60e388f0910720ac0c8860d8ffa10ce1ba874083230bd4179874106da2ce20a7c191104e05260a7814913f90736230860d12e106463c18827032220bc3c182c30576137c3e9821b086611fc5958823093e) (q (ReplayFast.packedGroup 6 0x9920fdc50b18022ff44d987f50e5620a460d87c704261ebc0ee864d020a043c58786630cda07ec0a6812312f12c3e33c86fb161d07ee0ee85790cda237c0fc897913ea170453f81fa983730044d987910a162ff460ac12f17d22792600c50b06da2af612187ae9367086c0e489b31689142e5e783fb17a630543a785790e2e1cec39f8c1b0e6e084c6008a19157a142c2cf4c1b97a63054398874f0446306c23489650e91306e60a87310e9e15d437686fd168a30663998beb825e2faa60ac579043a231c37d87070e02237c45288db0b82097c28785750e9d142e1cd850b04be09845468515182a2a0a285c6790cfa237c46d85c10a1615d260bc21d0f221f1c5f48882982b182c3874c1386ee0f8a608c4cd142d234e25988d3020a2bf255cc4290a36146413c81cb15712bb63318a4f15da07c2324c6850c9204f25f6c10517d9303e2688b6696ef16ec5bb858d14b130362c782250b6a16dc5c184bb18170edc163496f845e13344b785bb18130f1c4a148d3811a090c2bc853d167e234c0e386fb0c02198c325870303da077c09e4c07822e1c2a06fc0df02252abe0828aae980b07dc601c123027909be134826f085130062bc86fb0e0e237c45285c113ea097c13084ed01be072c0894bff81522ffc0684b0f8af22af41218999146209842d084a1039604145874bff87720f245d7cbaf0b2e0b1a5fec10912ed1c7645988c684eb04cc38e417984ea1064337891702f207da5fdc98916c62b9e1e385b2823f047c1e383b716c626245734a4b89fa012a4e1c573149515162a283328e3b17b438e4179938605e42164bf9967e12cc38086c313852ba60e48ae884c70864085826297ef17b42bb85850f8e089408f85b5076e2622131c1c704c523fe24188fe968b086c5a248c7843a231a38ec4c50e3a2b725fac39b0b412fce1c180a497e31cdc110873297df2be41308bef0cca025c1904bef8af219bc37e897902ee167a5ddc76914c62eea5f6c10f0c3929f633188df029a29f42e041fb891a0e040fd4033833a0654171803302ca01b4020825916812fae04089e497d302043b848d3834206944694be7899214da5f2c5790cf219ec46f86fd0b82167449ac4e312692f8e241852c97c3090c3d8493d927a1672351c3e30d46193a5e7cbcf17bf285442c4bdd85c206725edc49b02d52f6609781e694a316dc2c78a50979f0d9c5e74bd7898a11fc2984bd58372141a161c3bf05852f4e121873497a302043984bcf8e8e0d943a74ba989c614c24fecb1513f925de1d58ba887bf0f7c4bb4bb38b1e08ac5d94bcd8d1209f25e5c4c302ce0652069c3bf01a52f2620f8436978f135c2dc4bc586e628543a1491f850a247a5e1c2c906112f062598afc95eb1c3437e8a19072a0ce2527c4e90d8e237c57a49b7826e26da4a5c41f1295291e1928a4e926711d421c419b898608a40b3819b032a0754019446b88f224ca145c28b15e10c0623584ab0602291a499c41d12652efe17882ef0b892ef60868bbb8432098256fcadf0b852ee6086821d04c12ede08683a51751116e492829508b52ed63c982130ef12bbe11287c6947b28f457785c0976716dc5c185b5077e2ec625d8aa0975f02a45ae82c695db0a445764bad83420694505ca0b03dd1b5646f8663052a1b5422dc0890ae607b40f881370a8625dc2e083dd09c6116a497c3bb125d2eae2398937883a24da5d4c21d116e2862007c00f002207b2360c53f0d81015602a8112974f192c09e4797848608f43cb4b1386562c4a5d2c1c511e12e8e241831505551f4e1dd87d2973f0a1423e82a6973b098412f80530386044a277c93d167d0f7e2e084f109de0f7a5cbc1770855285e2c78a16972b02a4506804a971f040c0858600971b08a453c44db8d56136a55fcabf01452dae2c58aea96d3021c4a74b319086159c41a4a7394e621e2589c0a900e92b86260843a9437164450d4ac38b260fc42f24abb8b2a2b5a447c479111d2a463c884cf097a2d8a526c4c709722d8a51bc59307e2176a09fc13f009528ce11b8260946308fc0e2825e943f059c4004a17845216d2033c52d00ce14ba509c3c116c5284651b851c881314bc204853093e707042984695890e1a524f5c5890bd2176a4c9c4fb132527761b68ac2932711e44c948f5876a23d24c9ca311635261e4e0887892ab0224526494b897e10ea4a2c49f095e10dc09887909277179c2db492f879a0b1a493c593119e10e217cc347069a28041f882f90671246606880d501da016c08e43cf86460f3a47ac3c1058d239e4678af091b30a540a448cf850e0b1a44ec3cd09a224b2448c28709aa10f2445c5b717060eec5b1483389f62c6a417c5e90bd621ca415c23314f1208e2f38a9e903f13fc025434f8dfe0d3a40dc8350ada1e8a40bc83707961d92409c1c916251ff627d84528fcf069c47847d3879a294a3dcc53913d51e861e28afe808b01144c34783808a264a163c045058d1d8e02289188e8301144aa41d1808a074238ec04511391c2e022893a8097011402546ff808a222a377c4d503391ba60228a11058d198625886988b4f107414385590b2e16645b144e185821e42219c22b11cd0f861dd82f9879a2d8a17bc92f066d0bd6210859716d50bce2c5858d16c50b0e1948b6885830f841e383b716c6162c5ac42bb88ee0c44153419186d6) (ReplayFast.packedGroup 6 0x119c23088048023004c008844680670774331866d11be05344bc85c1035612340e784f30ca21b62004c579179e0fec001821d12ee0eac463810302161bec383870111be229432086a90b82170c4cc81a50c4200fc30e86b50c6e1b5c27982b709160f8c18e86e3061e029403f8333001202fa010c129083610aa001c05506da142404787af179e037c01087710066000c38a88a512be21fa001c055011e1ebc2b48bcf01be000c010877100661f1c21f8a7f0132257c3c840998f8e090c414872b0a1205c4107887f0c9a19e455786630cda192c0e740338ee208c42c78033022e1c2c03880c3162500ce1e58231139a07944fb4021800610fc06f83410f5e15a45e783fb0486015401087c703ba16144e382110cf2198c33688df049207e453f85c301421a8c0e7402180aa0424059800301be1ebc2b48bcf0486023c2de802104ca19e433188df06d6202c23d86d508b60f742ab8aa50b89008611281c103921e4409782c113ca07ec0978bcb044a163c2dc84d70dc22d8a001c0df0f5e2f3c047850910d6000c3b880330ee20f2c11884e90486163c00a85b90392278c04c87150e22229432282650a36147407f845f05f60084431409989d2090c4b185c50a860f7416188d110c6117c5748aed0db500ce3e38a7b0e2a22941ed887e804330844684015982a1e42001c86b0f5e090c02a80030f8e29ec38489c68007015403d8109016621ac27480df06821ebc2b4824310521cac04785bd0b1e08941b580210e2a1c3438888a50c1e19ac48b8629161e099457981c103921e4409789e50006022c303869104d627444318a7909a600ca001c80b0fea1cac0f8809b03da151c0ef8015026e055c484845d10c6110c135868d0bf20014001402180aa0dac08480b309d2037c1a087af0ad22f3c1fd824310521fd4395808f0b7a258c2e285430a7e16042c180e903e207bc0458099027204ec1f186b30d621ad42fd86850c42008417f81cb161e187c34040e9844a163c1fd86650cd2198c48b86450cf209940e081c90f2204bc16089e501d207ee2d5803281d320a43fa85b914f2127c431845f1571037e02a80af86b22132047c50903f615742b487ae80ab01542b4873480ab08ac02a86790cfa198c46d874f0aea1cd45cd846506d21cdc51487490e7a1d2c4db814c80ab14240fd8bd3045614143a7873300aa1194234874b126e1d2202ac22b0e6e1cd43a7850903f62f4c5e783fb015e1cc4282871701be0f2c4c086eb0de6198c46f8645029a0c8453f8a7b026e03a43a5808f03960994254849f0b72154c2a6805481bf0834119825f04c21e043bc871b0eee072c0e281dd0b0a044c51a80de8a0b072412f820f0e6d08ae39a85bd179e14240fd80af0e9e1cc41e5822b0a3e19f446d857517360da4514845d08ca1d2439e874b14de0a5420e85730a09147e05787310a8a3062047c73f0e2e18843158357011d015638b80550a3e138c229847b0c070da439e45458a1207ec057873104562f3c1e587170e6a16f45e9874f0b1e0fec0e482650b72127c2e3854513021bac37986450a36237c27684a88a8b1174232846908de1d2c3a4873d083a28e40c644a993021bac37986630c8a0ea402a85208753036c54181f38a8607c2057cbd3015e1d3c39a84a903e619e4331866d11be003c5df835706d21a3c2a2832114fe073c07483a88a8b1ef43db87c30656116a254c2110e6d07ce39a80af17a6097c1308a310e6e040c39a874f17a616140f986eb06ae15d4232850f0b821c5433586730642073c1d4c64f0c06023a0f9c6630cda237c0078bbf171e192c53d81cf83ba1614602814c815f14240fd85bd015e19f446d874f0aea11a4232845d06d2163c284822514521cf43a587490266107455b85c7147102be3a78a3d0432083428481fb0b1e02cc5e787350e6602bc0e284ed025e066c60f8a790b721d2424f8b9b08d207ca057c50903f628f410c87330e9e08342c78bcf015e07040978bcb183e16e426b82c70dc206361ab8744815f14240fd8a3d04321ccc106858f01662f4c5e785bd04ca040c08583a9025e073c0cd8c1f0b72135c0c682c704120814057825884f309e42548544947b2f4c12f82610382072c0e281c902060ea628481fb044a1d3c2c78bd3179e1cd438b873b0e6604bc0f38bcb00ee307c53c85b90e92127c26b8b9b08d20b1c37586ed06ee237c3538917075228f249bc475126d037e5df87790e36161406f85c2946b28d406c40df84c2097c02980de93fb070c10d89fc95db15945764a3d977e28f20bcc46302f11b562b486d480ab0bac02a4bff8bda30324b7c5ed12dd066e15f819a949f15945274b95844e2e525d9c22717fd047e2f6811e886710cc5d949938ae2264a5c4c211171107362af81cc96fb0af45be40d38456034a5e5c229179524ce20e8932974700745d14baf844e2eba49dc58912751ee610e87b8978b0fec5e24ac38ae22b0a51bc571146d286e2b78a1a82df10940b74b6d899a2db2321c4c50c850ea61d482790a8930861f2840c983f0f1c6054c1b8216099a0fdc1fb10ee0db460d4c1d861e07c260dc1fb0ea11a3e23285750dd61bd452788a504d60984518868f171d07ee0fd887106da1d32600c5790dd6237c2e086f5114a2f3c1fd835704be0694407450b839e012a0fdc1fb06da142a587c10f0396)))) (q (q (ReplayFast.packedGroup 6 0x2a6414a83111746268415d82c707920b7420d83df0cf2237c11d86d48837083410d8733025e0aa21efc26104be03fc0e0840d0a620fb452540098af200fc001855d043a231c60086fb0aea1184019800885e702a4603409f807e1574600407d852a2a6460f863680eb2f3c3a1403f813e00fc03a886300fa1a3c1dd83e111a22d4203ac07d013e0cbc2cd85bd0b521a3c1e683e1078604b417980750f22130c2da85f307be08443e3816703ae2b521efc74f0f5e090c03e809f0d1e0f0c42c85bd0b520f3417983e100ea1e4426185b50be62a8c33c866d09861ebc0eb812f032a2f2c0ac87c703ba25e203ac09f007e1d3c3d7824300fa1a3c1e1885906ba0cbc5a983d114c6166c09683950b5208645de86790cf6198c46f863d122e1a3443583df018202f403b809d067609c420c81e7024e01d4044841b08590f7e01f809f065e1ebc3a782430ad201f41e1885906ba166c0968bbd0cf2198c46f868d10d620a439587f5004a009c01481390a860f7a09cc1ef03e204ec09c85fc883715a40f881ed0a86110420d468f863e027a346c569109a2d4c22d45a9841a1ebc2b482430e9e027c197807d044a1f1c2c281dd0d1a0f841e185a90b6221641ae8aa3109a2d4c33c86630cda237c19089790b82170c044815909c60f7424e854f06951a3604f87af00fa08943e381dd04621dc4121874f065e29b433c86630e062d4c319462192960f822e4c395063d0c762c782250b71027e41f800310e201f45e7809f0ee208c408f409f8f5e1d3c084800310e200fc2b48bcf062201f42f6824317ee047c1068225045e1f1c3c8809f06b22134310831d04ba19e446f85c909c62f8a310c5ed131216c44ce409f841a0c442f6810907ba027c205867b0b62097418ec1c11315027e31e83fb00f620a43fa83dd08160e541e383b706b2027c05d80c116c60284014848511dd01f603e803f09e2218c43b874f063a2164088807d0f5e090c0748bb70f22063e0c78770863b0c7401f84f100f9187e2b3847d12d613cc25c80c28acf155c20f80c3110113ce193888089e31204099808515a50c7643b8863007e01f419785790e9e0c743c887af048604bc58687710212087457e8261093e2e1c33c83110906075c46f853109c6106e2de85c10b8a156c2b2856714e60f744358b5314090c7e1938632863b21dc01f807d0e9e086c49186fb11be1ebc121856901d226cc4fa80ff021221c41ee877106222e1203ec83f00fa2af418e86210f210c7603e8877107e2af43a787af17fa106c2bc88290fea0c743e381dd063e19e433d86630cda1bf419081f9143225041bf83a7157d0c7e3d7831d0f8e07743a78abd08362fba18ecabd0e9e2ff43b882b78446259203ec83f179e20fc0018871007e0c4443188770e9e1a341a08abd0f5e2ff43b8807d0f220c74097822d0f8e0aa415b886b0ae60a5454c89a116c50ade0ee8213000621c43c881d7007e120c3a78bfd0ad215e441487f5056e19e433d8be50cc619b437e839b074e092459b42b783ba084c3a7857910521cac4cc8261150e043c278865f0e2a067c33981f680fb15a43a780030af220a439587f5043603a4491853d038604140878bed0df61c1c380860711be229435486d90b82187c15b839b063e13cc20c86e303be0c3c03e827b12d11a36057874e8cd30cdc330c281058d19462ab86328c9f13a4574463786222e8c4984545844608843aa403f90161d3c01f837110b100fe01f85450c6e0f0c326c3230c6518de3a7880b06d620fa315c361101518a6282874e8c4704bc45f4583810e27da254c495041110d60ee8702807f1ebc1218877007e106c2a284350f22188441f834116a6160c33d86fd0951188643b874f17fa1dc4116895c886b1ebc12188770ad200fc20d854510160d0421a883f16a6160c33c88df13ea0f7433d86fd026626cc4a08a1910e2127c1ca847f086e272421e891b01be154c14988ad119d160e3a78aa304c2216408485828c3f15e41cf826104be041408781c30c42181c35a809907c624fa2fcc4c70879169e4a08a1905a20de434a458391d21dc22a2c74f0a3f202c282c3611099106e109841a89e3258c278865e89530c8c43b8a1909170e54319441b8436305a04cc4b5094a1a72047c32315e20264047403f90ee1d3c431803f10b204443d7824301d22edc5e7879107031dc40c7883e807f218c43b88290fea1d3c1fd803f0f8e08f4245883f0f5e15a40ee83810e0621345a981e508350e06109823d0af2199433186670cde1bf433c870f03f2128c4a08a1914da27d41c086608917202c21ac36b0e9d106e474867914da1dc201fc80b0f5e0fec43b8863007e1e440978221063a241c41f431d8f5e090c3a7887717fa005201fc56904861d3c2bc88290e56086c59f80e9136614f437d8109020a043c0e188df0ee200fc31089f50b82088c36b86b5063a234c27982b707c50c7659f87010d8612cc5fc86a5107e049c45f42ff844622fa135cbe91765023e047826a8587131c21a42c187c6188c358426b8646268435b88e6846715a453e422b84361dda0fdc0ff0cf209820f2c8df0cc6161456f8320838b23a43b7414d838a2aba074c21b1781037e20f8b7481870ed450940bf8b1e2e3204cc5a70525023e2aa85970b32233c19b407f8996250a02ac21304361cdc44187328027) (q (ReplayFast.packedGroup 6 0x9ac0e484af04be19e433d86630cb61bf45c08409083612842cf869d0a8618640f881ef000e022c3f3427f87922a6a135c77104d61e420bac6ff11620ee40ba827e8c7f2b5c027463b86ce2162002c00507be18d61b688788177042403d80ba8c5f132c5994617852a21a22ffc20d0ee2084410c87c70bfe1e42270c20d0ee2216410c85e909c1047e42c811f10e118563df82390f4d17fe5a0812f12cd17e61b687c68b5312ac53a85588b2f04d44824541825610aa254c2390f6112961c68558892b12640dc8502884f2e0c2da848f16c50e9e117890a86a708c45bd400586b20012128c2390f9208dc01b4005800a08dc1ef825104720d9c3d889cf0f4a254c3d343338bd22dea128c005046e0cbc128836d06ce1f1c43b83a706660d4a1d3c95310b10cce42785e9044a2e0c2da85b7040a1254605427f89ee0b1a128c5890b2a1f220c0c5910b2621c4426877103022d8a028c57d0af60142101c815005500161b680048347074429941818bd60fac18683c90bc2104427f86fe82eb1bfc1e488b081cf17ac2ef85dd07de207a028c8f1151a2b1a002c0050f8e08e43d74005800a0db4414403784462aea014c0b304a100161b3800504360874106823707be00dc2ca802910ba1e543ba86ff02ca02a41014037800a087401b804f86da1dc201bc237000a083456b400586da0012015c7eb0e4223c2014c5450b2a165c2cc885d0f2a1dd45aa83c9006229a45af4007830e060c003802a800b08dc00283df02120942002c35906ce109c1d5807b006e08dc1ef800504ce0e9c45a867b095e12cc252863d0d4e1bf40608409118e009c2bb8541009e0ccc1b58692800b0db401b81c7084e0eac03d81f507be1cac3fa80290812231c2d280510a82060404c80e70182185c31f836b0c621aa404d8005066500a60d183ab00f61bec38387010c1e190435480bb0182038c0ba817d004e00a4303861d0c3626b43458635061e18445f9833306d609fc00d809b03d6209c2fe43a7874e12d445a442d96fe2544426442786da0f7c11b825184a21a1213dcad70ee101462048051096a1692128c2230ee104962f28571109901463fa872b13f9013e3f687f90fd610b43f94037846e1a341b6804f0cf600dc0d18266809f01ec13d403783ea1a341b683ab00f608dc1ef872b04f619ec1338051006e1c1c32080bb0182038c02789ac806f0f7c11b868d00f60db41b3835904f619ec13380510c5e0dac46385770a8215ec1d585a5081201ec0fa82370f220494110895b0bf2027405d863f0d520ccc13485ff0d2e19d430a8251006e039c04d8005800a006a13dc3ab0c7a1bf405d88c7013a15dc4ad879080a31a341b683ab00f608dc1ef879100a21c1c32080bb013a256c2ca887880a31a341b68791046e231c0288577024b01b44ad40518d1a231c2bd85410a7e15dc1d585a5081209041ac836706da0f7c02881cb0836129c55a8883156501461d585a5046e1cac03d87f50cbe12a4028804f044203042fc82050b5218ec31f81590c621aa404d833303d6109c13d81248963102425188f1074e12c42d2468d846e0f7c1b6868c824b10244b681250c091a362a2868590f22aec3b845f9883612c42d4c4a91396211c4338ac510a616544a844a98f2a1e243c787870b2a10b62f5895088370e9c5c944098afa2fd21f1ca810af220b21efc36d007d0f662c5858d058d0e6e2cb84a88577165c5ae4275969a00c45d7409f976a086c4ac407d898a2e2a03ac003001201d43a6807d041a015426285ed0b7630242da40558ea2015410e8bd080fb01f400480030e9a09d403a407d8012000c3a6807d0e66132403a803f0aba1cfc39d87170ea22f4c04f83690e7a0c44514857508ba15e4212813103ae288411d85310506229427182610b8203fc38686fd128228641ca839b074e103415c83e5090a0b1a03ec07500061d3401f855d0e7e1c5c3a88bd3013e0da439e8311145215d422e8579001201f406b87830476229413080ff150604cc38680df0dfa250450c849f072a10f4206828307ca0b1a11dc5790e0e1c544a089350b8101f603a80030e9a00fc2ae83fb00fa1cfc38b875117a60da439e831114520d5c3988009173a229423f85790e7e1cec1fd87070e2a250450c8b150476127c25a839507361a1420686b1022a0f8c3c18ba90b7d08ee23f83dd07ca0fb42df878309c61024263817389720b1a085c2830bf101f63a8857900061d3401f855d001201d403e83690df61c1c39e88df114a0c4423e810b0e6613245e985c104be138c4f9410b80061d34004803f0ea215741b4873d08fa01d4188807d0e0e229437d88df06ae02cc2bc873f0e2e0fec5e9897713ea170412f826301fe040c1ee84e30382070c303840d0a621aec1708c1307b10026004874280ff00fc2ae84690392229c2ba40098e922f4c004400f807e2efc007855d04be09840858103175a197a03ec579118d002600180750e6a1d3400485ed00fa1cc41e5823114d601fc2dd407d80ea00fc2ae80030e9a0024059807d0dda245c37a88a50dd619b45ff896f0e6e2904399858503ba00cc4bc841908c2097c0b98b9680fb17b42ba846108da28a43a5807d0e7900263a8803f0aba1c5c39d873f00121cc411d8c010426086c60c87368477000c3a6803f0aba15d422e846108da28a43a5873d0ae6) (ReplayFast.packedGroup 6 0xed40a98982830715c41f581791596030a0aec43f000a216414e815c82bf001442c887108f2120c405815d85260d8408ec84d16a62c9a047c019000a20fc3c8877110ee023c257811c811f1e4410c81090f5e001441f815d0392099c33d86fd0b4a0e541d288590396016411c87c709e2202c1b0884d0ae2023a0aec005107e047608e812d86e213c4405411d800a20fc099887108fe037c096811d10b104b62a98926823b001441f861f101604742b88504823b001441f861f025a0474435412d93f620cc14b411d9016001441f843f05262b44282405984c219e433d86630dfa2e040f9859e80530b3434c4019803216242cd80b3000a20fc3c8812d00520164106820f0f8e021c15188c10372047204ec5891045016601488590222001441f80b30b3604b43d7858914d608c42f385b910e2127c40981c90cf6196c0c187c713b62da44264029800a02cc2cd812d0b1217a4535402384a60b1200cc0290f221ebc43b821b000a20fc08883fb04f61f1c11c857f04c219ec37e80191242218a00cc23903ba086c08882610cf2198c381884d0ae215fc33681f9013a07dc0ad815d02be00145a9867b0dfa19fc41f87f510521cac13c8871095e07242d28b81072a0e841cb824915fe0c1434b88f1101617ec00c802300b109e6099808708fe037c13c8559083a21ac47b856b114109ee043821b0166165411182ff026609ec05488f710c608dc48c84b304c20e5458040298f5e216443b879100521f1c0ee8239000a072c4a48871063607c438181ed0ad6213409b899310d50c6e2bf821b0cca198c33786fd0cf222ea014c00510b220fc1e2802901fe0a8e111858284f3154c2aa8593086e1aac5b1402980521f1c04f826b800a20fc3d78859047207741e282610cf2198c043870316a60ce2115c973069d060e11182ff024e060c054891483970224046884d16a6243a014c005107e16f442c83c50446021c0148741037302a406a400586da0f7c002887881ab035402d80d0832308ac3d8400586da0012057c253040a06e42f2406b952e296425d878e800b064405780050396138403581ff86ba2132035c0050ee208443e382190f2204bc10681e703360f7c4e7814909c20fec197857103fe1d040ea801d00d6135c5b183f115622cbc2d585db16921124226815680d704bc0f385b50ba20cac035890c83ff17fc00241cb815e0f7c002820d066609aa0a4c5e71225035e12a809281770ca41f8834a815f21dc00280ad843a086c10980150f8d00161b683df000a21e2052c38d07f1001e33c867b0cc61bf40f8854313b100161b68005000e02b443880a50bd209aa056c5eb0c7501ee18a898a800b001413540618ae216dc4968989146e0ca41f884ff0726177c0ff80ad04ad0016002836d015d00161b683df000e018405289cf12a615c41f589eb037e1ebc05d87c701de013c12b8395078e0edc06b80f916c61214247850110d615ac43587af03ba1fd4414872b0ae20fac05289eb09c601ec084800506d60524209890d10160a44151829f06362d2c431845f0832110c36786c9114a1a9c48b862704ba09e42c381cb174902ee1ef89cf085a089421340a586da042400287af10521fd443b83ab04c2102433c867b0a8614e42bd857d0afe198c31e86fd03e202ec20d808b09ca02921a8c95307d615c44f581bf159620cc1b38431009e095c0aa80f905260d4419482c688630d9c2b883eb1596254c163842d876e0ca41c981ff0b6d0d9e2658ae680c30db41ef887100c2273c057857107d620cc5658bfb076e05e4149839e80c321dc0038109000a01843e3857f08110d6618684fb08f22de42f0852d0ec60d9a030c87107f60f7c197859506d60d64405884d085a0c440aa817909061d043b18061130614dc1568ab108622cf209cc0270271102638e826081df15c44a983eb147603bc4f581bf04ad0e7e19483f111590d4e16384bb10ad0b66549898509762182003c00704d5060651c884c809f03bc12b400787be001c2f48353009d05e62f58a2e82ab17ac18883eb082500c658c8256800f001c204836d006103d645b859e80631dc4111822d0f220d6400287c70afe0e7c42c83df0f5e25245bf887103ba1dc4426857107d600c407a85550b2616442e98b63079209fc2cb8a2d0dfe131c40581bb10c6264c43582930ad605e41a88665114100c6002857f073e21641ef8b7f030217e2003c35908120db400280070afe0e7c01883df0ee21ebc5bf89490ce900c6204826b000e18fc2a985930b2200c42e985d50c3200141b681dd0afe0cbc3b88b6305b2167c24f859710e22e1c4a481550f21165e13f830d0ec614ca16cc3c90e0e1a1445282d90bee0982018c63f0c32001c002836d03ba16442c985530afe0cbc3b8818116c614244a483c90f2200c4342859f093e2e1c0aac1350b2e26ec0aa8a428d0b1bec383866d114a07e44df82608c7f001c31f85f881eb0fac58d84f7037e095c37f80f504fe2d8c1948b468c7f0db40fa884d0ae20fac2ed81bf04ae03d407c863e8ceb0f6c3c8463f8ee202044f045f992a20db44264007800e16542fc4007800e17e230cc36d0f5d10261b6887686cf0b84208426b86da18ea003c63f04a60db41b3836b10ee1dc43d7884d10b2202c3a083eb0dfe178c1fd8253000a0f7c41487f50e562dfc3a086ff009a))) (q (ReplayFast.packedGroup 6 0x226c07c81bf0095009e1f58323121a28ec20580ed004d02be1f585710b2a25442ed855904a6125c2258502811f0fac191890d0ae22b4456588f5147605e420580ed05260c5c09f8992803300144208019011e1e8a056c55f11f9023e00080050f0a0dcc41b85eb107a2cec1b18835000a25243dd8595095e086c2b883eb011e179411b8af913ba19f446d8b2308ba11944e1883a811f00143f4871f1022138c04786f50dda1bcc45286fd0c8a28c4133859f0b4a14740828095859a0142047c571000a2c8c5cd8465107220ec20e8b4e8033000400288410f0a086c3d18373106e006459d89490f76023c07f81090eca088c03c8595000a15c41f58951015e095447d85e313b9023e00287a304ce19f41b189dd11b620d446c8b2308ca20ea00cc005106e1e8c2b188410f0a086c41e80190f7615fc0ee823906361c0c0f78835026e15c41f589931596023c4e382610eca03fc13f815515420a4c2c983b9073d023e33d86fd0b420e540bc89dc8033001441e883710821e1410d801900f30d8c41a40198b2a00141f58951163608dc129825511f6076c18b81750eca0424130867b0dfa2774205862500f5005e1148a170b6e0eec54b401589822f22006c4a7107100060068005107e00041178a48800300340008005020e20fa000c019001a023c3d78877000a20fc09780ad04c219e433d86630cda18f437e801510b217d40eb8017000a20fc3fa872b02e201dc4f287c70afe07740fb8b0d0ee20e943dc80790b4a07bc2448123034e000200bc12f023a1f1c2bf81dd03ee05645868771074a03042d2801f093e065a00ac005107e02b4130867d0c6219ec37e86790cda198c09787af02e216f41fd81cb16fe005400b884d0ada001c43180ef0c55005e3d781710682022c3e3857f03ba005c0fc809b016e168200bc1ed026e1fd4395857f03ba27640fb81f10246069c2b584a1028e005c000408f8f5e001441f800d025e023a02cc35d10b10066002883f001a00642c4822f16b2222a00cc00d0032025402c411f84ce2c244b08b5715190166002883f10ee02b409788710f5e2134046856d0702042428f808f04c2001c4318059050a1204501411d825e022a00ac771002a09ac3e340c389060c441e2822a812b21dc0068005107e04bc3d78019031e02540068005107e075c0c780b30a3e0c445038a0901860a6431b41078212063a00cc00d10ee1ebc002883f025e02b400c8871020e2e1c0c78109023a025604a8858823b15c400281cb07d62dbc02c4107800a20fc056812f07020424083812d10b1023e11c808e820f15c41a08005107e072c08e83eb16de03bc1498475083a251402c40ef8902159c1724019825e20fc3d7801910b2063c04ac061011f1f1c045c08513c9018611c89ed11662ee2018c8cf0585009e032811880330d0441f811d03060574149400d804a00643c887710062018442c81ff0f5e018442c80950432204c33f86450cf6245c002883f064615c4047886309560c0440580ef10d6117c20c80270fea20a4395808b001903be2b88323052a0be2006c219102619fc3228301095619f4318867b0c7a19e43638663039215ac22f84190a4222244bd800c8117001441f8219102619fc3228301101612ac191867b0c7a19e43638663039204243fa88290e56022404588e1124a0a44435856b08be106417e844712f60e64083408f800a20fc099808f15fe0a14310408f811e216204ac1ff08ba0864409867f0c8a19f4318867b122e18f433c86c70cc607240848005107e1fd4414872b064615c4077886309560c04574852112f6202c23d886b0ad610642758095001a009e03b8afb06750036084821901360ff40608027001a006c1208c1d0c2502562b5845d0112022c47082fd05220e642238095020f07ac0f48139018103be240808e80c30724002883f0b1217a41e185b7044a001441f83c30bd21ebc2c487c701de2e244264031800a20fc43887710062041c0ff85e70b1215c403083bb07c2262427b8acb0a5e0fcc3c141078906023e1b8880a806321c42f380050f5e162442c811f03960d444268aef0ada042410c823903ba23aa012c0190f221ebc3b88877011e218c01884b3043204243fa88290e5600140e4894904ce22d433d83a5075a0e7432d86fd10b2128c5c081cb0d3a001c32c823f0482181c0128189030e04a40b1403190ee023c4318791096600643b8821902121ebc414872b10e200c41d285a5116a1c1c38281c1038e070c45286bd020e2ee430d823704721a7c3e38595024a21ac2b784fb08f217742f2837106ba202c0dc8180824b1ebc00c879110ee023c43180310ee212cc1d282190b4a1c1c4528bb904721f1c08488b50386071c3958829020e186c34f82370c021c1435e87010d8607044388005087e10640a9837106ba1654438884d16a615c42ac815f037204940f9c4f7084506e61ee85cd08060bec18485310592124426f415f8ae221c42ef85dd07ba0fc427b840317862d8a0a9c7f50e56117424184290856202c13b81290bf500c64388005107e16f442c8b7f02be054c43584fb112e05740188297062225cc498804b0186164458c403189f615bc4c689f108aa1d042a98ad90061057627d856f07d628dc565835916c5054e0af85bd16fe21644388005107e10fc0ae880b0622060c14c863711fe) (q (ReplayFast.packedGroup 6 0x18ca0c1c16302ee00fc1e1865103061d2430684f30e9a11bc39e4183807e058c0bb83c3048610fc2ae846d17361cf43a6896f17fe17b4399873711f21614107803303f50606121803f0aba198c46f81f1068627d2052c0f1014905de0bb81630b7a05e602c857306460a5449288cb01f60fdc1c2863282ef1b3401f4175841a086c10e87330c461cc20b6c35b0e89058e03a874281cb093c0fc80e50b85057e17f873082bb2c2412f826102062a320adc10d0432099a0aac4d1058d054e2308608828f20040fe8a1a820b12ac0e640d788d215d2064c24d03ee06a42e040958ade1ff2028c553083e05b40b581b7040d009e2c785b6804b11fc5f3401b803622fc17f808700461d4439a87330e6e0c9c11c81dd004a0c6c0aa80890672032447b402380560144013401b804a006c04a87508037035c082801b024e1ccc3a48327096607343a5856f01de008c47481468047165456b80a90045051e00d81270e921ccc25981cd0e96086c2b181470e6e1bdc11c81dd124a0c6c4504105812a1cd206bc0871192054c111820d010e0e541e280c901ae041404488f681af035c3a84105820a1bec331815500561cd20aac5630036230c39b415384620096012874e828f02543a887330e921cf439a87370afe12cc236813f8ac6225204ac02b012a009a096c4b3135d04963608894823f0dcc3a541058b4216942bf8b1080b31bdc42680590e9d03be2c88aea81cf084c2bf85750dd61bd45d086ec813f15fc37586f50dda19b445286fd03ee036412f809f0b3d02de2bf8575112a1bac37a866d114a07dc06c825f013f067c0bb865e8137237c331832308b5025600080051082026c43680950181026e0998865025e1e4c09381cd095602da028c00100321e4c04f80b7000214240e485f5013621b42b7836300a2213a04dc00101361bd4452826704be04243b982510f61030e19188e8816f20bc06b409f8f26027c10c82ff0ee5026e2af857506e61194417885a812b035c2b8805195a20a541ba880c8057009c00c8001003600ac2ad855f141e1eac373832308f60a545008347069a0fc419d833905b62982015c1910eee1be42f580b70f5a15c419181c915a223a43ab810904ce1b9c33e829511b622142ba401b803600ac08380008057006c00080270032086c37b85eb016d006e00c85710646006c106809f043603ba00dc0190002009c00d802b06e61e22015c7810efa1c6c2b885eb15a21e3c1ba877f052a1e342328b230dea1bb445289170dfa00dc518802b0eaa1e843c589d9094e106402885a5059e10a2015c109023d006e00c8001004e00ac2fa800100560c8c2b8856306e61b341ba801b14c6030c04383cf0f7e0ce45818223077a156416380a90936082200dc001025a00dc05784830e4620643f683230ae2098413382370c2a071c2ca861b0ab213c4308841710a612cc04a80e708c2073459186c5025604a437a8077003617f4307809a812b15c41918559068213ec3698a010ca22b0c16a82c680570c8c2f583eb121a01c41ba83eb064615c42b188e9024a042408280c3117207143b087590eba1c6437a86ed0de607242578595114a1bf43228af90b3e169401580af012904961f5857115a2158c092867d11b615d409f8323039212bc24588b4827f20242788616824b09841338237047207243e285950bca27e4105402b846e096c50840278002009c01580d786e6216a015c001004e1be4000802700561bda06ac08701522aec06b88f6806f0904556402b8002009c00c802b06e61b343c4895710ae04b40e4894915f2099c06a8237006e298a015c019064600042b1802706e61b343c4895709060494096825f04c22eec0e080c3010e035419c8223077a260c18a802a825b0c8c33d86fd025a1efc2bf85a10b3e0e54259888110a504b619185710b2a15642788853096616941ca8650824b0c8c2b882370c2a16542ee855909e213ec0f940ef843a16543aa855901522aec104825317b5039e1b9885481ab0dcc3df402b8e822aea013c02b0032009c07340d181a2035438540e7800203061b1884e8057000400c8027024a00ac08380b7941e04b4073810901fe030c06080ef016d04b6073812d0dea229413381c902730d8c425412d86c61b7c42584f11736211a092c20d013e086c10e85950eaa0f1417982a280570004015810786c61e1a047c1dd04721c0a015c001141e023c01580e70187077411c831b012e07c2015ca0f01ce15fc0ee823904c20c6c33c867b0e06092433686fd102a07dc0fc8b150b42167c0ad837f072a12d436f802b0622030c0268930811f000404780ff021202dc1e288f90dbd03be1e282a2815f08fc0e18af8811f0004057808f01cf0d8c3d240af86c61b7c3de859504aa094c3a08783008a0a645d1408f8002283c04780af01830d8c3de40af941e165401b80c1015e098433e88db0aea0d8c36f84f1108e11844958848815f08fc12080ae8183165402681c704ce19f41b186df11b613c42ba80e7108e15bc2308848815f2c54057849f096612d405b8b09156604cc23f80df123610f459a88ce815f167c2d2857d015e02de1b18766815f0d8c1d68202811f1c1c38088a511b615d41b186df0622030c3b384f10212211c1338461038228244244027811e0fac191890d0ae22b4447480af004e23d42c889510bb6) (ReplayFast.packedGroup 6 0x11a44018853069611321d5c8570ed200d43c48bdf106e0bfc3df87d912921e9a1cec4690aea2254376853f122e1bf4214842b0b4a2e4433b800b07562f320d4c1dd03510bce179839c889b285441b409584d609fc04a444784fe156210ac24b12c5061e14289e8806b00d442c41018422053a02cc2990bb500d601a8789025e04043a387d914c61da401a8789025e001441b80590422022c3df40598fb21d1c0028837042a016442980350f121e9c5cd86f5114a098408e8614806b085402c88530fb21d1c0e480350ed2298c10c82670cfa236c5cd87a6806b05c402c8853042a1f643a38005106e216c04383d104621e9c5cd86f5114a21f43df831d030e00d202cc7d90e8e001441b885b00b2111c4978aff0d99111e3ec8747000a20dc099885b12960a143664215842a01621a9c2fd059908563d388570e8e1f6442d844d0ed20d4c10682250f7e08542a985890c1a21740198852842b1e9c42d8353044a1efc0ee87d90c2a0784106844d0ed21d1c00288370646158c42b8447006629b42c288530cf2131423f80df0cda237c21e892f03f2085453888ce888f216c1a987d90e8e001441b832310ae2174547844686a71d1c22687690fb2298c0028837010a1e9c42d81e717b204cc3c488530432113c4e98352889f158c2de824304c219f446d85750d9a11840bc435390ae216c42e8a8f127616d45c183bb06a511363ec8747000a20dc042894f10b5111e3ec8747000a20dc42d86cd0dee18cc2418571125e16c422340338ac6161453686790cfa00cc46d84611645112e49786688893162c14883150939111e27b81b0887f0c1414c82fd036317742ed852f00ce03f43a081b104ad10c651588fc885b05c426c4427879a0eec54a41ed83da0c12006c00d1079009e11280268847157401f41fb887e07ea210c43f17a9107621f88dc83db10fc24a40c383da030a0bcc1790185060e0c180c2828f051c06140ef81de030a0efc43f03bd025604a80c2883710fc53242338466030a204c9c30185100649b80c287fb24cc06143f988d6030a1f9cbab01850fc65b580c287c3287c06143df911e030a1cfc93901850bd617a80c2873b235c06141998332030a0d9c43f0365011602280c2873328e406143979532030a1c0cb2101850dc64e480c286d724a406143679632030a1aeca7701850d6655b80c286a32004061434f9412030a1a5c9a301850cce49280c2852b0a54061432989fa030a18dc50101850c5627a80c28613112c06143058ade030a180c57301850bf623c80c285f311d406142f388f6030a172c47301850b7e23b80c285b710fc51f42cd88aa030a164c45301850b1622b80c28587114406142a3887e21a214cc4fb01850a4e22780c285231084061427f883a030a13dc43f053109e621f850684ef10fc149426b88e2030a12dc135083e2b82128c1cd001610a203ac00500e9082e2328b98830b15fc0c241fb837e141a08fc3bb00d500ce125803281871f74105886b018607ec3a540c3818621b41e1811f10a9061e19386aa806b02a401a40e9857a02ac01a40c381d21db43ee811f10aa21ac3a580051076030c1b1884881d31f74105874b0fba061c12884f110be0424074811d0f1903a62cd87dd0f5605c4074802b10dd0946435880706ea1d2a0f4c6ed0dfa1bd4452821d03d1047e08f886a830f061c435424f8bce24b20ffc41f0c19061e3ee87c3023e215410587dd0f5607fc0c3886c842b16144794185842a2ce200fc01f030909362b885dc849312cc44a423f843612cc58e41ff90421fc439381a703fe06820d3c57f042608ac37a41a18afe084c11c81dd04561c1c2d0859f05a2044c33286630cde19e40fc81f704c20dfc24483ff016a1a62089c57f0426158c2ba822b0e0e167c2d082d1047207740f780db0cf219b40fc81f706fe069c09184890c91036e11c81dd0ac607bc0f8857f0426167c2d082d1029e09840d0851500a6025c06d83ff0cbe044c58489fc845708e40ee8563114a19ac339814f04c207bc0fb80d90342014c5948c02841720ec0ffc0050e9507f6329816083f70d8c3268848805315d437986450dda1bf425784a1112a1694290857d080200a20a6ca6704c2053412f41f3912616920f6c41d0d5d07ae16f828e801f003c3a541e994622e440f2824102b907962508b09172223c45468c1a83bf1e2c0a9878c839729543bd4001800221e20e2c24b03c906e62c284b6835706dc24e41a98afe23120cbc2070316082a0c4cadb0b45060634486a082ef0c5429a409b8af200fc2ae86eb0dea1bb446f88a50dfa27d42e0825f128214342d3400f807e058c0bb83fb0aba1cfc38b87350486003c375866311be026c39e86df06be0c8c0c487510af227d42e083dd0d72030c044873103da08740d5880e81371cd401f8163001e1bac2ae824301361d1437686fd09e21d240c4875103022cfc0ee81918e66063e5f88a488313058c0bb818787860c7a0c1c57315c9003e39a803f0aba058c2ba81830ea2061c3a4846d17361cf40ba857902c6090c01f855d010a23241ca89b10e9a15e41218177087e058c39f8717072a0ed41e283c10b420b1c39886fb0e0e2a6433188df114a1d1400782610686060405781ed03be2e9c5c7418782c613c40b1845d02ee00fc39e86df08de0c8c3a681331392037c26382c7076a))))) (q (q (q (ReplayFast.packedGroup 6 0xc641f5850110610c6640a84e109ea209414582ef096e207418885750a021bac41886c707de0c643c1834e8633106418c44f585160bbc076882d096e207417882eb094e13d225bc829069a1fec25b8285071b0c8c4f44337870a0e3419b450181da12861f18a2b13010bbe15a82b3055e00f401d80390aba15842508830851720a414582ee89f704cc06f42ef869a1fea145c28b05de13f4188828508fa102c4c883e1876a0b1a145c829103a0a2c20c80ed056a0acc157803d007600e42af846106321b2c38783e310620f843fd835f04ee080c1918b2487c303b4145855f103a118420c83190d961c3c1f1883105de13f4188840b00360ed416384f70bc21d8c58b428b81da20b417784fd05160b7c18888290816006c1ca83b5058e260c1cb83150ec6205429685e10ac2127c4188579127a0f8a145c2ef09fa0ad415982af007a00ec01c88290516156c2ae85611062080c5658299146e0b1a145c7fb103a0bbc414846d01da13f415a82b3055e00f401d803909f6080c180828b076a140416386eb15960f82280c2ef09fa0ed41638acb130220c227ec30d0782102a27dc35f10510bbe076882d104a0bbc27d8829102a158427582f105d615d437586f30d8e19145558519093e12bc3c08135086e120427044fb903a20a4076882d104a129c27582ef102a0bc4175856109eb146430586dc89d7136440e84691051136626c84651051136622787fb08de20a2227c13306950eae172827f12d50bbe41287d101da20b4414832305de0bc41d588310af2108c2df870f11b6260447e844f06020d1a228c295068d0eae1d5873e889f119423782950ff50eae1d58829064624342b880ed105a0ad415982af007a00ec01c844f08a2177c2ed80f9037e012c03283c1076a0f1416386d1063608742af88a911f901962078065081511462c88593058e0dd41e089b90ff5113e2b88323046e177c2c88593058e112e1e08632875703fc084840f078a1d82076c8290fa213ac26c83ab104a2a1407683c309ea114441883498ae20fac56540ed89d61f4426c80ed07d620c422884eb09b203b41f283ab150a2094191873f05da0dd43fd42ed8896113c25d85b281db13ac1d58a85104a1364176840f081601941888277069203b427d8b69023113ee27583ab104a2a1420583110ff60da440844f589d6106e1e3847a87570bb43e884eb09b2142427a88310b1215c422f83eb0bbe176c0df841b125a0f0c1d544f58fa213ac26c8003068a2042275c82909cb0dcc39f42f78786102c18884c50a4a0bdc2a885da89c30d7c3fd44d9905212de40a83630e7d128e188853689430fac101449d8ac61e7a1a6c3750e7d0bb641482ed0ff60ad415982af007a00ec01c836906be20441b78203068b0c8c1e1863285db12743e882ef05da0c04182881510621e7c1a682430e2a1c4c335869b068a1cfa24ec49d092a2044523832706760fc4330449d892a021440844958fa2001439f44918b6e2e0c23dc3b7058d11e61f585da877b0f0c2db40b7842602da0aec21d02b90e76253839c839f092c0e743a98af20922064c585019103962c280e4857b03741d440e9877a03a2018c2bd006106e62b481b888ef11fc50e44758786205a1fdc3fb0be10f561fd83d488e70fec2f9441387f617d208dc3fb02350fde1fd83f687eb0fec1fa43d787f60f5a00dc41300351036206801a8823104400d440f881e006a205c40b0035105620a801a822b045400d43e587ca006a1dcc3b900350ede1db801a876b0ed400d4317862e006a189c31300350c46188801a880f101c00d4405880a006a1f6c3ed00350fbe1f7801a87d30fa400d43e787ce006a1f5c3eb00350c36186801a87830f0400d43c98792006a1e3c3c700350c2e185801a88e317ac00d43c5878a006a08bc11700350f2e1e5801a87870f0c00d446b8bda006a22fc5e90035116e1708ae288af12ec26582c688ab0c544ca445389a20d72228c0751021113e2aa858b0b1a112a221c13101850eae1d5873e87c320c446f83e287570014408434d84862efa18cc2ed05e2110a119cb3b107906f626183e08343092c11941798426053a0a0c1d50a15036e18082950699006e3ec801b0e8d019e0de8140806b036c2ba401b803604bc01a8005106e2c3400d403590b2019c01a8005106e047400d40358f4e157c01a8769043a298c00d817110321fb43df86150afe077407a89c70cf219ec33e866d0dfa236c0fb85a1161215d447e8489075a118415c4067806a21640028837003620643f68723023a1efc3d381a70341006e01a859b0e8e1f64015801b0e8e1f64002883710b205e4366401b90b200d42cd87d90e8e1e2410d801b10a61134015885c80371d1c3ec8005106e006c01a859b026611fc06f83ab10ba17c4227849f087a06cc14282870632010c13c8066889f21642af87470fb2001441b80350f12086c165846709e2200a226c5790abe118412443ab8e8e1f6401a83078b3600aa165c5791129006e3ec801b0ed20b2c42b8bdf106e021401a8789095e11343a3401b8596216442b83ab0266214c2348bdf106e00d43c484af0b361f6400d8b2d10b90b2e01a859b12ae1f620c0c2cb04fa060418343ab87561e9a226c1c9021222d41ca88c88757215c01a83ab10b220643f687230ac611342ba81e90fb1113642c846508de) (q (ReplayFast.packedGroup 6 0x8845b280070282165406683e712b61d041a88765005e0aec55081d9107a1e8c2eb820902ca0ab41c887d5034a0114232813509aa030a0a0c8430faa2d94066812f007e001c11082bb0e860d8c4ee883507ca0fb45508141061610541718bdc87231f541108390800f1f545b28221000e0e4611b82070b2a06dc4214007855a1f54066840701a21d9410e80ff07ba001c42182590e2a22941304007855a1f54066840701a21d9410e80ff04422d9415d8595005e0f9c1f5895b0e162a8441a881b0ec6016c3d181d90e8620f40468261000e20e409a86ee84b3108c4fa411b87ba0f9c1f28843166227d2066c2ad04b20334068811a819b0ab412c82210b360f5c0668bd8855b08840fa8171108201b41c28a5084b32d9415687d507ba088412c8595005e256c11b874106a21d945dc821d021a0e9433d867d0d021bf446d86bd0f721694201849f05f6068c41e85130aea20fa1a8c08114190ab611080fd040e165412cc8430faa2f1401f41b784861e8a036c2211082163c0db402f8bb2173409782210b2a081c1c880f7040a059c5508165009600bc0de883d107e06dc03687d510721c7c3f480a904031d940cb87a2837b140c156419783d22e6a022c8390b2a20fc0d2846908c211b40cb883d008a1ffa0dbc8410b6a2e0c2618aa0834b20fc2b1871f0fd208742ba86f503d2229441e8bb9093a140c283406d80da220a0a8c9d3074d02ae01f8841019e0024055805f020b0d8c4ee8373106a0c44069c3e5081502ae05585b3108102ae420858d00be16ec27088410b1a15dc05540cf80ea2a7a055c03f0846210402f85bb044a1eec2d9823d00ea162c0048aa114da2f1433c830d11be2a9c205405f89962ec202ec5790aba1f5438f86fb0e0e1c0446f88a511b61704130825f0aea2a0c02981a50a1e0cda00fc0ab16e6166402e801f0e16034a021c83d12ea16d42db8b83097612da020c041008609642ca80a9003f08341ed878504361e14104804302d6010c4208041073602042da81e7056e049c41c8259108202cc067801e80bb0f6c3c2820f0f76086c420858f041a017402d870a80bb08341ed8785041e1eec10d88410b1e08240db80b3037a0e6c24c80810b6a079c15b812710722c7c020805d00be054412c8531003f007c082883c837b08341ed8785041e1eec10d88410b1e21120acc3730771033e2f38432803f210400f858f0b720c1407780730735007e41f88410bce20f42c787650b560efc1e98aa1056e0d440de808110721e1411981e7024e2b5c2558159046e08043d18563173622f437a80ff0cba007c067451588be1362092c563024a2c8a286c4b303990c5e186831700962a8427c84bb0a5d142e21987648a0f0c5c299450595962a82281c4cf097a2a8205bc1dd0ac615d411c86f5114a05e41308053016d128e24184a28a0315c41f585de89eb00643a144ef87de1764275c7830a69089e25c84c71541065e0a082550bca03dc0cb40d1844e034213ac20d0faa087410987650f76034604080d104e9121e1688487057113962bc84318862258a270c2310ec9136623a85b681a3166405580d0896f0edc5504199843606643c244b1864a0ed444044a58dca214443a834f86460c0414a834705be0d3a02cc30500b112861ee845186020c8c22842b584fa1a2415a449d88e207040e8825f07de2b320d6c6510305037610d826701ba12bc37686f30dfa19145c0851b005206b40f242798bf60a0a01cc04304f214ca01ac03900690e7601c839c845700e4115414d807205320f4c03903d1044e01c8112834f00e40d34029807200a205bc039016d027e01c809e83cb00e40f2415d80720572073c03901cd026601c8098892b00e430243e9807212c21f1c03917d90e3e01c8aae869b00e44fe43378072197a18cc03915ed028e01c80a2857300e415c430980721a62178c0390c0d0bbe01c861c85d700e430d42b580721a5a141c0390c010856186841480eb04cc451807502ab00fc3f04075914615742a983d909a210dc22e82830aea1bac46f81550b1e15dc03a87b515ba030c3ef82150f310a0e1ec84d10aa610ec141815505671ffc157c3750e8505562c5858d119e154c099815508750ab60e8819c854f1ccc002877a852704cc481428b9356102a140c295054d080e18882a683a70be40998a42807300e424a881081db09fc09982f9086d00e641484e5007100f6328803b86020a541cb89ff0cc100e6414849d03a6080c4188471104a13ac414857503a6080c4188471104a20a415a82b3055e00f401d803905e20bac37586f30d8e19140768ab309b21464555849f069a04cc48887fa81db03b441682f105d6129c234851884071f4407688290aba0f8c4168281056a0acc157803d007600e439f837506c61fec101832305160ce457a83c5043a1b42145c32301b613c4230881c850303b4414855d0941074e414828b05de12dc40e80ed105a0c6422e84eb08da118441287fb0622074c18a85350f06075c3e883ef0f0220c427783e283a70a04188828b052614d43c181d307d20cdc33082ac85270a04188828b05260ca41848337055a19841c784a4866f0a2c00e82a100960cdc07882c707821052140c31105162e8c15382ab0502052c194831500960fa4163414b8a6a052c166434f86220f9414a83970cc20a9a18cc28b05de) (ReplayFast.packedGroup 6 0x33423e87d5007e16f4020813301be06cc09f8310819b010400680ab0b7a04cc23f843d01be15240d940ab801a1f540038785098a210410d803f093e089c3a18bc5020a0ee43b28109034901063a1800d07f2001c0208843008700643ea4041801a0fe4420883f0266030c113849f0faa15e42ae827f0332250437d88df06c627740828835070e0bca006c0070f0a003402080430b361f5405584f5108502ae41f821b107215740048b3f0af20ea437d845d08da237c3ff837306220d8c41a829505020aac0a5828f09c60b542df83dd081501fe2ae83a880871d0c4208041001a14240a0807f1086033402187d50b16106c05540cd801a0104420807f108620fc2848839041a08c411287d50eca1eec01987a280ff0bf42c4836b00b20d9c1f384ef0f060c5a036c3c70a09017e1db83c7154101063ea883f178a01042de8743000e00644e9807f001a01b43ff85090622128c021805f0b620f9c20540b7811e1e8a03fc0410e8601b43ff883f107211842af800d000e1e140e087830faa006403f891d01fe0444084831107de11d4208407f841e086428587ba808320fc5e288430faa1d0c41f883908c2157c0068509000e1e142ba86f50dda229437e8b3f108202ac020841b0b16010a036c2af107d011611882250eca27543dd4041846208943b28a6d0f75003641f8839000e1e1441e800d0f761e8c2b180b70082210c3ea82330486002429e807f117a210410c81110b1e1362020c83d0f4602dc23480070f0a12ac03687d5107a16543d180070f0a072459186f50de62294322815b0082146c3b28045040e138c5b980f7049a0fd205bc71f0fd2089411188410eca065c3ea406d907a16543d18469000e1e143ea823316461bd4452806d008308dc3a0825f043201043b2406d8a020332006c83d1072001c3c287a30ac6035c37a88a510fa1f52003c00d093e20fc0038841045e0522030c13506b1001e41f800d093e001c3dd81710e3e1fa43d18563034e01b4106822d0eca1f54030807b0202070405b81e911f902de38f883d016e1174233853706221ffa03dc2390ac607742bf86790cf619f433686fd11b607dc0f685a111fa2c8c24482d108c20ae2036c7a3000e1eec006849f00da20f4256807a83db085c584407b907e082c3d182750fa901b609781a7107e003424f806d08ce11843ff883903ae01ec4e58477033a02045b0406d8a1220fc00387bb0e3e01b20d3c83f001a001c3dd871f0fd21f5405ac1dd0afe084c11c81a7022608ac33286630e0e19bc33c85a103ee07e413082d106fe12241ff80b50611025e1f58346801b003441f405d845e2392006c00d000e1eec0f688410afe1f54109859f0e02236c02e883d04162c8c3d1405d800e1eec0f688410afe1f54109859f0e0e229437d8663001a05c402e88430552157c3d181dd047207c413080970e8501763ea8213047a0172154c29907bd09d62b181dd0e3e1fa411c80e6841711a42328443107107b6117800d029316d42dd858b0b1a2a8409f83c6801b003442084d709862a842c6822f0b6e0edc0a0c83f027f0dcc3a1400d8f4620fc00387bb001a11742bf8149027d003641f800d099220f426a84c11542001c0a087430f7615fc0a4859f06c6082c37d883504fe06845588842828320fc00684d509822a842a7814110862ac4066414984261f520a0c0070f7620fc00684c9107a092c3a1856309ca0c0403c400d8faa001c3dd82130afe003441e859f0e02236c41c883f17361e8a006c7a3107e20e40068843178a140c2c98509000e1eec38f83e700b21184036c7d5005f084c05b400d8e86140c2b18839001a15d41b189dd020a118441a8301052a27fa006c0070f7615fc37686fd0b3a25041ca8274800f1f540038843044200fc006884100da16340a0400d805e001c421803f0292002400689810dea22945f5876502b306dc0a8400d805e001c4218149001a0bd401f800910720884236812f03ae1ffc0f6876501a20aa40ac8aa083db00fc10e810906e6128c24f81a595fa1e8a006c839007e20f4234800c829315e409a83030eca087406187a3093e1d0c121810901e900be0038843007e108c38f87e9029200bc41e8465034a00341818765043a13944c08245048e1bd437688a50dfa0792006c03f001a288c5968395043a06f60688764834b0884420806d0b1a242c2db838b070e082420e8558805f00bc608884082a308744e2402f800e210c01f8171025e27943d18081048600ba0a4c12f000e210c01f8149107a304442087a3048605c44f28081005f1d9410e8bb700ba00bc0eb84a30565052600388430f46090c01f82210a9a108c2728150805f127c2668841043a2502003c0070b2a20fc01785df0ae2033641a83630e8500be1108595005e052441f800700b2157c11b87410faa03343b2821d025e0694130867d11b615d422e8461119a20e20d2c1090e8505260a48840819b1d0401680d104aa088409781bd02b21d0a017c83f000e088441e8045046e095412987410faa1e8c066883917361bd4452802f0eca0104040826101fe2e52017c83d044220fc066883908d216540178151908201b40a0c5b7178a0eda066c83d107e16542de81510606220c4208765005e1194182827f00de1562022c5950bbe08140f685e0805f1c7c3f487d50f4607a45914007907e))) (q (ReplayFast.packedGroup 6 0x12c4105406b854e1e14035806d0f1e080c235406d8f0a01643bc858f00da089405d85b90162056a05dc06b0f220eec1e183cd0b562d9c1b78b510efd01b602c87790f0a01ac03685ad093e1ddc3c8878b17361bb448b86eb0cc611a42c78733017603242158127120d03263bb84170a8e106438181830f0d02ee3bb87910f0a01ac121879501470dcc22f406d80b21de43c8831d03da0f0a035c0590ef2163c3c8822503da0ef202cc0a300d607d402c8a45041a1c6c3be87910eee01b403d879304060f440d940a38eee1e44036871b0efa01ec3c98059041a07d4522806b01461e543c78785000a04041b28009079602ba051c7910b1204fc07483650f0901ae38d877d0f221ddc036807b0f2607d402c8a45041a19f446d8b9b0f1601d40358795040604fa035c7770f2201b433e88db17361e2c33c88df0472161400189630f0a113c10540598f221ddc036823903ba158c33c866303de237c33680a300b201ac3ca81b9019225e4273812302c2195432581ce80d7028c3bb879100da19f446d805917361e2c38d877d00f61e4c11c81dd0ac619e433181f1011201ac3bb879100da19f446d805917361e2c051818880d70c140ad87910eee158c2ba846f01761dfc3c3835b06ae12c43c2405981461c6c3be87910eee01b403d8793047207742b186790cc607bc46f866d0f1e07f43ca85890bce0a6402c817900d60f9c51b815e83fb07740dc80c912f2123409181fc82f316242f3843e81c31d8c00d40a38eee08e43c881dd00da19e4331871b0efa01ec3c9856303de19f446d88df0aea23f4230846708821e3c3c5877f03721e542f38179036101ee2b1823903ba19e433181f10cfa236c33d86fd0cda15fc109811303f2167c2d080e100f60dfc16880a281cf15fc11c81dd0ac600bc44a84ad01cd082e0d2877e80db1e443bb81b104721ccc1b989c700da1d52101c79103db0dcc39941df800a00220e9c79108d21194227878a83671e3c2358b7714d506c61538784827f0f2c09f41a788be2272038c32507ca1ae403886f0834b1e441ba873283330ed45b341898526030a0bcc0cf08fa0a141e683bb13222d9a0afc35b0f0d047e138833c8107020c17f40ef87860c7a074c5890f1e179c49d811f0b690356188844f04f62e7a041c1330106021c1744083810e049c3c880830ab6247c585827103be0c040af87868107020c0438127123e1e2c3c8855f01aa0cfc138815281ab1e442af80ef0f0e23b40ef40838166151404380e901aa057c3c38323052a0ccc465808301f60fdc1e2415f810603be3c8835b078903560598545010e03a406a8323079e03bc5b3415b897e303a0a5c3bb132d051e2d88146829302341364141828207e41bf838303110506338866d0a961bec1bd85a281e703cc1c9413f88be16da09aca8b0ee504163418260812f0c8c2b880968203001419789cf00ea0022065c0cb0231013e2ed85df0e8206fc02740f9838e070c14140f78622105204dc2430135037e188852c819b057c3a140b584fe10da057c4c50b7102ae1928632813b12cc2d2409984720774455405f938215d2022c133050a09fc21c403790f201144218753006e02141b183390646214201bc7e50f6621e40228843013200dc3e5809d10f6084c3a9884306e60f1402f8774813b02743a9403790f20114421875316561e5401b887b013b0dcc1e1403790f20114421875306e600dc1e28774813301144eb406d810e0f14464405f8afe08e43a988430ff21cbc08489c701ea19ec3728363016a01ec37e8851096616841918867072a220201bc7b30ea621e44c3804510860dcc01b867d11b615d4372836309e2219c5cd8461094900de3d9875310f20dcc10c8109130e01144218267006e02bc0e481c700be1c0446d85750dca0d8c25284f108c2219a02fc72f05e21fe458a8b0901322d5c56440458c6a1d4a021c3c30b65010610e821b04261d943c283030f7500a62418202801b15d437a88a501ba2be2003c041000e00a424f800d107a1e14257884100ea16d40f085b3107e1d0c5e2805f13ba107c4de4029907e010441e87d5000e08cc021855f08ca1e143f48045041a01b4420891d0e860424014406d808a08340068075046208943b287430082001c11987d5107a010c3dd8a5b108620fc2328bc502120d8c13388350cfe0fac2b8864514ba176a022c7a3107e010441e87d5000e08cc021855f08ca1e1438f87e900da210410d80450ae901b641f800d00ea16dc2da84bf027e017a021c007001a01040a0804300da210441e8785056e1eec0c28707114a1f5411981790f4501f608b804a80db02cc03a847514d5010e006804304fe074a021c7650282003413f883f0082001c3c282e50266030c21c874305ba010c421855d00da01d425f87d50466106c10c81090b6e099c11286790f76237c2c2823d0b82138c1cc87a3171220d2036c2e504fe1374247839900f1010e0068133018609fc172843905ba1d0c0038043060a04cc061827f00ea12fc2ac832d154101160f48029123901063d180070082210c3ea84f50082210c02288350ae200342628075013a16d4118807d00da04cc23f845b03620f5427f8a2704ae03e405d406d8ae20edc1f5806c808b1d0c3ea80411086003400383071082131403a85b517161eec04786630cf20112020c0ab001a) (q (ReplayFast.packedGroup 6 0x162097c22100b104760ea80588133075c02c4071825e016202fc22d00b100ce2b88478802f1f7c3d6874d000a20f4438805f10e6067c3b78017006601c443a824302a219e41ba836311be202442584a104b1017e3ef80330b1e1d3400b8871000a20f402f83c3035a04e202fc05f0e9a00cc1128005107a005c2398305023a026419383f1084e021426d831c8133066409983fd066a079a02fc03310e208943a68005107a163c1b983bc802f1d3402f88710546005c439855f033e1dbc3ef8109043a0414002883d10e600cc3d6824310ea01c608e802a80bf067c3b7805f02121f7a02fc7df026621c400b88730abe00cc0cf876f000a087441e808516561eb4015887515fa090c24f810508ba119c21e82851011005e00b887500661f7c438822506e6076200bc5bd0066163c2cd819f0ede21c43ef8005021220f411287ad0486005c23981a500e2086402c816f15120a8c20c805f0dda245c0f640718066163c43887df044a16f4002883d033e1dbc08487ad0486005c23981a50786157c0e28a9306c612c4038884a802f00cc43882250b1e157c0cf876f004e005c2da842700b212fc10c81c4806700cc0de874c806721c43ef819f0ede1f14108818d03a621d42ae823d0e9a001408489c7107a19e43d680990066212c43084f1027d074e0ec887310e21fcc394874d0f5a074c01541d98b12117c1de883d000a1d320c6c8710fbe078c3a687ad000a20f40ec83c3031907663ef87c5033e21c43f9872910e608d40e9c171006907161518104833f1d343ef819f037b0dcc438419f8e9a001441e8087078a2534425874d06c621c20c6c94d027105960b28058829f16045604147837a0162069c3c30646034a062c29506020b141cc813709c6282a02ec1c908d22472027c735033e1d343a7809f0ea6017402c80c5041a1ce41128737028e08e40274147839215c43a28735029e0d5c33e874311b62e6c36f84f10e9103ae1f382c6809f067c3a6805d00b2031439c81c90e9e083404f89d304be19f446d804f0e860f0c05681ad0e8a15842ba84690dbe13cc3a4404f833e1d3402e80590176031439c81c90e9e083412f867d11b6027c4e9875306ae1d141f585db009e16cc20d80ad028d013e04f875307d602ec06289d30b62123c02740c58176027c4e987530b6a16dc1de841b0e86123c3a780c50bb60fac0c640c58e9e15c40c6405d8176027c4e9875300ba08bc26184908177117c05d404f8e72003c3a9840f0816019416b82c7009e15441c980eb018a04620cfc05301771d4c04fc00f0e71014e029809f0786106c3a180bb12fa1d14188819e813f162423585b70e9e027c235892c80a71d3c0e28509049e24ec0298738838b0f0c3a1841b01761d14241819f86aa1cf206cc3eb01c21402029c74d01b20d9425d84cb058e16c400780530ea5027e25d84cb058e16c404f80d98976132c1638743064a16c4319409f8e72003c3a9836500a70f9c1b4817b0e7900d60ee8239042615fc03d8261029e014c04f803503ee03640cf8336806b158c338866d0cce1bec01a41b38426039a0c7c1d900b1061e16f839882c72aec12a8b9482a70214017cb2b00b100a62358a9e801f07143a6800f007e058c0178271005100be01f800f02c607143a6802f036624bc25d83c306de1cf45a8874908c20f44398810d0846054c09380850e6a079c121820d020905d612d8058805f1d44017874900aa05d2014c38d005105d60e2874d005e1d240b1803f0af2003c211847f026613ec0ba849f098e22541638467064a061c39e4175886e10f448d8085050a233c4a386df04ee27fa017c03f038a003c0b1871708c205d425980590e6a00bc0c74175807e003c230857902c6108c0ba889480531b7c13d8887005107160e9800f038a1cd20e9c1d30e6907b61e181a5178e127c26182c7085209c40a541d3807e003c23289810dd6237c331854309d2108c121808303e217141a18744838b00fc2118243086106e6117805883670c7c0b141b1899201620d2c3c30b7106661828589088d01860308058831300143a4417f8e8a001441a4131826201620bdc31108e2102a0bcc6ed0dfa1bd445286eb11be086c2b182430af20b2c12c89991432098454184b506f20d32069c31101a60bb20b0c3c315e215c41f5845f1196057e14f840a82b70c4416f8280827f0c8c0e2412387b2010a083c5fb0d5904060bf817b12e1035e03a83cb105501f608a807c8193040408380d70b5e032206bc10100ea035a083c10100ea035c5a887d281af035c2d941018b62021425f84d10c5a294a064c0750192010a074c7cf06ea1ce206bc5af063d03261b787ce8107119446f866309d2158c2188543149e07c44aa85c480b301643bd406d862212c457f847d130501ae06b84a708d21bb444a891716090166153878500d60164041877880d71e440f681b1034a1dfc074871b0eee1e44036878b00d61e4c3be8755032e1e3c2b18311069e11842ba86f5114a04043ca82430191040623883eb017613f40cc840a81d31e1c3c883630e650326035879302a21cca036c20b054e1e1402c877900da020c3aa406d854e1e14399879100da2bfc08340bb88e20d22036c285040601b41e08b67131e01b410183c116ce01ac3c987910eee158c3be871b09721e3c0f481d30ae901b610182a70f0a) (ReplayFast.packedGroup 6 0x11c06782c7083611ac00381df009e034c3e78033006e0dd40aa40d388d60c3401c82df0a5a14dc194830d05160852067c46b0072162c2da82fd08d600e418a84490a5e06bc0c5822502d102961808296808f00e423580cf098a09fc13583c70786106c023889e807300e423580cf03fe106a01cc03308d600e41888161078603dc176840b01a602920b0c033006e11ac003815506da013a01cc161058e132c235841b0b7608c418684cb0066106c2358215081603c43c1803902310586019803708d60afc25d8123000e077c0b087ce82ef1f6c0ef8838808f11ac02340eb89f206aa023c31105be1152019c033008e0f1c127404781d6011c16340eb80660edc127403381d61624235898907ce0edc17b817b081620fc405852506aa00ca075c4cb008e05dc075847b02f505de265804701d6162423582f713ba013a029c1990f9d011e23585890976011c0038053000a0db43f0416186d21f82019c32f08d61624019817f0fad057641f835b1069000e3cc87a300061eb2043c087004504b637686fd16122c5448b84b3013a04b42cf83ad025614fc15a8428828b0c8c5ad413594ae0f1c1db8a9d039616d2083c67d0e0203665188b9103ca09040ae40d5878a008a047c109004502261e38226808b1d4442784350f9100a610b8898804f120c0bb40238eb600a43b5808f0eea01143b881450dda1bf459f87730112008c23086f30c8a193c3b7846b01aa1bac46f855f03fa1d9401385c30aee16141de82250eb1009e011808f0eea022401380ff0eb600a43b580450ee2051437686fd167e1dcc23086f30c8a193c3b7846b03fa11d41ee840e804f1d6c0a286f5114a009c13280d5811e1dd406a875a804f07f43ad80290ed6023c3ba80450ee2051437686fd167e1dcc0448475122e008c230855f02020724082876f047a11ac013875881ab090c3ab408981121cc2047c77112fe035402280290ed6008c3ad81fd0eca051437586ed0cc61bf404e87730b12145409a8767044a1d643ab808f0e61027610d809c81ab0e5406a80d902c201143b880290ed6008c20c846103fa1d7438c81450dda245c215842904a204a41678107075d0586022877100521dac011841908c21d6c0fe875d06de051437689170dfa10ac214812b059e09f415a86890d5a0ec410d8b1481b30114014876b095603643b7414591721dc206ac1fd0eca0e5432680d4826b025c0b0827681b30114014876b093e12cc127877281ab1dc43b3835f06b60df41588377072a01143b880290ed6008c20c84610eb607f43ae871901aa1dbc25588b9039a0374376812b0766245c3568bcd0851035602280230ee200a43b584610abe1d6c23880d50ee6086c12440d5925a12ec31740458eae01143b980290ed607f43b280230ee211843ad875d0e3206cc0a9875881370b3c184406d928215e42e0825906f2121a014c06d0052008c3ad87710eba1c640f187590eae035423281b3013503563ab81e30eb21dc43ae8719006a026e09a81d880531cc4014808986e61dc2036c1fd010a1d92014c75b00521dcc10d8771004607f43ae8719117203743b7809b0dda1bf40fe87650eea03542388089012e09dc18880d900d903762af8465001b072400640d583fa1d942aa85770b2616442d088cf072a269a04dc6ed0dfa1d6c0148773043607f43b28b4514321dbc1ca864d01131dc40fe87650ece03541af875e805307f403a847500521dbc04487750eae008c3ad87710486266c45c876701061baa044c771004601d40fe8765008e069c25f8b3309621d7c13b809706be1d9a023c45f0085008e0118088808b2a2c0fe87650057021410140238eb601140fe8765010a1dc445c875d0e621d5c015820d03c2011c3b9802301361dd2023c20d0ee222e437a88a50dd6198c0fe8765044a1d6411c808f0ece2a8c119402b845e1cc417e81fd0eca02143b888b90dda1bf40f3814502660e04193876b008e1dcc0158b3f0ee9011e0fe8765008e0ce2022c77111721bb448b81fd0eca1d6c3b78089046a1d6406e8773044a163c04281e7024e011409983270ed608bc2d440dd83921dc445c86f5114a07f43ae871915f2011406e42358ee222e437a88a510fa1d5a044c75b0ee222e4375866303fa1d9439887570ac6054c3ac823903ba023c0f8876701120c8c19983750ebd08ce23a894c808b07f43b2877108ba11a4237876b008a1d7a117c7710602266c3b341fd8eb6001439841d38132128a0e8c751000a21020ccc73d000a1ffa063c1fd03a6031c05381d1033106263cc87a3000a1cd20b1c83903121f6a02cc16300b1035e06b8058845b0c0c02c40d181a201620d1c1a300b108a62818058844f2f1c02c417187b6016200cc171003108860b8823284170fcc02c402382e2008a028c17100a100960128058805705c4015408b81160162101cbd900b1005600a805883fb0aec02c40bf817e01620fbc40100b107d65e580588337066c02c41ed912201620f1c88300b107664e5805883af2db402c40b182e202c20dac1710369075614d805883a3074402c41d3944a01620e2c90900b100b601680588317062c02c416782ce01620dec17109b906960b884de82d705c40b5416982e205a20cfc4d500b106560ca8058833b067402c4199911a01620c6c4bd00b105be2678058827f134c02c41398452)))) (q (q (ReplayFast.packedGroup 6 0xdc0108019003d011e1118022803f09fc182855900de078a00cc003006e0024005801f000e008400c827f060a1564172820b044a01cc5a082090b9e0b240da84bf01d9008600f800b0012000c01b87bb0042005c02388410416012441a80570cf2198c05b874280af083c0018037000e117c4098742809309fc1828b4e808f20fc01080170f76002400f87e90e3e010402386fb0e02198c46d81130f45011e2bf859f030a127c0304021800e007c004827f000600dc14c818702ba11c200fc00905f2011c13f801f0262290a00fc003006e008400f4047907e0dbc3ff400b8012000c01b80750b22164c0038aa10b96002c209809504d6131c05a839f05a6050c298400b800600dc2ca8007001201d442085910b262a843dd847100161ffc1ae849f033e277c1108707114a01243d1400b907e000c01b8595000e11c400b800900ea21043dd87e90e3e11bc0074009907e0024005801f800600dc00cc0190e85002e005874280131d0c41f8009003d008622f8006803f2104005c003006e028c003400990721fa438f8009002e11a400587bb001f084c07387a28017166c0038413002e000c01b8595025e002c102801f16e6003c0ea401f802e1fa438f8200801f0f24068400b825e000c01b87e90e3e1d0412987a3032e008c040811700b100260038003006e0dcc2384003801e000c01f800b001220e42ae821b167e0ea422686fb08da237c3ff804706020a5419583470f460f7431c400f8006166c01f85bd000e17bc28483fb018e051a005c0030b3616f400385ef0a12010421287e90e3e002c3d1803f0af215742ba86ed0dfa168437588df048605e4036400b8006166c01f85bd000e17bc23f84fb02660fec00787a30486002c23387ff0622042c550801f093e10f448d8b7d0622011c1f289ef068e0244150878302ae019c298401f8006010400785790b3e03d437d80ff0212237c011811b07721032005c59b007e16f42f7827f06e2148c4ee8187008d000e42080510066005c0db800f004220e43d180030cf219f433188df11b600fc2ae8575015a11744ee804704fe0312001c84100061eec11280211072014406b8a6f063a1344163800f036e00cc005822104ca007c04740219082003c0db80510066002c110803f002e15743f4871f08d212ac45e85750dd61bb43798663122e191428d864f09da1e8c1f1838f0c9600bc010813c805f07bc29d8541061d002e01f884100a200cc00b802f00061eec2ae871f0106008c04481b700e2003c3d180bf0336042441c8aa1117a11a45cd837700ae144428b86eb0dda198c46f89170b82053c2a1853f03de10ac214812100160c640c0408980061eec420813900a2163c044408380061eec42080510796034200fc0030f76210401f801f03262dca028c00f06e600fa017c841007e020c0288009005e02ec110402f81060144004803f06e6020c028800900061eec0178841038201c40fa81390b1e00fc044841b15420d8c091883480a321040e080030f7616f400380510a12072423980be80a304cc11281e7000e163c00b8975098a18341fc847f015e13ec040845b087a1ba41ea81fb08b20e2c1468bd705b6014415281c48107210401f8083016220e40048469002e02ee1b980328163210400187bb017604fc26884bf1542089405840bb9082000c3dd803f063a2f1406b4083807e2f1401f88410066005c00187bb0b1e16f4112804f017620e43d1824301ae0c7453789e30b8e134455085210db62774023848107ca020c20440d78266001c20d83c70b56107c144894a817f04cc05f822d0336106a05dc2250b1e15742ba86f30c8a148424f84ab0b7201c420d83cb0335000e001820f042200e60b88022800700fc0018373001d000e42080030176001a001c841006600fc0038975047a16142ae871f007220e42348431020a15d408786eb0dea198c33688df114a29fc0a6864b039e000a01cc00712ea08f401c8715114a29b412f80230392035a01cc033000e25d411e858514f607dc17c827f0392000c12f86790cc6068419083010071051e00385bd0b3617bc28487bb0fd21c7c01a87a2818f005c0038471006e157401988410af2031c24f85230a5606c411488390012051c38088db0aea2774023846107ca10220a3c59f0b3a08741ca8146818f005c0038471006e003c0978017000e11c401b855d018e15d44ee804708ba0c4404c80710a6206740ca8167084201840f5815a818f005c0638023006621040038471006e1bd44528158818f04bc06883b90792031c16340cb88e200da018c4b1050a11f44c882c70062155c065416987d600da0b0c32903760b32069c2d90c8621ca067c21d0045025e3e7837313ba058406783b5058e1b7c19180d3006e15c404b859104ee0a442ac40d386e62774069880d02c20e541e280230f3a08741218a19116605420b0c6df0c9a2772091c3e5165d034e1b989dd068a1b7a067c3730dbe2774191844a81970f044d440ab87820b1a046c57506c611a4423407983a21f8a031c50902aa2dfa023c36d00f100e641a808d0f4500ce027846b006600dc0aa803906da001a01cc039076e02aa01cc46b08ae011c1e18123008616ec1868039019e018c20589b501e2032a067c45708d6011c1e18215024500e62358457008e048c186803905fa14da023c033006e) (q (ReplayFast.packedGroup 6 0xb1c330816f05cd01960b480df064613f40a082c7011e0ed4079840f00ca017a0a0c0890146018a07cc0f9031e0b1a09fc0a3016e101407c413d809e1d4206bc9170dfa08fa053c0cb0622006c20a80b7003e035c00582c70146068a028c02300a2029c0254139837e02bc025412f822e102a080c29500ad03662c68b0680f71f6c43181630e9201ec1b1864d108d01ee08083b507820b1c1e18865072a01ec06c8749025e04e4085832f0fde1c940338363108e0c8c0b484510ab2037424b8ac500c504e606c874902020f0c432807b072a086409c412f8e920864097813994321c1c4528b7102a104be3a4808306c6211a080c3730e910366431874902c60dcc03c407b80e201ec0118b4303cd01ee431812f0b361c9409c87c1020204e43e0812f10c61fbc39287a90afe087401a807b01b2119411587068273054c0b14137864e122c2d040a7810202bc0534051810202c4028412f82c6021443281b90405029e2a280a7040d04860a98120825b002c216412382d20312090c4a90f91040643287ef03661ea2052c0a3058d01f604b80be808b01143e482390fc501460b28204805f01440174073841a00aa028c05101de018201fc08701aa2532017c02f007e019c3a8402f807e157405285750dda245c37a88a510ca018403e820d0f62090c0398265005e005c0e4802a805f0a74080802e80f3021c03c4101841a00fc080802a80fb00fc2ae8be1020a01ce039808700f9029601f886500c211a4230846d005e005a03ec751022201e606a88c8805f2034017803e80e704243a8402f805e01b61b98750805f0d3c0608750801700cc284849f0016001c03c81170e5a1fdc03681d710ca00bc3f1806101aa027c0848073069e0302039c2190aba11840e68105123a04a40958245048e071c13c402f80660b8403c81171552123c284806d10ca002c0eb8007093e01f406a8033101a11b43fb872d0aba1f8c2ba86eb0dea1bb433188df114a245c05281370f620864121802f04be098413181c300e60bba052c55d0066203423685750dda245c0528419085209c41af838d109d029617e8353014a0e0208bc00b000e045c033809e822f045c06a80070016127c1ca85790b3a1c0446d89810062048423087db043a027c0848afd0f5104861a781210fae0d8c04f4121869e127c04f811b843a04241b18afd0f49045e003800b093e0e542bc859d0e02236c4c0807905c201641b48357022e1f3c16384b900c1045e0b9806102ee294c3eb8461072d01e6003800b076a014e08b805880070014001400780f2014c003410f843603860f98574800f001c18880cb0a6a0c440658107016e038405d40538906001a009c12d0ae9001e0058007065e034a003c2e1002612e416380cb076a001a009c01300a6002c009806706d21d0a03ec80d06d22102031c1690106031a009c3b505c2004c0c682c6802700cc17081a5091e124c009807d00c609dc02b87d680fb191c005401380660b840d2848f0926002c0658013101a043c13b805706be213a02bc1690106232a009c48f0926002c24f80570e02236c031855f002615d2031c0cb021d002e170806302362d8c249848f02aa002c405807d018e05a4314407d8016202c0aa80830c51002e03182e102362d8c247815500160c44090807d01750486057810680fb02dc083400b8f8e0484188849f072a00cc43b811b149a218c54887e1043615fc2d18707114a1bec331815505c22d8c247849300c61cac241810f0f5e14d420c856b03ba08e400581c1035201f40f8813b04ba1d3c0898149071d048624f8395006621dc08d8a4d10c62a443f0821b0afe168c38086c302aa0b845b1848f09261214031872b0fea202c08787af08c61064352856b03ba08e42148129025601f4139849482370ed408ac113107d034e4ee860280f3123c29182e100660b1c1c28389076a034c0038113022e01e408a811986da1ce208ac525091e148c170849f072a08742d28707114a28a408a808301fe28cc062411786da027a08ac01b070a0b1a089c74f000a1f82087c2fd0122031c05f840501fa13aa085c08f01120b1a07dc29f029503ce07d80f281bf020c0b488d480d30b7c06f402d876a18b200ec01d062600b403441078f062c5a07cc18d034502ce18880f70906102c078801f0f06279c330405f81660462011c05f004503b608a802281cf045c01140d78792008a069c3b9004500b6016802281a30f4401140cf8462008a053c0a7004502a60548022806f179401b40c78bb600da062c5df006d02fe2ee80368177178401b40b787de00da05ac31b006d02c61298036815f095401b40a389ee00da04bc299006d02562f3803681230c1401b408f8b2600da044c591006d020e2b880368103165401b407d8afa0502039c5690579002e0ee800a80df09a415a4001807e0002013c1db004d009604c802480db1094069406786ea025a030c1df0005016600187d4809301243f14057872a0f1406785a4809300cc00b404180fa008a010c5fb01f1007e1f380368033229411d400f88be00da005c23903dd00263a08036800720fc5e2800f107e002c2af8009000600dc3f4871f000e11c422f80171082119402080dd0aea08b446d8023020e1e8a007c003006e001c238845f108220fc3dd800b002e119438f87e9001d002e00580090006) (ReplayFast.packedGroup 6 0x5540004007811e0032002c0350fc1000600f8001000e1afc0284001800e014403d800500020864086801106e61cd42b1805c8023001c028807b000a000400b801106ca016400e8097010a010a00ec365053a011c0364011802e120c14e8219021a274c04a836500b20074230855f0022247424f81c101b216cc29783cd0149007604a89d30906024404b801d018e009c04280fd009600f4083816101f60fd2008c219021a1064230855f1202073448e81050dd61bd4376812b02fa070c0e380210d8e190448b83950746004421485b304fa09c426584bb0d0e00a4175807701c602e2010c55f08c2106410c810d120204140e686eb0dea1bb4094812b02fa1b1c3208917017a004413780e3004100160028023000e00b45e2400580461f843a7800500b200b6068831e80470004003807b0066008c00b804100da00b401d829d03120cbc02280478abe118410d84b30a1a24045cc810f02561bb42be857b074201bc06b4045810e025c021c03d110d00ee1b7879c805b12cc2b1836500b2021c1b7802d110e0c8c4a6833b072a00ec230810e807b0c8c0c3803d067500b61b9873c804701ec0198001000e01040368469095614245e28023043600b408887348047086c2b1812500e6049c0888022808300cc003803586e61ce2019c001000e01ec3f088770f5e12cc10d81130e9e01640888087006a1f1c0408047064e02a447b8033040e020c0578092806b08e42bf80f4806702040548559040e0824058849b02d500ae02887e0805326941634001800206e4003802900562f12014c02900560462014c02900b200040dc802a80531f841b280068003007c003802906e60002014c751003e001c01480330e9e1c5c39d81530e6a00d439b4033978a1d3a014c01f000e01ec3a787170e7611a45e280710046065c39a4023865e1c5c39d80cd0e6e06cc39a401f8e721f841b98006803b024403e401380f611a400b400f8106048a006c08916c5001e03d8029003a017c00389d3001e00cc1e18043077a005c24f820d001a02ac027810906c60174009855f035a1e92009c1c908d2158c5cd805d0de603fc3228657082900364e9800f019e0ef2003c0070f6200a402f800d00f6007400f821d0212008c01680cb00ca283c00f800d003a01ec014805f043a04240038023005a0cbc033829d00d211843cd8012805b12cc00b80730392238c5c040238046005c065804d00cd008e10e806706ea01ac2af8101141d007e006805f003a0cbc01480d5003e021c4a68023002e019c065808701aa03dc01680a7067e26d44a380410146154403180eb017d008e03d846900b61bb4507808c803f008c00e40078052017c006807b003a158c00f8007008a0864084807301960194060407380ba005a022c007003a007c02f807b01aa021c4a68045002e032c039880d005a120c188833f014602cc296407380be0dd40064045810e12ac2348b9b0dd61bb43318917008a011c0f38127023e10ba003c029001a007c02f8563003a008c0848067024201cc0658311000e074a039c07b002e01cc2348104803f017c2b18029001a01ec00e832f003e12cc10d809b0212017400b8067053a01a42308b2300261bb448b826e80d30c44065809700d2041c09680b70815026e03c801c80b7086c25986fd0b3e15f404e8b15122e09bc04d823e803f158c033829d0046087403580170132032c078801f027e016a035c06b04d20e72006c00d0e69029e06a80870671003638b873b0ea201ec02f801d065e00a42b180a7001a005c06580c500ca1b7c14e801308c2025c034812d063d004e10d8012818b0cbc39d87170ac6003400b80cb01aa021c4a686df062203dc01680ed0146041a006c4690019029e014805f0ea21c5c39d807b003a01e40cb80350321018e08b80b280bf00a4028c0010e9d013600f818d03a5008e011808704050076014805900f600740748369033201340b48005027a086c259873500a2005c065831101e2006c20581c101fe0e5445a40518ac6086c06f833100d501360288028803b00a403d805100b2001409e81190e2e1cec0b480830e6a158c00e8017006a032c39b808100be018c062804d09c6025c11b8461083215d437586ed0d8e1bf4222813b014e0874082810307d1029e07380a701a5007600287350e2e1cec09e8469032e06cc069801d0e6d0466074805881e30c4409784a280a305fc02c835701d1007602880e7023a0072074c0050e9d037e23484a701c100a639c802900f61e6407880df001e032c3f18135002d037e06f8119078603a409c816900ae057c57841398fc203e439c40e981d21f8208cc0f101be1e6439c802900f61f8c09a81190fbd04d610f87e10ac61f341ba839c81e3037c06a87e10e72021c4a680f8806f0db402c400982d2020c04082fb062614642718009006d017e0b480830102018c09c80c4805300a43f1800f00bd00a607880df00f61ce401487df0196046603287e101f30d8c3eb40f380e2022a014c7e108d200a42ba80ad0ac2019c08087d68053129c03886ed0dfa00a4045c08b0f6903c603880df010e008c0f340df80b204643f040ab93a6003c0dc83bc803f0c4400f84fd07c2102a00fc01f0156016a016c02d058e19841e0833e800f001c0eb801f0815017e0dc813480b703dc18880f100be007c02d80f90146))) (q (ReplayFast.packedGroup 5 0x3406e874c80271afc1b9801d02d900163f08739006e001439c80150046001c13b87cf00ae0d843eb400d80e20034019803f010a2b3c0094015800e15940aa809f0052005400c802f0212086400b846503922472017c09f02aa00dc00a801900521f7c01787e302aa0044042803b03cd00be003815508ca15942bc84af043e225200cc09f00320554001802d8046019a00cc1550052027c01b87df000e055423289810dd6237c3cc801901e500560aa809f006e005403c402982aa014c0aa8029013e00040334029813e00561b98154801f05a400780bb0aa614a42938014804f001c13b86df00ae007e03380d30e85007604280408033297c003c01d0032009c003805901a6007c5144027800e014a00fc09102d20a544cf401980320076003811480332f14003c019000e024401a8029002200b4013801d115e007a00cc155000e00640278067007a00cc017801d058d006644386bf0646036c0204013803e0b1c00c8012800300c40004041828a000201fc175000100f61d5800080770324000403580ea0002019c4b1000100be2298000805b030c000402984fe0002013c3fd000100960128000804713c4000402180aa000200fc8cf0001007625f80008033067c0004015886e0002009c43b000100460998000801b0a140004007800e027c006809f00290036000827f05f204cc009843906960a5c1438010800f00340aa8019000209fc17c8133002610e41a58297050e001c0c1401982aa00560008131012209fc17c81ed002a0b1c04788ae80270004048827f05f204cc061843905860a1c04b80b5037900460858182801b00042278066800300040aa801d0002003403087e10002014c006c00102aa0034008800100f6129c23485c914450046000802f01de1f8a006c021000205542ae800d002e026404f80130622120c00880f902a601e43cb821d00320542008c0010af201ec1a7846113021bb437e801100f2087409b4011800201ec1a7846113021bac20c8341001a0cbc3cc807100f2022c2ae8579042e092c0ee80108027000404f806702a9004633688df118a03940fc85c301420b02006c001001a00441ba809e8023007c00080230022142400680130aba01ec255809f004e00a41b187d7007e087c035402984362cb2013c001013e00dc0064023800200bc3f1801f004603bc02c4023801a007c1b6813c8023005c008800102aa019c0118001002201ec259801f004e0164016834f0052055408d80f8805b008c000815500f61184014821f00fd00a600f802700f20162013c00102aa0db40084023803e0086000802f0091007e006801d86e6004604f8000801b) (q (ReplayFast.packedGroup 2 0x1e003800d000a00040018bc5009e008409e801500b228a40b4801f0abe11940e484af015a247407088950de603fc1ca857f0c8a10340048736801b001c002800100062f1409e8039002a007c38b873b001a1d3405681e9031100360658311004900060038005002a0cbc009802d0e761c5c09e80270002) (ReplayFast.packedGroup 1 0x56001400a800100b2000c5e28a29003e05a4003874d01960c4400d840b0016128c3b18011001d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460461 : (runProg 6 (evenMask 217) (s2460461,get4 s2460461 0) p2460461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h64 h73 h84 h90 h92 h122
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1431 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1434 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u90 (R u73 Z1271 73) 90) 121)
  have good : Claims4 f s2460461 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z4106,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,Z1487,Z2450,Z3325⟩,⟨(R u90 (R u73 Z472 73) 90),Z1749,(R u84 Z2689 84),Z3618⟩,⟨Z759,Z2028,Z2843,Z3876⟩,⟨Z1092,(R u37 Z2291 37),(R u57 Z3116 57),Z4006⟩⟩,⟨⟨⟨Z258,Z4122,Z258,Z258⟩,(R u90 Z1531 90),(R u121 Z2525 121),Z3386⟩,⟨Z609,Z1848,Z2755,Z3691⟩,⟨(R u1 Z814 1),(R Z2086 u9 9),(R Z2885 u64 64),Z3923⟩,⟨(R u7 Z1135 7),Z2343,(R (R Z3181 u58 58) u64 64),(R Z4040 u91 91)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4138,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1559,Z2601,Z3458⟩,⟨Z678,(R u101 Z1895 101),Z2786,Z3776⟩,⟨(R (R (R Z969 u67 67) u81 81) u91 91),Z2170,(R u57 Z2924 57),(R Z3950 u76 76)⟩,⟨Z1182,Z2366,(R Z3233 u64 64),Z4059⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4154,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1629 u28 28) u64 64),Z2649,Z3551⟩,⟨(R u7 Z716 7),(R u101 Z1939 101),Z2805,Z3830⟩,⟨(R Z1046 u5 5),(R u44 Z2232 44),(R u57 Z3002 57),Z3969⟩,⟨(R u92 (R u90 Z1325 90) 92),Z2392,Z3261,(R (R Z4076 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4110,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1498 u89 89),Z2469,Z3331⟩,⟨Z493,(R (R Z1760 u66 66) u97 97),(R u37 Z2710 37),Z3635⟩,⟨Z770,Z2034,Z2859,Z3880⟩,⟨Z1102,(R u101 Z2310 101),(R u121 Z3132 121),Z4010⟩⟩,⟨⟨⟨Z267,(R Z4126 u124 124),Z267,Z267⟩,Z1535,(R Z2562 u58 58),Z3397⟩,⟨(R u73 Z631 73),Z1867,Z2765,Z3710⟩,⟨Z871,(R u121 Z2102 121),Z2892,Z3931⟩,⟨(R u7 Z1145 7),Z2347,Z3194,(R Z4044 u91 91)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4142,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1565,Z2621,Z3500⟩,⟨Z688,Z1905,Z2792,Z3786⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z2218 u108 108),(R u57 Z2928 57),(R Z3954 u76 76)⟩,⟨Z1197,Z2370,Z3237,Z4063⟩⟩,⟨⟨⟨Z386,Z4158,Z386,Z386⟩,(R u37 (R u1 Z1666 1) 37),Z2658,Z3577⟩,⟨(R u7 Z723 7),Z1958,Z2811,Z3854⟩,⟨(R (R Z1070 u69 69) u81 81),(R u44 Z2237 44),(R u57 Z3012 57),Z3973⟩,⟨Z1355,Z2412,Z3293,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4114,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1503,Z2485,Z3351⟩,⟨(R u73 Z532 73),Z1765,(R u101 Z2732 101),Z3651⟩,⟨Z777,Z2054,Z2869,Z3884⟩,⟨Z1111,(R u101 Z2317 101),(R u121 Z3142 121),(R Z4014 u124 124)⟩⟩,⟨⟨⟨Z293,Z4130,Z293,Z293⟩,(R u90 Z1545 90),Z2573,Z3434⟩,⟨(R u73 Z644 73),(R u37 Z1875 37),Z2770,Z3752⟩,⟨(R u84 Z903 84),(R u44 Z2128 44),Z2908,(R Z3939 u76 76)⟩,⟨(R u71 Z1163 71),Z2354,Z3204,(R Z4048 u91 91)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4146,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1579,Z2641,Z3506⟩,⟨Z701,(R u37 Z1913 37),Z2796,Z3816⟩,⟨(R u92 (R u84 Z1011 84) 92),Z2222,(R u121 Z2937 121),(R Z3958 u76 76)⟩,⟨Z1212,Z2374,Z3247,(R Z4068 u96 96)⟩⟩,⟨⟨⟨(R u73 (R u65 Z424 65) 73),(R Z4162 u124 124),(R u73 (R u65 Z424 65) 73),(R u73 (R u65 Z424 65) 73)⟩,Z1712,Z2674,Z3593⟩,⟨(R u71 Z740 71),(R u37 (R u7 Z1974 7) 37),Z2824,Z3861⟩,⟨Z1076,(R u44 Z2241 44),(R u121 Z3037 121),(R Z3977 u124 124)⟩,⟨(R Z1364 u28 28),Z2420,(R (R Z3313 u96 96) u124 124),Z4093⟩⟩⟩,⟨⟨⟨⟨Z159,Z4118,Z159,Z159⟩,Z1514,(R u57 Z2490 57),Z3380⟩,⟨(R u44 Z555 44),(R (R Z1814 u67 67) u97 97),(R u101 Z2742 101),Z3666⟩,⟨(R (R Z805 u76 76) u96 96),Z2059,(R Z2880 u64 64),Z3897⟩,⟨Z1126,Z2333,(R u121 Z3150 121),(R (R Z4035 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4134,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1554,(R Z2591 u122 122),Z3449⟩,⟨Z673,(R u37 (R Z1888 u5 5) 37),Z2780,Z3756⟩,⟨Z932,(R (R Z2166 u108 108) u122 122),(R u57 Z2919 57),(R (R Z3945 u76 76) u96 96)⟩,⟨(R u71 Z1171 71),Z2359,(R Z3209 u122 122),Z4055⟩⟩,⟨⟨⟨Z360,(R Z4150 u124 124),Z360,Z360⟩,(R (R Z1604 u91 91) u96 96),Z2645,Z3525⟩,⟨(R u7 Z707 7),(R u101 Z1935 101),Z2801,Z3825⟩,⟨Z1023,(R u44 Z2227 44),(R (R u121 (R Z2945 u89 89) 121) u122 122),Z3964⟩,⟨Z1224,Z2380,Z3257,(R Z4072 u96 96)⟩⟩,⟨⟨⟨Z451,(R Z4166 u124 124),Z451,Z451⟩,Z1729,(R u84 Z2680 84),Z3614⟩,⟨(R u71 Z748 71),(R u101 (R u71 Z2000 71) 101),Z2836,Z3868⟩,⟨Z1083,(R u37 Z2278 37),(R u57 Z3106 57),Z4001⟩,⟨Z1470,Z2434,Z3319,Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4107,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1494 u89 89),(R Z2459 u64 64),Z3326⟩,⟨(R u73 Z473 73),Z1750,(R u84 Z2692 84),Z3619⟩,⟨Z761,Z2030,Z2855,Z3877⟩,⟨Z1098,(R u37 Z2294 37),(R u57 Z3117 57),Z4007⟩⟩,⟨⟨⟨Z259,Z4123,Z259,Z259⟩,(R u90 Z1532 90),(R (R Z2537 u81 81) u97 97),Z3388⟩,⟨(R (R Z621 u5 5) u9 9),Z1850,Z2758,Z3699⟩,⟨(R u1 Z823 1),(R u121 Z2093 121),Z2887,Z3925⟩,⟨(R u7 Z1137 7),Z2344,(R Z3183 u58 58),(R Z4041 u91 91)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4139,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1560,Z2615,Z3469⟩,⟨Z679,(R u101 Z1896 101),Z2788,Z3778⟩,⟨(R u84 Z997 84),(R u44 Z2177 44),(R u57 Z2925 57),(R Z3951 u76 76)⟩,⟨Z1184,Z2367,(R Z3234 u64 64),Z4060⟩⟩,⟨⟨⟨(R u71 Z368 71),(R Z4155 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1630 u64 64),Z2650,Z3572⟩,⟨(R u7 Z719 7),(R u101 Z1940 101),Z2806,Z3833⟩,⟨(R Z1049 u5 5),(R u44 Z2233 44),(R u57 Z3003 57),Z3970⟩,⟨(R u92 (R u90 Z1326 90) 92),Z2404,Z3262,(R Z4077 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4111 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1499 u89 89),(R Z2482 u108 108),Z3333⟩,⟨Z499,(R (R Z1761 u66 66) u97 97),(R u37 Z2712 37),Z3641⟩,⟨Z772,Z2048,Z2860,Z3881⟩,⟨Z1104,(R u101 Z2311 101),(R u121 Z3136 121),Z4011⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4127 u124 124),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1536,(R Z2563 u58 58),Z3427⟩,⟨Z635,(R Z1869 u108 108),Z2766,Z3722⟩,⟨Z883,(R u121 (R u73 Z2106 73) 121),Z2896,(R Z3933 u124 124)⟩,⟨(R u7 Z1148 7),Z2348,Z3198,(R Z4045 u91 91)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4143,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1566,Z2632,Z3501⟩,⟨Z690,(R u37 Z1906 37),Z2793,Z3787⟩,⟨(R u84 Z1002 84),(R Z2219 u108 108),(R (R u57 Z2929 57) u58 58),(R Z3955 u76 76)⟩,⟨Z1202,Z2371,Z3239,Z4064⟩⟩,⟨⟨⟨(R u73 (R u65 Z415 65) 73),(R Z4159 u124 124),(R u73 (R u65 Z415 65) 73),(R u73 (R u65 Z415 65) 73)⟩,(R u37 (R u1 Z1672 1) 37),Z2659,Z3579⟩,⟨(R u71 Z733 71),(R u37 (R u7 Z1962 7) 37),Z2813,Z3858⟩,⟨(R (R Z1072 u69 69) u81 81),(R u44 Z2238 44),(R u57 Z3014 57),Z3974⟩,⟨Z1358,Z2414,Z3298,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4115,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1504,(R Z2486 u108 108),Z3352⟩,⟨(R (R (R Z544 u67 67) u76 76) u91 91),Z1787,(R u101 Z2734 101),Z3661⟩,⟨Z780,Z2055,Z2871,Z3885⟩,⟨Z1123,Z2325,(R u121 Z3143 121),Z4015⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4131,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1546,Z2586,Z3439⟩,⟨Z652,(R u37 Z1879 37),Z2771,Z3753⟩,⟨(R u90 (R u84 Z905 84) 90),(R Z2142 u58 58),Z2909,(R Z3941 u76 76)⟩,⟨(R u71 Z1165 71),Z2355,(R Z3205 u122 122),(R Z4049 u91 91)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4147,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1594,Z2642,Z3519⟩,⟨Z702,(R u101 Z1932 101),Z2797,Z3820⟩,⟨(R u92 (R u84 Z1013 84) 92),(R u44 Z2224 44),(R u121 Z2939 121),(R Z3959 u76 76)⟩,⟨(R u84 Z1215 84),Z2375,Z3252,(R Z4069 u96 96)⟩⟩,⟨⟨⟨(R u73 (R u65 Z431 65) 73),Z4163,(R u73 (R u65 Z431 65) 73),(R u73 (R u65 Z431 65) 73)⟩,Z1724,Z2676,Z3596⟩,⟨(R u71 Z742 71),(R u101 (R u71 Z1988 71) 101),Z2829,Z3862⟩,⟨Z1077,(R u44 Z2242 44),(R u121 Z3039 121),Z3978⟩,⟨(R Z1366 u28 28),Z2427,(R (R Z3315 u96 96) u124 124),Z4095⟩⟩⟩,⟨⟨⟨⟨(R Z164 u20 20),Z4119,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1515,(R u57 Z2497 57),Z3382⟩,⟨(R Z567 u28 28),(R (R Z1817 u67 67) u97 97),(R u101 Z2745 101),Z3668⟩,⟨(R (R Z807 u76 76) u96 96),Z2064,(R Z2881 u64 64),Z3901⟩,⟨Z1127,Z2335,Z3158,(R Z4036 u91 91)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4135,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1556,(R Z2592 u122 122),Z3451⟩,⟨Z675,(R u101 Z1889 101),Z2781,Z3757⟩,⟨Z935,(R (R Z2167 u108 108) u122 122),(R u57 Z2920 57),(R Z3946 u76 76)⟩,⟨(R u71 Z1172 71),Z2361,(R Z3210 u122 122),Z4056⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4151,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1614,Z2646,Z3528⟩,⟨(R u7 Z710 7),(R u101 Z1936 101),Z2802,Z3826⟩,⟨Z1025,(R u44 Z2229 44),Z2999,(R Z3965 u96 96)⟩,⟨(R u84 Z1227 84),Z2381,Z3258,(R Z4073 u96 96)⟩⟩,⟨⟨⟨Z453,Z4167,Z453,Z453⟩,Z1732,(R u84 Z2683 84),Z3615⟩,⟨(R u71 Z749 71),Z2011,Z2837,Z3873⟩,⟨Z1087,(R u37 Z2281 37),(R u57 Z3110 57),(R Z4002 u96 96)⟩,⟨Z1473,Z2435,Z3321,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),Z4108,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1495 u89 89),Z2463,Z3327⟩,⟨(R u90 (R u73 Z476 73) 90),Z1752,Z2700,Z3620⟩,⟨Z764,Z2031,Z2856,Z3878⟩,⟨Z1099,(R u101 Z2304 101),(R u57 Z3118 57),Z4008⟩⟩,⟨⟨⟨Z261,Z4124,Z261,Z261⟩,(R u90 Z1533 90),Z2541,Z3390⟩,⟨(R (R Z625 u5 5) u9 9),Z1857,Z2762,Z3701⟩,⟨Z833,(R u121 Z2096 121),Z2888,Z3927⟩,⟨(R u7 Z1139 7),Z2345,(R (R Z3184 u58 58) u64 64),(R Z4042 u91 91)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4140,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1562,Z2616,Z3477⟩,⟨Z681,(R u101 Z1901 101),Z2790,Z3780⟩,⟨(R u92 (R u84 Z998 84) 92),Z2196,(R u57 Z2926 57),(R Z3952 u76 76)⟩,⟨Z1191,Z2368,(R Z3235 u64 64),Z4061⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4156,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1631 u28 28) u64 64),Z2652,Z3574⟩,⟨(R u7 Z720 7),(R u101 Z1941 101),Z2807,Z3835⟩,⟨Z1051,(R u44 Z2235 44),(R u57 Z3010 57),Z3971⟩,⟨(R u92 (R u90 Z1328 90) 92),Z2409,Z3263,(R Z4078 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4112,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1500,(R Z2483 u108 108),Z3335⟩,⟨Z503,(R (R Z1762 u66 66) u97 97),(R u37 Z2716 37),Z3644⟩,⟨Z774,Z2051,Z2863,Z3882⟩,⟨Z1106,(R u101 Z2313 101),(R u121 Z3137 121),Z4012⟩⟩,⟨⟨⟨Z287,Z4128,Z287,Z287⟩,(R u90 Z1543 90),(R Z2565 u58 58),Z3428⟩,⟨(R u73 Z638 73),(R Z1870 u108 108),Z2767,Z3745⟩,⟨(R (R Z885 u20 20) u26 26),(R u121 (R u73 Z2109 73) 121),Z2906,Z3935⟩,⟨(R u7 Z1149 7),Z2349,Z3199,(R Z4046 u91 91)⟩⟩,⟨⟨⟨Z334,(R Z4144 u124 124),Z334,Z334⟩,Z1568,Z2633,Z3503⟩,⟨Z691,(R u37 Z1907 37),Z2794,Z3789⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z2220 u108 108),(R u121 Z2935 121),(R Z3956 u76 76)⟩,⟨(R Z1205 u20 20),Z2372,Z3245,(R Z4065 u96 96)⟩⟩,⟨⟨⟨(R u73 (R u65 Z418 65) 73),Z4160,(R u73 (R u65 Z418 65) 73),(R u73 (R u65 Z418 65) 73)⟩,(R u37 (R u1 Z1677 1) 37),Z2661,Z3589⟩,⟨(R u71 Z736 71),(R u37 (R u7 Z1971 7) 37),Z2815,Z3859⟩,⟨(R (R Z1074 u69 69) u81 81),(R u44 Z2239 44),(R u57 Z3015 57),Z3975⟩,⟨(R Z1362 u28 28),Z2415,Z3304,Z4089⟩⟩⟩,⟨⟨⟨⟨Z141,Z4116,Z141,Z141⟩,Z1509,(R Z2487 u108 108),Z3353⟩,⟨(R u44 Z550 44),Z1799,(R u101 Z2736 101),Z3663⟩,⟨Z788,Z2056,Z2872,Z3886⟩,⟨Z1124,Z2329,(R u121 Z3144 121),Z4016⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4132,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R Z1550 u96 96),(R Z2588 u122 122),Z3443⟩,⟨Z656,(R u37 Z1880 37),Z2773,Z3754⟩,⟨(R u90 Z908 90),Z2152,Z2910,(R (R Z3943 u76 76) u91 91)⟩,⟨(R u71 Z1167 71),Z2356,(R Z3206 u122 122),(R Z4050 u96 96)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4148,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1595,Z2643,Z3521⟩,⟨Z703,(R u101 Z1933 101),Z2798,Z3823⟩,⟨(R u92 (R u84 Z1014 84) 92),(R u44 Z2225 44),(R u121 Z2940 121),Z3961⟩,⟨(R u84 Z1220 84),Z2377,Z3253,(R Z4070 u96 96)⟩⟩,⟨⟨⟨(R (R u73 Z436 73) u89 89),Z4164,(R (R u73 Z436 73) u89 89),(R (R u73 Z436 73) u89 89)⟩,Z1726,(R u84 Z2677 84),Z3610⟩,⟨(R u71 Z745 71),(R u101 (R u71 Z1997 71) 101),Z2833,Z3864⟩,⟨Z1079,(R u44 Z2243 44),(R (R (R Z3074 u28 28) u58 58) u64 64),Z3979⟩,⟨Z1447,Z2430,(R (R Z3316 u96 96) u124 124),(R Z4097 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u84 Z186 84),Z4120,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1516,(R u121 Z2516 121),Z3384⟩,⟨Z599,Z1818,Z2748,Z3670⟩,⟨(R (R Z809 u76 76) u96 96),(R u57 Z2067 57),(R Z2883 u64 64),Z3918⟩,⟨Z1128,Z2339,(R (R Z3179 u58 58) u64 64),(R Z4038 u91 91)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4136,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1557,(R Z2593 u122 122),Z3452⟩,⟨Z676,(R u101 Z1891 101),Z2783,Z3762⟩,⟨(R Z940 u20 20),(R Z2168 u122 122),(R u57 Z2922 57),(R Z3948 u76 76)⟩,⟨(R u71 Z1174 71),Z2362,Z3211,Z4057⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4152,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1627 u28 28),Z2647,Z3534⟩,⟨(R u7 Z713 7),(R u101 Z1937 101),Z2803,Z3828⟩,⟨Z1028,(R u44 Z2230 44),(R u57 Z3000 57),Z3966⟩,⟨(R u57 Z1248 57),Z2382,Z3259,(R Z4074 u96 96)⟩⟩,⟨⟨Z455,Z1734,Z2685,Z3616⟩,⟨(R u71 Z751 71),Z2025,Z2839,Z3874⟩,⟨Z1088,(R u37 Z2284 37),(R u57 Z3111 57),Z4003⟩,⟨Z1475,(R u44 Z2446 44),Z3322,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z41 1),Z4109,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1496 u89 89),Z2465,Z3328⟩,⟨(R u90 Z485 90),Z1755,(R u37 Z2703 37),Z3632⟩,⟨Z768,Z2033,Z2858,Z3879⟩,⟨Z1100,(R u101 Z2307 101),(R u57 Z3124 57),Z4009⟩⟩,⟨⟨⟨Z264,Z4125,Z264,Z264⟩,Z1534,Z2560,Z3395⟩,⟨Z628,(R Z1865 u108 108),Z2764,Z3708⟩,⟨Z864,(R u121 (R u73 Z2100 73) 121),Z2889,Z3929⟩,⟨(R u7 Z1141 7),Z2346,Z3192,(R Z4043 u91 91)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4141,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1563,Z2618,Z3488⟩,⟨Z687,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2791,Z3784⟩,⟨(R u84 Z999 84),(R Z2217 u108 108),(R u57 Z2927 57),(R Z3953 u76 76)⟩,⟨Z1196,Z2369,(R Z3236 u64 64),(R Z4062 u124 124)⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4157,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1632 u28 28) u64 64),Z2655,Z3575⟩,⟨(R u7 Z722 7),Z1957,Z2808,Z3837⟩,⟨Z1058,(R u44 Z2236 44),(R u57 Z3011 57),Z3972⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2411,Z3292,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4113,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1502,(R Z2484 u108 108),Z3339⟩,⟨(R Z515 u9 9),(R (R Z1763 u66 66) u97 97),(R u101 Z2729 101),Z3645⟩,⟨Z775,Z2053,Z2866,Z3883⟩,⟨Z1109,(R u101 Z2316 101),(R u121 Z3138 121),Z4013⟩⟩,⟨⟨⟨Z289,Z4129,Z289,Z289⟩,(R u90 Z1544 90),(R Z2567 u58 58),Z3433⟩,⟨Z641,(R u37 Z1873 37),Z2768,Z3746⟩,⟨(R u90 (R u84 Z901 84) 90),Z2117,Z2907,Z3937⟩,⟨(R u71 Z1158 71),Z2351,Z3200,(R (R Z4047 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4145,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1569,Z2637,Z3505⟩,⟨Z699,(R u37 Z1910 37),Z2795,Z3792⟩,⟨(R u92 (R u84 Z1005 84) 92),(R Z2221 u108 108),(R u121 Z2936 121),(R (R Z3957 u76 76) u124 124)⟩,⟨(R u84 Z1209 84),Z2373,Z3246,(R Z4067 u96 96)⟩⟩,⟨⟨⟨(R u73 (R u65 Z422 65) 73),Z4161,(R u73 (R u65 Z422 65) 73),(R u73 (R u65 Z422 65) 73)⟩,(R u37 (R u1 Z1678 1) 37),Z2664,Z3591⟩,⟨(R u71 Z739 71),(R u37 (R u7 Z1973 7) 37),Z2817,Z3860⟩,⟨(R (R Z1075 u69 69) u81 81),(R u44 Z2240 44),(R u121 Z3036 121),Z3976⟩,⟨(R Z1363 u28 28),Z2418,(R (R Z3312 u96 96) u124 124),Z4091⟩⟩⟩,⟨⟨⟨⟨Z156,Z4117,Z156,Z156⟩,Z1510,Z2488,Z3359⟩,⟨(R u44 Z553 44),(R (R Z1813 u67 67) u97 97),(R u101 Z2738 101),Z3665⟩,⟨Z799,Z2057,Z2875,(R Z3895 u76 76)⟩,⟨Z1125,Z2332,(R u121 Z3149 121),(R Z4034 u91 91)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4133,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1553,(R Z2589 u122 122),Z3446⟩,⟨Z659,(R u37 Z1885 37),Z2776,Z3755⟩,⟨Z917,(R (R Z2164 u108 108) u122 122),Z2911,(R Z3944 u76 76)⟩,⟨(R u71 Z1169 71),Z2358,(R Z3207 u122 122),Z4053⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4149,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1600 u91 91) u96 96),Z2644,Z3524⟩,⟨Z705,(R u101 Z1934 101),Z2799,Z3824⟩,⟨(R u84 Z1019 84),(R u44 Z2226 44),(R u121 Z2942 121),(R Z3963 u91 91)⟩,⟨(R u84 Z1221 84),Z2378,Z3256,(R Z4071 u96 96)⟩⟩,⟨⟨⟨Z440,(R Z4165 u124 124),Z440,Z440⟩,Z1728,Z2679,Z3613⟩,⟨(R u71 Z746 71),(R u101 (R u71 Z1999 71) 101),Z2834,Z3866⟩,⟨Z1080,Z2276,Z3105,(R Z4000 u91 91)⟩,⟨Z1469,Z2432,Z3318,Z4099⟩⟩⟩,⟨⟨⟨⟨Z247,Z4121,Z247,Z247⟩,Z1520,(R u121 Z2519 121),Z3385⟩,⟨Z602,Z1845,Z2753,Z3689⟩,⟨(R (R Z810 u76 76) u96 96),(R u57 Z2070 57),(R Z2884 u64 64),Z3921⟩,⟨(R u7 Z1132 7),Z2341,(R (R Z3180 u58 58) u64 64),(R Z4039 u91 91)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4137 u124 124),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1558,Z2594,Z3454⟩,⟨Z677,(R u101 Z1892 101),Z2784,Z3763⟩,⟨(R u84 Z950 84),(R (R Z2169 u108 108) u122 122),(R u57 Z2923 57),(R Z3949 u76 76)⟩,⟨(R u71 Z1175 71),Z2365,(R Z3232 u64 64),Z4058⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4153,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1628 u28 28) u64 64),Z2648,Z3545⟩,⟨(R u7 Z714 7),(R u101 Z1938 101),Z2804,Z3829⟩,⟨Z1032,(R u44 Z2231 44),(R u57 Z3001 57),Z3968⟩,⟨(R u57 Z1250 57),Z2385,Z3260,(R Z4075 u96 96)⟩⟩,⟨⟨Z458,Z1735,(R u84 Z2686 84),Z3617⟩,⟨Z758,Z2027,Z2841,Z3875⟩,⟨Z1091,(R u37 Z2285 37),(R u57 Z3112 57),Z4005⟩,⟨Z1476,(R u44 Z2448 44),Z3324,Z4105⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460461 ok2460461)
